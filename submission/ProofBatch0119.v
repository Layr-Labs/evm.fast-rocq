From Candidate Require Import ProofBatch0067 ProofBatch0066 ProofBatch0053 ProofBatch0000 ProofBatch0052 ProofBatch0007 ProofBatch0044 ProofBatch0040 ProofBatch0011 ProofBatch0001 ProofBatch0004 ProofBatch0021 ProofBatch0002 ProofBatch0034 ProofBatch0038 ProofBatch0006 ProofBatch0071 ProofBatch0024 ProofBatch0059 ProofBatch0051 ProofBatch0090 ProofBatch0072 ProofBatch0054 ProofBatch0078 ProofBatch0060 ProofBatch0010 ProofBatch0039 ProofBatch0057 ProofBatch0036 ProofBatch0087 ProofBatch0025 ProofBatch0023 ProofBatch0070 ProofBatch0091 ProofBatch0029 ProofBatch0035 ProofBatch0083 ProofBatch0030 ProofBatch0028 ProofBatch0003 ProofBatch0014 ProofBatch0062 ProofBatch0081 ProofBatch0074 ProofBatch0012 ProofBatch0069 ProofBatch0082 ProofBatch0088 ProofBatch0085 ProofBatch0045 ProofBatch0075 ProofBatch0073 ProofBatch0061 ProofBatch0056 ProofBatch0027 ProofBatch0048 ProofBatch0049 ProofBatch0043 ProofBatch0022 ProofBatch0042 ProofBatch0050 ProofBatch0065 ProofBatch0117 ProofBatch0063 ProofBatch0013 ProofBatch0041 ProofBatch0055 ProofBatch0008 ProofBatch0076 ProofBatch0092 ProofBatch0084 ProofBatch0064 ProofBatch0077 ProofBatch0031 ProofBatch0080 ProofBatch0086 ProofBatch0104 ProofBatch0058 ProofBatch0112 ProofBatch0107 ProofBatch0032 ProofBatch0020 ProofBatch0118 ProofBatch0097 ProofBatch0089 ProofBatch0068 ProofBatch0009 ProofBatch0015 ProofBatch0016 ProofBatch0019 ProofBatch0005 ProofBatch0026 ProofBatch0037 ProofBatch0033 ProofBatch0046 ProofBatch0116 ProofBatch0102 ProofBatch0101 ProofBatch0111 ProofBatch0113 ProofBatch0095 ProofBatch0096 ProofBatch0100 ProofBatch0099 ProofBatch0094 ProofBatch0098 ProofBatch0106.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require SourceSemantics Parameters SubmissionModel NatE Challenge Observations SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.n_bit.words Require lemmas.
From Stdlib Require List Relations ZArith.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.

Module Qz2e00.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1402 Qz1393 Qzd57 Qzd41 Qz1e Qzcc1 Qzcb8 Qzf7 Qzcc3 Qz13a9 Qz8bc Qz8be Qzce6 Qzcca Qzccc Qz6ad Qz17c Qz18 Qz23 Qze1 Qz81 Qz5 Qz3 Qz2ac Qz54 Qze3 Qz1 Qz450 Qz5d5 Qz44f Qz8f2 Qzd52 Qzd4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1400 Qz140b Qz1627 Qz1638 Qz31b Qz4a Qz1617 Qz1631.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz161f Qz1640 Qz161b Qz104d Qzc5b Qzd1f Qzc0b Qzd59.
Import Qz1642 Qz1651 Qz1650 Qz1044 Qzd46 Qz1393 Qz1652.
Definition receipt_vector_seed {F}(first:state 64 F)bs pl rows n bo arr ws:=
exists rcs count logs logdata stable data,
output_fields first bo(w2n data+128)[(80,count);(72,stable);(56,arr);(40,logs);(32,rcs);(64,n2w 0)] /\
installed_builder_regions first(w2n data+128) /\w2n bo+88<=w2n rcs /\
w2n rcs+w2n count*16+16<=w2n logs /\w2n logs+24<=w2n logdata /\w2n logdata+128<=w2n arr /\
w2n arr+128<=w2n stable /\w2n stable+24<=w2n data /\
vector_words first logs logdata 0 16 /\vector_words first stable data 0 16 /\
vector_catalog_geometry first logs bs pl rows n bo arr (fun c=>c=ws).
Theorem first_receipt_vector_geometry input ctxt s0 k sys lower b first bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start body sys ->lower<=clock sys ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->reached Qz1e.entry_call start beacon_call_site b ->
state_frame first=state_frame b ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->
receipt_vector_seed first bs pl rows n bo arr ws.
Proof.
intros D start Sys Cut U P At Frame C.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(initialized_beacon_receipt_vectors input ctxt s0 k sys lower D Sys Cut U P)
as(b' & out & rcs & req & count & logs & logdata & stable & data & At' & _ & Space & Size &
Head & End & Stable & Data & Fields & Installed & Lw & Sw).
assert(b'=b)by(exact(unique_beacon_call_state start b' b (proj1 M) At' At));subst b'.
assert(F:output_fields first out(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]).
{ change(output_fields(state_frame first) out(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]);rewrite Frame;exact Fields. }
assert(I:installed_builder_regions first(w2n data+128)).
{ change(installed_builder_regions(state_frame first)(w2n data+128));rewrite Frame;exact Installed. }
assert(L:vector_words first logs logdata 0 16).
{ change(vector_words(state_frame first) logs logdata 0 16);rewrite Frame;exact Lw. }
assert(S:vector_words first stable data 0 16).
{ change(vector_words(state_frame first) stable data 0 16);rewrite Frame;exact Sw. }
pose proof C as(_ & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (Bo & _ & _ & F0) & _) & _).
rewrite(proj1 F)in Bo;injection Bo as <-.
destruct(F0 56 arr(or_introl eq_refl))as(_ & _ & Arr).
destruct(proj2(proj2(proj2 F)) 56 req ltac:(cbn;tauto))as(_ & _ & Req).
rewrite Req in Arr;injection Arr as <-.
destruct(initialized_receipt_catalog_seed input ctxt s0 k sys lower b first bs pl rows n out req ws D Sys Cut U P At Frame C)
as(pub & rr & cnt & _ & _ & _ & Bs & _ & _ & Miss).
destruct(proj1(proj2(proj2 F)))as(hp & H & Fit & Hi).
exists rcs,count,logs,logdata,stable,data.
refine(conj F(conj I(conj Space(conj Size(conj Head(conj End(conj Stable(conj Data(conj L(conj S _)))))))))).
apply(raw_receipt_vector_geometry first hp bs pl rows n out req (fun c=>c=ws) logs logdata 0 16 H Hi ltac:(vm_compute;reflexivity) ltac:(lia) L);
try lia;try exact L.
- intros c ->;exact C.
- intros dst Lo _;apply Miss;lia.
Qed.
End Qz2e00.

Module Qz2e01.
Import Base.
Import panSem.
Import Qzd4 Qz1fe2 Qz54 Qz16da.
Lemma message_sender_same_frame {F}(s t:state 64 F)bs tx msg fence first:
state_frame t=state_frame s ->message_sender_region s bs tx msg fence first ->message_sender_region t bs tx msg fence first.
Proof.
intros Frame (sender & regions & Cell & Query & Tables);exists sender,regions;split.
- exact(eq_trans(f_equal(fun z=>gas_cell z msg 16)Frame)Cell).
- exact(conj Query(runtime_tables_frame s t bs tx msg fence first regions Frame Tables)).
Qed.
End Qz2e01.

Module Qz2e02.
Import Base Classical.
Import words.
Import panSem.
Import Qzddd Qzdbd Qzd4 Qz4a.
Open Scope N_scope.
Definition environment_word (msg te a:word 64):=
a=(msg+n2w 8)%w \/a=(te+n2w 152)%w \/a=(msg+n2w 104)%w.

Lemma empty_environment_frame {F}(s t:state 64 F)msg te:
empty_message s msg te ->
(forall a,environment_word msg te a ->memory t a=memory s a) ->
empty_message t msg te.
Proof.
intros(Cap & Gap & Link & Zero) Keep;split;[exact Cap|split;[exact Gap|split]];
unfold gas_cell in *;rewrite Keep;auto;unfold environment_word;auto.
Qed.

Lemma creation_packet_environment {F}(site route:state 64 F)ls msg te packet stop:
(gas_cell site msg 24=Word(n2w 0) ->empty_message site msg te) ->
table_heap_frame (set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->
gas_cell route msg 24=Word(n2w 0) ->empty_message route msg te.
Proof.
intros Source Frame Room Zero.
assert(Older:forall a,w2n a+8<=w2n packet ->memory route a=memory site a)
by(exact(table_older_words _ _ _ _ Frame)).
assert(Bound:w2n msg+176<dimword 64)by(pose proof(w2n_lt packet);lia).
unfold gas_cell in Zero;rewrite Older in Zero by(rewrite frame_slot_offset by lia;lia).
pose proof(Source Zero)as E;pose proof E as(_ & Gap & _).
apply(empty_environment_frame site route msg te E);intros a [->|[->| ->]];apply Older;rewrite frame_slot_offset by lia;lia.
Qed.

Lemma environment_word_bounds {F}(s:state 64 F)msg te a:
empty_message s msg te ->environment_word msg te a ->
w2n te<=w2n a /\w2n a+8<=w2n msg+176.
Proof.
intros(Cap & Gap & _) [->|[->| ->]];change(w2n msg+176<=2952790016)in Cap;
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Definition empty_creation {F}(s:state 64 F)msg te:=
empty_message s msg te /\gas_cell s msg 104=Word(n2w 0).

Lemma empty_creation_frame {F}(s t:state 64 F)msg te:
empty_creation s msg te ->
(forall a,environment_word msg te a ->memory t a=memory s a) ->empty_creation t msg te.
Proof.
intros(E & Code) Keep;split;[exact(empty_environment_frame s t msg te E Keep)|].
unfold gas_cell;rewrite(Keep _ (or_intror(or_intror eq_refl)));exact Code.
Qed.
End Qz2e02.

Module Qz2e03.
Import Base Classical.
Import words alignment.
Import panSem.
Import Qz19d2 Qz19d1 Qzd66 Qz10e4 Qzc08 Qzc09 Qz159 Qzd4 Qz4a Qz673 Qz670 Qzddd Qzf0d Qz1659 Qzd62 Qz1 Qz4f.
Open Scope N_scope.

Definition creation_key_at_route {F}(s:state 64 F)bs tx msg fence first owns :=
exists key (extra:word 64->N->Prop),gas_cell s msg 32=Word key /\
runtime_tables_owning s bs tx msg fence first (fun b len=>owns b len \/extra b len) /\
owned_query 20 (fun b len=>owns b len \/extra b len) key.

Theorem reserve_creation_key {F}(s t:state 64 F)bs tx msg fence first packet stop owns:
88<=w2n msg ->cold_message_rows s bs tx fence ->created_warm_key_range s msg msg ->
message_tables_owning s bs tx msg fence first owns ->table_heap_frame s t packet stop ->
w2n packet+24<=w2n stop ->creation_key_at_route t bs tx msg fence first(add_interval owns packet stop).
Proof.
intros Low (cold & added & Cb & Ct & Cready) (_ & key & lo & hi & hp & warm & Cell & H & _ & _ & Lo & Size & End & Query & Cw & Separated)
Tables Frame Growth.
destruct Tables as(h & os & fs & ws & P & Al & Max & Bl & Tx & Fence & After & Bound & Bs & Ts & B & T & W & Group & ND & Bounds).
pose proof(eq_trans(eq_sym H)P)as E;injection E as <-.
assert(Cold:os=cold).
{ apply(bound_instance_list_unique s hp fence bs _ _ _ B Cb).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- intros r I;exact(Cready r(in_or_app _ _ _(or_introl I))). }
assert(Added:fs=added).
{ apply(bound_instance_list_unique s hp fence tx _ _ _ T Ct).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- intros r I;exact(Cready r(in_or_app _ _ _(or_intror I))). }
assert(Warm:ws=warm).
{ apply(bound_instance_list_unique s hp hp msg _ _ _ W Cw).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I)))).
- intros r I;exact(proj1(Separated r I)). }
subst cold added warm.
set(extra:=fun (b:word 64)(len:N)=>b=lo /\len=w2n hi-w2n lo).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Full:message_tables_owning s bs tx msg fence first wide).
{ exists hp,os,fs,ws;do 13(split;[assumption|]);split;[|split;[exact ND|]].
- split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R & A);split;[exact R|].
intros b len d size [O|(-> & ->)] Seg;[exact(A b len d size O Seg)|].
apply in_app_or in I as[C|G];[pose proof(instance_span s fence r d size (Cready r C) Seg);unfold segment_apart;lia|exact(proj2(Separated r G)d size Seg)].
- intros b len [O|(-> & ->)];[exact(Bounds b len O)|];lia. }
destruct Frame as[H0 H1 Al1 Span BG TG Dom Byte Keep].
pose proof(eq_trans(eq_sym P)H0)as E;injection E as <-.
pose proof(reserve_message_buffer s t bs tx msg fence first hp stop wide Full H0 H1 Al1 ltac:(lia) BG TG Dom Byte Keep)as G.
set(final:=fun b len=>add_interval owns hp stop b len \/extra b len).
exists key,extra;split.
- unfold gas_cell in *;rewrite Keep;[exact Cell|rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- split.
+ apply(runtime_table_restriction t bs tx msg fence first (add_interval wide hp stop) final);[unfold final,add_interval,wide;tauto|now apply seed_owned_runtime_tables].
+ destruct Query as(Fit & Words);split;[exact Fit|intros a Q;destruct(Words a Q)as(b & len & R & C);exists b,len;exact(conj(or_intror R)C)].
Qed.


Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import Ast.
Import Qz4fd Qz1e62 Qz323 Qz81 Qze1 Qz3 Qz5 Qz2ef Qz15b0 Qz2ac.
Definition creation_deploy_operand {F}(s:state 64 F)bs tx msg fence first owns :=
deployable_key_region s bs tx msg fence first owns /\
forall key,has_word s(strlit "addr")key ->gas_cell s msg 32=Word key.

Lemma deployable_key_at_entry {F}(s:state 64 F)bs tx msg fence first owns ls rt:
code s=guest_table ->has_word s(strlit "msg")msg ->creation_key_at_route s bs tx msg fence first owns ->
Qz81.entry_call s(strlit "account_deployable")deploy_arguments (function_body guestFn_account_deployable)ls rt ->
creation_deploy_operand (set_locals ls(dec_clock s)) bs tx msg fence first owns.
Proof.
intros C Msg (key & extra & Cell & Rows & Query)(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "account_deployable")=Some([(strlit "addr",One)],(function_body guestFn_account_deployable,One)))by(vm_compute;reflexivity).
rewrite C in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(w & -> & Local & _).
change(extra.OPT_MMAP(eval s)[panLang.Load One(increment(strlit "msg")(n2w 32))]=Some[ValWord w])in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(increment(strlit "msg")(n2w 32))))as[v|]eqn:Read;
[injection Args as ->|discriminate Args].
destruct(frame_operand_cell s (strlit "msg")32 w Read)as(ptr & Named & Value).
unfold has_word in Msg,Named;rewrite Msg in Named;injection Named as <-;rewrite Cell in Value;injection Value as <-.
split.
2:{ intros actual K;change(FLOOKUP ls(strlit "addr")=Some(ValWord actual))in K;rewrite Local in K;injection K as <-;exact Cell. }
exists key,extra;split;[exact Local|split;[|exact Query]].
pose proof Rows as(h & os & fs & ws & Hp & Al & Max & _).
exact(reserved_tables_across_older_frame s (set_locals ls(dec_clock s)) bs tx msg fence first h h _
Rows Hp Hp Al (conj(N.le_refl _)Max) eq_refl eq_refl eq_refl eq_refl (fun a _=>eq_refl)).
Qed.


Theorem creation_key_from_wrapper {F}(site route:state 64 F) ls ptr bs tx msg fence first packet stop owns:
code route=guest_table ->owns bs 80 ->cold_message_rows site bs tx fence ->
message_tables_owning site bs tx msg fence first owns ->
gas_cell site msg 24=Word ptr ->(ptr=n2w 0 ->created_warm_key_range site msg msg) ->
table_heap_frame (set_locals ls(dec_clock site)) route packet stop ->w2n msg+176<=w2n packet ->
w2n packet+24<=w2n stop ->has_word route(strlit "msg")msg ->gas_cell route msg 24=Word(n2w 0) ->
forall loc rt,Qz81.entry_call route(strlit "account_deployable")deploy_arguments (function_body guestFn_account_deployable)loc rt ->
creation_deploy_operand (set_locals loc(dec_clock route)) bs tx msg fence first(add_interval owns packet stop).
Proof.
intros C Bs Cold Tables Target Key Frame Room Span Named Zero loc rt Enter.
assert(SiteFrame:table_heap_frame site route packet stop)by(destruct Frame;constructor;assumption).
unfold gas_cell in Zero;rewrite(table_older_words _ _ _ _ SiteFrame)in Zero by(rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia).
unfold gas_cell in Target;rewrite Target in Zero;injection Zero as Eq.
pose proof Tables as(h & os & fs & ws & _ & _ & _ & Bl & Tx & Mt & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(Fits bs 80 Bs).
exact(deployable_key_at_entry route bs tx msg fence first _ loc rt C Named
(reserve_creation_key site route bs tx msg fence first packet stop owns ltac:(lia) Cold (Key Eq) Tables SiteFrame Span) Enter).
Qed.

Import Qz1e5d Qz1e60.



Import Qz54 Qz55.
Lemma creation_key_data {F}(s t:state 64 F)bs tx msg fence first owns:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
creation_key_at_route s bs tx msg fence first owns ->creation_key_at_route t bs tx msg fence first owns.
Proof.
intros Data Dom Byte(key & extra & Field & Gr & Query).
pose proof(f_equal fst Data:memory t=memory s)as Mem;pose proof(f_equal snd Data:globals t=globals s)as Gl.
pose proof Gr as(h & os & fs & ws & H & A & Max & _).
exists key,extra;split;[unfold gas_cell;rewrite Mem;exact Field|split;[|exact Query]].
refine(reserved_tables_across_older_frame s t bs tx msg fence first h h _ Gr H _ A (conj(N.le_refl _)Max) _ _ Dom Byte _).
- unfold heap_ptr_at;now rewrite Gl.
- now rewrite Gl.
- now rewrite Gl.
- intros;now rewrite Mem.
Qed.
Definition creation_process_seed {F}(s:state 64 F)bs tx msg fence first owns:=
creation_cold_rows s tx fence /\creation_key_at_route s bs tx msg fence first owns.
Lemma creation_process_seed_frame {F}(s t:state 64 F)bs tx msg fence first owns:
state_frame t=state_frame s ->creation_process_seed s bs tx msg fence first owns ->creation_process_seed t bs tx msg fence first owns.
Proof.
intros E (S & K);split;[change(creation_cold_rows (state_frame t)tx fence);now rewrite E|].
exact(creation_key_data s t bs tx msg fence first owns (f_equal (@memory_globals F)E)
(f_equal (@memaddrs 64 F)E)(f_equal (@be 64 F)E) K).
Qed.

Import Qz2e02 Qzdbd.
Lemma creation_packet_seed {F}(site route:state 64 F)ls ptr msg te packet stop:
gas_cell site msg 24=Word ptr ->(ptr=n2w 0 ->created_warm_key_range site msg msg) ->
(gas_cell site msg 24=Word(n2w 0) ->empty_message site msg te) ->
table_heap_frame (set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->
gas_cell route msg 24=Word(n2w 0) ->empty_creation route msg te.
Proof.
intros Target Range Empty Frame Room Zero;split;[exact(creation_packet_environment site route ls msg te packet stop Empty Frame Room Zero)|].
assert(Older:forall i,i<=168 ->gas_cell route msg i=gas_cell site msg i).
{ intros i Bound;unfold gas_cell;apply(table_older_words _ _ _ _ Frame);rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
rewrite Older in Zero by lia;rewrite Target in Zero;injection Zero as E.
rewrite Older by lia;exact(proj1(Range E)).
Qed.
End Qz2e03.

Module Qz2e04.
Import Base Classical.
Import words alignment.
Import panSem.
Import Qz19d2 Qzd4 Qz4a Qzddd.
Open Scope N_scope.

Definition creation_placement {F}(s:state 64 F)msg :=
forall key,gas_cell s msg 32=Word key ->aligned 3 key=true /\w2n msg+176<=w2n key.

Lemma creation_placement_keep {F}(s t:state 64 F)msg:
gas_cell t msg 32=gas_cell s msg 32 ->
creation_placement s msg ->creation_placement t msg.
Proof. intros Eq Before key At;apply Before;now rewrite <-Eq. Qed.

Lemma creation_placement_at_route {F}(site route:state 64 F)ls ptr msg packet stop:
gas_cell site msg 24=Word ptr ->(ptr=n2w 0 ->created_warm_key_range site msg msg) ->
table_heap_frame (set_locals ls(dec_clock site))route packet stop ->w2n msg+176<=w2n packet ->
gas_cell route msg 24=Word(n2w 0) ->creation_placement route msg.
Proof.
intros Target Range Frame Room Zero.
assert(Older:forall i,i<=168 ->gas_cell route msg i=gas_cell site msg i).
{ intros i Bound;unfold gas_cell;apply(table_older_words _ _ _ _ Frame);rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
rewrite Older in Zero by lia;rewrite Target in Zero;injection Zero as E.
destruct(Range E)as(_ & k & lo & hi & hp & warm & Cell & H & Al & Floor & _).
apply(creation_placement_keep site route msg (Older 32 ltac:(lia))).
intros key At;rewrite Cell in At;injection At as <-;auto.
Qed.
End Qz2e04.

Module Qz2e05.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qz2022 Qz3b5 Qz81 Qz479 Qz54 Qz477 Qz473 Qze1 Qz8b1 Qz18 Qz1e Qze3 Qz3 Qz5 Qz1 Qz2ac.
Open Scope N_scope.
Definition child_value:exp 64:=Var Local(strlit "child").
Definition deposit_test:=match creation_child_tail with Seq(If g _ _) _=>g|_=>Const(n2w 0)end.
Definition set_ev(e:exp 64):=Assign Global(strlit "ev")e.
Definition restore_snapshot:=discard_call(strlit "state_restore")[Var Local(strlit "snapshot")].
Example deposit_tail_shape:creation_child_tail=
Seq(If deposit_test
(Dec(strlit "parent")One(Var Global(strlit "ev"))
(Seq(set_ev child_value)
(Dec(strlit "err")One(Const(n2w 0))
(Seq deposit_catch_call(Seq(set_ev(Var Local(strlit "parent")))(panLang.Return child_value))))))panLang.Skip)
(Seq restore_snapshot(panLang.Return child_value)).
Proof. reflexivity. Qed.

Local Opaque evaluate creation_child_tail deposit_catch_call.
Section Scope.
Context {F:Type}(root:prog 64)(start:state 64 F).
Definition scoped_phrase (before after:state 64 F->Prop)(p:prog 64):=forall s r t,
reached root start p s ->before s ->evaluate(p,s)=(r,t) ->launch_flow r ->after t.
Lemma scoped_seq A B C p q:scoped_phrase A B p ->(forall s,B s ->C s) ->scoped_phrase B C q ->scoped_phrase A C(Seq p q).
Proof.
intros Left Done Right s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(L:reached root start p s)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(evaluate(p,s))as[[out|]u]eqn:P in E.
- injection E as <- <-;apply Done;exact(Left s _ u L Live P Flow).
- exact(Right u r t(reached_child _ _ _ _ _ _ At(seq_right_run p q s u P))(Left s _ u L Live P I)E Flow).
Qed.
Lemma scoped_decl (A B C:state 64 F->Prop)k sh e q:
(forall s v,A s ->eval s e=Some v ->B(set_var k v s)) ->
(forall s t,state_frame t=state_frame s ->C s ->C t) ->
scoped_phrase B C q ->scoped_phrase A C(Dec k sh e q).
Proof.
intros Push Pop Run s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection E as <- <-;contradiction].
destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|injection E as <- <-;contradiction].
lazymatch type of E with context[evaluate(q,?st)]=>set(en:=st)in E end.
destruct(evaluate(q,en))as[o u]eqn:Q in E;injection E as <- <-.
eapply(Pop u);[reflexivity|];exact(Run _ _ u(reached_child _ _ _ _ _ _ At(dec_run k sh e q s v V Sh))(Push s v Live V)Q Flow).
Qed.
Lemma scoped_if A B g p q:scoped_phrase A B p ->scoped_phrase A B q ->scoped_phrase A B(If g p q).
Proof.
intros L R s r t At Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try solve[injection E as <- <-;contradiction].
pose proof(branch_run g p q s w G)as Path;destruct(negb _)in Path,E;
[exact(L s r t(reached_child _ _ _ _ _ _ At Path)Live E Flow)|exact(R s r t(reached_child _ _ _ _ _ _ At Path)Live E Flow)].
Qed.
Lemma scoped_set_ev (A B:state 64 F->Prop)e:
(forall s v,reached root start(set_ev e)s ->A s ->eval s e=Some v ->B(set_global(strlit "ev")v s)) ->
scoped_phrase A B(set_ev e).
Proof.
intros Apply s r t At Live E Flow;unfold set_ev in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|injection E as <- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[exact(Apply s v At Live V)|contradiction].
Qed.

Context (P:state 64 F->Prop)(frame message:word 64).
Let named(s:state 64 F):=P s /\has_word s(strlit "child")frame /\has_word s(strlit "msg")message.
Let active(s:state 64 F):=P s /\active_child s frame.
Hypothesis M:mapped start.
Hypothesis same:forall s t,state_frame t=state_frame s ->P s ->P t.
Hypothesis ev_write:forall s v,mapped s ->P s ->P(set_global(strlit "ev")v s).
Let before_finish(s:state 64 F):=active s /\has_word s(strlit "msg")message.
Hypothesis catch:forall s r t,reached root start deposit_catch_call s ->active s ->has_word s(strlit "msg")message ->
evaluate(deposit_catch_call,s)=(r,t) ->launch_flow r ->active t.
Hypothesis restore:preserves_phrase root start P restore_snapshot.

Lemma return_child_keeps_P:preserves_phrase root start P(panLang.Return child_value).
Proof.
intros s r t At Ps E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as _ <-;
match goal with |-P ?st=>exact(same s st eq_refl Ps)end.
Qed.
Theorem placed_creation_tail:scoped_phrase named P creation_child_tail.
Proof.
rewrite deposit_tail_shape;apply(scoped_seq named P P);[|auto|apply(scoped_seq P P P);[exact restore|auto|exact return_child_keeps_P]].
apply scoped_if.
- apply(scoped_decl named named P);[|exact same|].
+ intros s v (Ps & Name & Msg) _;split;[exact(same s (set_var(strlit "parent")v s)eq_refl Ps)|].
split;unfold has_word in *;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;assumption.
+ apply(scoped_seq named before_finish P);[|intros s A;exact(proj1(proj1 A))|].
* apply scoped_set_ev;intros s v At (Ps & Name & Msg) E;change(FLOOKUP(locals s)(strlit "child")=Some v)in E.
unfold has_word in Name;rewrite Name in E;injection E as <-.
split;[|exact Msg];split;[apply ev_write;[exact(path_mapped _ _ _ _ M At)|exact Ps]|].
unfold active_child;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;reflexivity.
* apply(scoped_decl before_finish before_finish P);[|exact same|].
{ intros s v ((Ps & Ev) & Msg) _;split;[exact(conj(same s (set_var(strlit "err")v s)eq_refl Ps)Ev)|].
unfold has_word;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;exact Msg. }
apply(scoped_seq before_finish active P);[intros s r t At (A & Msg) E Flow;exact(catch s r t At A Msg E Flow)|intros s A;exact(proj1 A)|].
apply(scoped_seq active P P);[|auto|exact return_child_keeps_P].
apply scoped_set_ev;intros s v At (Ps & _) _;exact(ev_write s v(path_mapped _ _ _ _ M At)Ps).
- intros s r t At (Ps & _) E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as _ <-;exact Ps.
Qed.
End Scope.
End Qz2e05.

Module Qz2e06.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2022 Qz2e05 Qz161e Qze0 Qzd7f Qz3b5 Qz3b7 Qz896 Qz3b4 Qzc20 Qz5fa Qz1c6c Qz60c Qz479 Qz55 Qz54 Qz4f5 Qz18 Qz1e Qz2ac Qze3 Qz81 Qze1 Qz31e Qz477 Qz478 Qz473 Qzde Qz3de Qz159 Qz4f Qzddd Qz5 Qz3 Qz1 Qz173 Qz8b8 Qzef Qz9a Qz380 Qz382 Qz67 Qz1da.
Import Qzd6a Qz1e5d Qz11fd Qz323 Qz19d2 Qz1b57 Qz2ef Qz4a Qzd4.

Open Scope N_scope.
Local Opaque evaluate guest_table.
Definition after_creation_clear:=Seq(discard_call(strlit "mark_account_created")[Var Local(strlit "target")])
(Seq(discard_call(strlit "increment_nonce")[Var Local(strlit "target")])create_route).
Local Abbreviation clear:= (discard_call(strlit "destroy_storage")[Var Local(strlit "target")]).
Local Abbreviation target_exp:=(panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)])).
Local Abbreviation target_decl:=(Dec(strlit "target")One target_exp(Seq clear after_creation_clear)).
Lemma bind_prefix_step {F} mark target (u s:state 64 F) key sh f args b:
mark(DecCall key sh f args b)=false ->caller_path mark target u (DecCall key sh f args b)s ->
exists pc ls rt v mid,Qz81.entry_call s f args pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
child_run (DecCall key sh f args b)s b(set_var key v(set_locals(locals s)mid)) /\
caller_path mark target u b(set_var key v(set_locals(locals s)mid)).
Proof. intros Off Path;inversion Path;subst;try congruence;eauto 10 using continuation_run. Qed.

Lemma dec_prefix_value {F} mark target (u s:state 64 F) key sh e b:
mark(Dec key sh e b)=false ->caller_path mark target u (Dec key sh e b)s ->
exists v,eval s e=Some v /\sh=shape_of v /\caller_path mark target u b(set_var key v s).
Proof. intros Off Path;inversion Path;subst;try congruence;eauto 6. Qed.

Theorem cleared_creation_prefix {F}(en site:state 64 F)msg tx fence:
mapped en ->has_word en(strlit "msg")msg ->storage_before en tx fence ->
caller_path (child_binding(strlit "process_message"))create_route site creation_body en ->
exists z,reached creation_body en after_creation_clear z /\
caller_path (child_binding(strlit "process_message"))create_route site after_creation_clear z /\
memory_globals z=memory_globals en /\memaddrs z=memaddrs en /\be z=be en /\
forall key,gas_cell en msg 32=Word key ->has_word z(strlit "target")key.
Proof.
intros M Msg Storage Path;set(mk:=child_binding(strlit "process_message"))in *.
destruct(bind_prefix_step mk create_route site en (strlit "snapshot") One (strlit "state_snapshot") [] target_decl eq_refl Path)
as(p & ls & rt & value & mid & (vs & Args & Look & Tick) & Snap & Step & DecPath).
set(d:=set_var(strlit "snapshot")value(set_locals(locals en)mid))in *.
assert(Rd:reached creation_body en target_decl d)by(exact(reached_child _ _ _ _ _ _ (reached_root _ _) Step)).
rewrite(proj1 M)in Look.
pose proof(arithmetic_reader_sound 10(strlit "state_snapshot")eq_refl vs p ls rt Look (set_locals ls(dec_clock en))mid _ (proj1 M)Snap)as Data.
destruct(evaluate_invariants _ _ _ _ Snap)as(D & _ & B & _).
assert(Md:mapped d)by(exact(path_mapped _ _ _ _ M Rd)).
assert(DecStep:exists v,eval d target_exp=Some v /\One=shape_of v /\caller_path mk create_route site (Seq clear after_creation_clear)(set_var(strlit "target")v d)).
{ exact(dec_prefix_value _ _ _ _ _ _ _ _ eq_refl DecPath). }
destruct DecStep as(v & Read & Sh & SeqPath).
assert(Word:exists w,v=ValWord w).
{ exact(shaped_one v(eq_sym Sh)). }
destruct Word as(w & ->);set(caller:=set_var(strlit "target")(ValWord w)d)in *.
assert(Rc:reached creation_body en (Seq clear after_creation_clear)caller)
by(eapply reached_child;[exact Rd|eapply dec_run;[exact Read|reflexivity]]).
destruct(Qz19d2.path_seq_r _ _ mk create_route site _ _ caller Rc SeqPath eq_refl)as(z & Clear & Rest & Rz).
destruct(plain_call_none caller z _ _ Clear)as(pc & env & sh & v & fin & (argv & Actual & Lookup & Ck) & Execute & Shape & ->).
assert(Fn:FLOOKUP guest_table(strlit "destroy_storage")=Some([(strlit "addr",One)],(function_body guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Md) Fn Lookup)as ->.
assert(Empty:storage_before (set_locals env(dec_clock caller))tx fence).
{ refine(carried_storage_before en _ tx fence Storage D _ _).
- rewrite(f_equal snd Data:globals mid=globals en);reflexivity.
- intros a _ _;exact(f_equal(fun x=>fst x a)Data). }
pose proof(destroy_storage_empty_frame (set_locals env(dec_clock caller)) fin v Md (storage_before_empty _ tx fence Empty) Execute)as Clean.
destruct(evaluate_invariants _ _ _ _ Execute)as(D1 & _ & B1 & _).
exists(set_locals(locals caller)fin);split;[exact Rz|split;[exact Rest|split;[exact(eq_trans Clean Data)|split;[exact(eq_trans D1 D)|split;[exact(eq_trans B1 B)|]]]]].
intros key Cell;assert(Nd:has_word d(strlit "msg")msg)by(unfold d,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg).
destruct(frame_operand_cell d (strlit "msg")32 w Read)as(ptr & Named & ReadCell).
unfold has_word in Nd,Named;rewrite Nd in Named;injection Named as <-.
change(gas_cell mid msg 32=Word w)in ReadCell;unfold gas_cell in ReadCell;rewrite(f_equal fst Data:memory mid=memory en)in ReadCell;change(gas_cell en msg 32=Word w)in ReadCell;rewrite Cell in ReadCell;injection ReadCell as <-.
unfold caller,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz2e06.

Module Qz2e07.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1e60 Qz1e64 Qz1e5f Qz1e5e Qz17ca Qz15bf Qzf0d Qz1659 Qz15c3 Qzd65 Qz670 Qz8c5 Qz6a5 Qzc08 Qz6a8 Qzd60 Qz8f Qz8c3 Qz1c6 Qz184 Qz67 Qz1e62 Qz3 Qz5 Qz1e Qz18 Qz2ac Qz54 Qze1 Qz1 Qz8b7 Qzd62 Qzd4 Qz4a Qz159.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_mark_account_created).
Local Abbreviation spec:=(Build_record_table 56 20 24 8).
Theorem created_mark_registered {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:
let regular:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->
deployable_key_region s bs tx msg fence first owns ->evaluate(body,s)=(Some(panSem.Return ret),t) ->
(creation_cold_rows s tx fence ->creation_cold_rows t tx fence) /\reg t /\forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular reg Base M (Tables & Cat)(key & extra & Local & Group & Query)Run.
set(wide:=fun b len=>owns b len \/extra b len).
pose proof Group as(h & old & fresh & warm & Hp & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
assert(Member:List.In spec tx_rows)by(cbn[tx_rows List.In];tauto).
destruct(row_binding_member s tx _ fresh spec Tx Member)as(pre & stored & post & Rows & (Slot & _)).
change(evaluate(Seq(mark_read_call 56 "addr")(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(returning_sequence (mark_read_call 56 "addr")(panLang.Return(Const(n2w 0)))s t ret eq_refl Run)as(mid & Mark & Tail);apply return_zero_state in Tail;subst t.
destruct(returning_mark_read s mid 56 "addr" tx (table_address stored)key(proj1 M)Ts Slot Local Mark)
as(en & fin & value & Dst & K & V & Entry & E & Exit).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Cell:gas_cell en tx 56=Word(table_address stored)).
{ change(gas_cell(state_frame en)tx 56=Word(table_address stored));rewrite Entry;exact(proj2 Slot). }
destruct(registered_transaction_owned_set_mode false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop
spec (table_address stored) key (n2w 1)value wide (fun b len R=>or_introl(Base b len R)) Me
(registered_message_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(conj Group Cat))
Member ltac:(cbn;tauto)Cell(proj1 Query)(proj2 Query)Dst K V E)as((Gr & Catalog) & Words).
split.
{ intro Old.
assert(Seed:creation_cold_rows en tx fence).
{ change(creation_cold_rows(state_frame en)tx fence);now rewrite Entry. }
assert(G:runtime_tables_owning en bs tx msg fence first wide).
{ exact(proj1(registered_message_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry(conj Group Cat))). }
assert(Preserve:forall off,off<=64 ->gas_cell fin tx off=gas_cell en tx off).
{ intros off Hi;unfold gas_cell;apply(Words tx 72);[left;apply Base;left;left;right;auto|].
pose proof G as(h0 & os & fs & ws0 & _ & _ & _ & _ & Fit & _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt fence);lia);lia. }
change(creation_cold_rows(state_frame mid)tx fence);rewrite Exit;split.
- exact(creation_set_keeps_storage en fin bs tx msg fence first wide false spec (table_address stored)
key (n2w 1)value G Member ltac:(discriminate) Cell Me Dst K V E (proj1 Seed) (Preserve 32 ltac:(lia))).
-
exact(creation_set_keeps_account en fin bs tx msg fence first wide false spec (table_address stored)
key (n2w 1)value G Member ltac:(discriminate) Cell Me Dst K V E (proj2 Seed) (Preserve 16 ltac:(lia))). }
split.
- apply(registered_message_frame fin (empty_locals mid) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit).
exact(conj(runtime_table_restriction fin bs tx msg fence first wide owns(fun b len R=>or_introl R)Gr)Catalog).
- intros b len a R W.
exact(eq_trans(f_equal(fun z=>memory z a)Exit)(eq_trans(Words b len a(or_introl R)W)(f_equal(fun z=>memory z a)Entry))).
Qed.
End Qz2e07.

Module Qz2e08.
Import Qzd4 Qz19d2.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2e06 Qz1e5d Qz2022 Qz2e05 Qz161e Qze0 Qzd7f Qz3b5 Qz3b7 Qz896 Qz3b4 Qzc20 Qz5fa Qz1c6c Qz60c Qz479 Qz55 Qz54 Qz4f5 Qz18 Qz1e Qz2ac Qze3 Qz81 Qze1 Qz31e Qz477 Qz478 Qz473 Qzde Qz3de Qz159 Qz4f Qzddd Qz5 Qz3 Qz1 Qz173 Qz8b8 Qzef Qz9a Qz380 Qz382 Qz67 Qz1da.
Open Scope N_scope.
Local Example creation_message_site:prefix_target(child_binding(strlit "process_message"))[strlit "msg"]creation_body=
Some(DecCall(strlit "child")One(strlit "process_message")[Var Local(strlit "msg")]creation_child_tail).
Proof. reflexivity. Qed.
Lemma finish_message_entry {F}(s:state 64 F) p ls rt msg:
code s=guest_table ->has_word s(strlit "msg")msg ->
Qz81.entry_call s(strlit "create_finish")[Var Local(strlit "msg");Var Local(strlit "child")]p ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "msg")msg.
Proof.
intros C Msg (vs & V & L & _).
cbn[extra.OPT_MMAP eval]in V;rewrite Msg in V;destruct(FLOOKUP(locals s)(strlit "child"))as[kid|]in V;[injection V as <-|discriminate V].
assert(Fn:FLOOKUP guest_table(strlit "create_finish")=Some([(strlit "msg",One);(strlit "child",One)],(function_body guestFn_create_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as <- <- <-;reflexivity|discriminate L].
Qed.
Section Return.
Context {F:Type}(entry last:state 64 F)(v:panSem.v 64)(P:state 64 F->Prop).
Local Abbreviation root:=creation_body.
Hypotheses (M:mapped entry)(Run:evaluate(root,entry)=(Some(panSem.Return v),last)).
Hypothesis same:forall s t,state_frame t=state_frame s ->P s ->P t.
Hypothesis move:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Hypothesis ev_write:forall s val,mapped s ->P s ->P(set_global(strlit "ev")val s).
Hypothesis empty:global_word entry(strlit "evm_empty").
Hypothesis heap:forall s,P s ->exists h,heap_ptr_at s h /\alignment.aligned 3 h /\w2n h<=w2n heap_limit.
Hypothesis transfer:forall s t h,mapped s ->table_heap_frame s t h h ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t.
Hypothesis restore:forall q args,calls_here q(strlit "state_restore")args ->preserves_invocation root entry P q(strlit "state_restore")args.
Hypothesis finish:forall q args s p ls rt r z child msg,has_word entry(strlit "msg")msg ->has_word(set_locals ls(dec_clock s))(strlit "msg")msg ->calls_here q(strlit "create_finish")args ->
reached root entry q s ->P s ->Qz8b1.active_child s child ->frame_record child ->
Qz81.entry_call s(strlit "create_finish")args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,z) ->finish_or_error r ->P z.
Hypothesis placed:forall s t fr,reached root entry process_body s ->evaluate(process_body,s)=(Some(panSem.Return(ValWord fr)),t) ->frame_record fr.
Local Opaque evaluate guest_table creation_child_tail deposit_catch_call.

Lemma create_restore_discard args:preserves_phrase root entry P(discard_call(strlit "state_restore")args).
Proof.
refine(mapped_invariant_check root entry P(fun _=>false)(fun g=>bool_decide(g=strlit "state_restore")) _ M move _ _ _).
- intros q Bad;discriminate Bad.
- intros q g es H Here;apply bool_decide_spec in H;subst g;exact(restore q es Here).
- cbn[discard_call invariant_check local_destination];apply bool_decide_spec;reflexivity.
Qed.
Local Abbreviation after_mark:=(Seq(discard_call(strlit "increment_nonce")[Var Local(strlit "target")])create_route).
Theorem placed_creation_return msg tx fence (Q:state 64 F->Prop):has_word entry(strlit "msg")msg ->
storage_before entry tx fence ->
(forall s t,mapped s ->memory_globals s=memory_globals entry ->memaddrs s=memaddrs entry ->
be s=be entry ->(forall key,gas_cell entry msg 32=Word key ->has_word s(strlit "target")key) ->
evaluate(discard_call(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->P s ->P t /\Q t) ->
(forall s t,reached root entry (discard_call(strlit "increment_nonce")[Var Local(strlit "target")])s ->Q s ->P s ->
evaluate(discard_call(strlit "increment_nonce")[Var Local(strlit "target")],s)=(None,t) ->P t) ->
(forall s ls rt fr mid,caller_path(child_binding(strlit "process_message"))create_route s root entry ->
reached root entry create_route s ->Qz81.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "msg")msg ->P s ->
evaluate(process_body,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord fr)),mid) ->P mid) ->
P entry ->P last.
Proof.
intros Msg Storage Mark Nonce Process Initial.
destruct(checked_prefix_path _ _ _ _ creation_message_site root entry entry last v(reached_root _ _)Run)as(s & end_ & Path & At & Slots & Eval).
destruct(cleared_creation_prefix entry s msg tx fence M Msg Storage Path)as(z & AtZ & Rest & Data & Dom & Byte & Named).
destruct(Qz19d2.path_seq_r root entry _ create_route s _ after_mark z AtZ Rest eq_refl)as(marked & Execute & After & AtMark).
destruct(Mark z marked (path_mapped _ _ _ _ M AtZ)Data Dom Byte Named Execute (move entry z M Data Dom Byte Initial))as(Pm & Key).
destruct(Qz19d2.path_seq_r root entry _ create_route s _ create_route marked AtMark After eq_refl)as(charged & Inc & EndPath & _).
pose proof(Qz1b57.path_at _ _ _ _ EndPath eq_refl)as SameSite;subst charged.
pose proof(Nonce marked s (reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))Key Pm Inc)as Ps.
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Eval)as(u & U & Close);rewrite Run in U;injection U as <-.
destruct(returning_binding_state _ _ _ _ _ root entry s end_ v At Eval)as(vs & p & ls & rt & val & mid & last_ & Args & Look & Inside & Child & InTail & Tail & End).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(mapped_body s _ _ _ _ _ _ _ _ (proj1 Ms)process_decl Look)as ->.
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Eval Args Look Child))as(fr & ->).
pose proof(returning_binding_consumes_clock _ _ _ _ _ _ _ _ Eval)as Tick.
assert(Enter:Qz81.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt)by(exists vs;repeat split;try assumption;lia).
assert(MsgCall:has_word(set_locals ls(dec_clock s))(strlit "msg")msg).
{ assert(Smsg:has_word s(strlit "msg")msg)by(unfold has_word;rewrite(Slots _ (or_introl eq_refl));exact Msg).
cbn[extra.OPT_MMAP eval]in Args;rewrite Smsg in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),process_decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- <-|discriminate Look];reflexivity. }
pose proof(Process s ls rt fr mid Path At Enter MsgCall Ps Child)as B.
set(en:=set_var(strlit "child")(ValWord fr)(set_locals(locals s)mid))in *.
assert(Name:has_word en(strlit "child")fr)by(unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Message:has_word en(strlit "msg")msg).
{ unfold en,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Slots (strlit "msg") (or_introl eq_refl));exact Msg. }
assert(Catch:forall x r out,reached root entry deposit_catch_call x ->
P x /\Qz8b1.active_child x fr ->has_word x(strlit "msg")msg ->
evaluate(deposit_catch_call,x)=(r,out) ->launch_flow r ->P out /\Qz8b1.active_child out fr).
{ apply placed_deposit_catch;[exact M|exact(placed _ _ _ Inside Child)|exact empty|exact same|exact move|exact heap|exact transfer|].
intros q f es [->| ->] Here u p ls0 rt0 r outstate Visit Previous Active Origin Enter0 Exec Flow.
- destruct(Origin eq_refl)as(-> & Bound).
exact(finish q _ u p ls0 rt0 r outstate fr msg Msg (finish_message_entry u p ls0 rt0 msg (path_code _ _ (proj1 M)_ _ Visit) Bound Enter0) Here Visit Previous Active (placed _ _ _ Inside Child) Enter0 Exec Flow).
- exact(restore q es Here u p ls0 rt0 r outstate Visit Previous Enter0 Exec Flow). }
pose proof(placed_creation_tail root entry P fr msg M same ev_write Catch (create_restore_discard [Var Local(strlit "snapshot")])
en _ last_ InTail (conj(same mid en eq_refl B)(conj Name Message))Tail I)as L.
apply(same last_ last);[rewrite Close,End;reflexivity|exact L].
Qed.
End Return.
End Qz2e08.

Module Qz2e09.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qz15bf Qzf0d Qzddd Qz159 Qz107e Qz2ac Qz18 Qz1e.
Open Scope N_scope.

(* process_create_message installs the child in ev and restores the parent after
   create_finish. The registered packet only depends on the named heap roots. *)
Theorem registered_ev_update {F}(s:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes v:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
registered_heap (set_global(strlit "ev")v s) bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes.
Proof.
intros M Owned Room Reg.
pose proof(proj1 Reg)as(h & old & fresh & warm & Ptr & Al & Max & _).
assert(Names:forall k,k<>strlit "ev" ->
FLOOKUP(globals(set_global(strlit "ev")v s))k=FLOOKUP(globals s)k).
{ intros k K;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE;destruct(decide(strlit "ev"=k));congruence. }
apply(registered_table_heap_frame s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Reg Owned Room).
- constructor;[exact Ptr|unfold heap_ptr_at;rewrite Names by discriminate;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Names;discriminate|apply Names;discriminate|reflexivity|reflexivity|reflexivity].
- apply Names;discriminate.
- apply Names;discriminate.
Qed.
End Qz2e09.

Module Qz2e0a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2022 Qz1 Qz1e5d Qz2e08 Qz15bf Qz15c3 Qzf0d Qz3de Qz450 Qz5d5 Qz897 Qz18 Qz1e Qz3b5 Qz159 Qz81 Qz479 Qz55 Qz54 Qz2ac Qze3 Qz8b8 Qze1 Qz31e Qz150a Qz2e09 Qzddd Qz473 Qz3 Qz5 Qzde Qz4f.
Import Qz1e60 Qz1bd4 Qz670 Qzd4.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_increment_nonce).
Section Nonce.
Context {F:Type}(entry last:state 64 F)(ret:panSem.v 64)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition nonce_site_effect f:=forall en z v,reached body entry f en ->
(forall key,has_word entry(strlit "addr")key ->has_word en(strlit "addr")key) ->reg en ->creation_cold_rows en tx fence ->
evaluate(f,en)=(Some(panSem.Return v),z) ->reg z /\forall a,watch a ->memory z a=memory en a.
Definition nonce_getter_effect:=forall en z v,reached body entry (function_body guestFn_get_account) en ->
(forall key,has_word entry(strlit "addr")key ->has_word en(strlit "addr")key) ->reg en ->creation_cold_rows en tx fence ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return v),z) ->creation_cold_rows z tx fence /\ reg z /\forall a,watch a ->memory z a=memory en a.
Definition nonce_commit_post (Q:state 64 F->Prop):=let f:=function_body guestFn_modify_state_commit in forall en z v,reached body entry f en ->
(forall key,has_word entry(strlit "addr")key ->has_word en(strlit "addr")key) ->reg en ->creation_cold_rows en tx fence ->
evaluate(f,en)=(Some(panSem.Return v),z) ->Q z /\reg z /\forall a,watch a ->memory z a=memory en a.
Theorem registered_nonce_return_post (Q:state 64 F->Prop):
(forall s t,state_frame t=state_frame s -> Q s -> Q t) ->
mapped entry ->evaluate(body,entry)=(Some(panSem.Return ret),last) ->reg entry ->creation_cold_rows entry tx fence ->
owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
nonce_getter_effect ->nonce_commit_post Q ->
Q last /\reg last /\forall a,watch a ->memory last a=memory entry a.
Proof.
intros FrameQ M Run Init Cold Owned Room Before Read Commit.
set(P:=fun s:state 64 F=>reg s /\forall a,watch a ->memory s a=memory entry a).
assert(SameP:forall s t,state_frame t=state_frame s ->P s ->P t).
{ intros s t E (R & W);split;[exact(registered_message_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
refine(returning_increment_nonce_to entry last ret (fun s=>creation_cold_rows s tx fence /\P s) (fun s=>Q s /\P s) M
(conj Cold(conj Init(fun _ _=>eq_refl))) _ _ _ _ _ _ Run).
- intros s t E (C & R);split;[change(creation_cold_rows(state_frame t)tx fence);now rewrite E|exact(SameP s t E R)].
- intros s t E (Q0 & Ps);exact(conj(FrameQ s t E Q0)(SameP s t E Ps)).
- intros en z v At Arg (C & R & W) Ev;destruct(Read en z v At Arg R C Ev)as(C0 & Final & Keep).
exact(conj C0(conj Final(fun a K=>eq_trans(Keep a K)(W a K)))).
- intros pre _ (_ & (Gr & _) & _);destruct Gr as(h & os & fs & ws0 & Ptr & A & Max & _);exists h;auto.
- intros pre updated h top At (C & R & W) Frame Names.
split;[exact(creation_cold_heap pre updated bs tx msg fence first owns h top (proj1 R) C Frame)|].
split;[refine(registered_table_heap_frame pre updated _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top
(path_mapped _ _ _ _ M At) R Owned Room Frame _ _);apply Names;cbn;tauto|].
pose proof(proj1 R)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as <-.
intros a K;rewrite(table_older_words _ _ _ _ Frame);[exact(W a K)|pose proof(Before a K);pose proof(Fits packet bytes Owned);lia].
- intros en z v At Arg (C & R & W) Ev;destruct(Commit en z v At Arg R C Ev)as(Qend & Final & Keep).
exact(conj Qend(conj Final(fun a K=>eq_trans(Keep a K)(W a K)))).
Qed.



End Nonce.
End Qz2e0a.

Module Qz2e0b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz17ca Qz15bf Qzf0d Qz1659 Qz15c3 Qzd65 Qz670 Qz8c5 Qz6a5 Qzc08 Qz6a8 Qzd60 Qz8f Qz8c3 Qz1c6 Qz184 Qz67 Qz1e62 Qz3 Qz5 Qz1e Qz18 Qz2ac Qz54 Qze1 Qz1 Qz8b7 Qzd62 Qzd4 Qz4a Qz159.
Import Qz1e60 Qz2e06 Qz2e03 Qz11fd Qz2022 Qz2e07 Qz2ef Qz15b0 Qz81 Qz55.
Import extra.
Import Qz2e0a Qz1bd4 Qze3 Qz81 Qz673.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_increment_nonce).
Definition marked_creation_target {F}(s:state 64 F)bs tx msg fence first owns:=
(exists key,has_word s(strlit "target")key /\gas_cell s msg 32=Word key) /\
creation_key_at_route s bs tx msg fence first owns /\creation_cold_rows s tx fence.
Section Nonce.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s o:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first o packet bytes).
Definition creation_nonce_children:=forall en fin v key (extra:word 64->N->Prop),
let wide:=fun b len=>owns b len \/extra b len in
reached Qz3b5.creation_body entry body en ->evaluate(body,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
has_word en(strlit "addr")key ->owned_query 20 wide key ->reg en wide ->creation_cold_rows en tx fence ->
nonce_getter_effect en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch /\
nonce_site_effect en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch(function_body guestFn_modify_state_commit).


Definition creation_nonce_children_post (Q:state 64 F->Prop):=forall en fin v key (extra:word 64->N->Prop),
let wide:=fun b len=>owns b len \/extra b len in
reached Qz3b5.creation_body entry body en ->evaluate(body,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
has_word en(strlit "addr")key ->owned_query 20 wide key ->reg en wide ->creation_cold_rows en tx fence ->
nonce_getter_effect en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch /\
nonce_commit_post en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch Q.
Theorem marked_nonce_call_post (s t:state 64 F)(Q:state 64 F->Prop):
(forall u v,state_frame v=state_frame u ->Q u ->Q v) ->
let call:=discard_call(strlit "increment_nonce")[Var Local(strlit "target")] in
mapped s ->reached Qz3b5.creation_body entry call s ->lower<=clock t ->
marked_creation_target s bs tx msg fence first owns ->reg s owns ->
owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
creation_nonce_children_post Q ->evaluate(call,s)=(None,t) ->
Q t /\reg t owns /\forall a,watch a ->memory t a=memory s a.
Proof.
intros FrameQ call M At Time ((arg & LocalKey & Cell) & (key & extra & Target & Gr & Operand) & Cold) R Owned Room Before Children Ev.
rewrite Target in Cell;injection Cell as <-.
destruct(plain_call_none s t _ _ Ev)as(pc & ls & sh & v & fin & Enter & Execute & Shape & ->).
pose proof Enter as(args & Actual & Lookup & Tick).
assert(Fn:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(body,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(w & -> & Addr & ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold has_word in LocalKey;rewrite LocalKey in Actual;injection Actual as <-.
set(en:=set_locals ls(dec_clock s))in *;set(wide:=fun b len=>owns b len \/extra b len).
assert(Ren:reg en wide)by(exact(registered_message_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl (conj Gr (proj2 R)))).
assert(Visit:reached Qz3b5.creation_body entry body en)by(eapply reached_child;[exact At|eapply called_run;exact Enter]).
destruct(Children en fin v key extra Visit Execute Time Addr Operand Ren Cold)as(Read & Commit).
destruct(registered_nonce_return_post en fin v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes wide watch Q FrameQ
M Execute Ren Cold (or_introl Owned) Room Before Read Commit)as(Qend & Final & Keep).
pose proof(registered_message_frame fin (set_locals(locals s)fin) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Final)as(G & C).
split;[exact(FrameQ fin (set_locals(locals s)fin) eq_refl Qend)|split];[exact(conj(runtime_table_restriction _ bs tx msg fence first wide owns(fun b len R=>or_introl R)G)C)|exact Keep].
Qed.

Theorem marked_nonce_call (s t:state 64 F):
let call:=discard_call(strlit "increment_nonce")[Var Local(strlit "target")] in
mapped s ->reached Qz3b5.creation_body entry call s ->lower<=clock t ->
marked_creation_target s bs tx msg fence first owns ->reg s owns ->
owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
creation_nonce_children ->evaluate(call,s)=(None,t) ->
reg t owns /\forall a,watch a ->memory t a=memory s a.
Proof.
intros call M At Time Mark R Own Room Before Children Run.
refine(proj2(marked_nonce_call_post s t (fun _=>True) (fun _ _ _ _=>Logic.I) M At Time Mark R Own Room Before _ Run)).
intros en fin v key extra wide NAt Ev Cut Addr Query R0 Cold.
destruct(Children en fin v key extra NAt Ev Cut Addr Query R0 Cold)as(Read & Commit).
split;[exact Read|intros u z rv Reach Arg Reg Rows Ret;exact(conj Logic.I(Commit u z rv Reach Arg Reg Rows Ret))].
Qed.
End Nonce.
End Qz2e0b.

Module Qz2e0c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz8b1 Qz477 Qz1e84 Qz201d Qz2024 Qz2025 Qz2e0b Qz2022 Qzd4 Qz1 Qz1e5d Qz2e08 Qz15bf Qz15c3 Qzf0d Qz3de Qz450 Qz5d5 Qz897 Qz18 Qz1e Qz3b5 Qz159 Qz81 Qz479 Qz55 Qz54 Qz2ac Qze3 Qz8b8 Qze1 Qz31e Qz150a Qz2e09 Qzddd Qz473 Qz3 Qz5 Qzde Qz4f.
Open Scope N_scope.

Import Qz201b.
Local Example finish_body:ep_bodyof(strlit "create_finish")=function_body guestFn_create_finish.
Proof. vm_compute;reflexivity. Qed.
Import Qze0 Qz3b7 Qz1da.
Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition creation_process_site:=forall s ls rt child z,
caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
reached creation_body entry create_route s ->
Qz81.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt ->
let call:=set_locals ls(dec_clock s)in has_word call(strlit "msg")msg ->
evaluate(process_body,call)=(Some(panSem.Return(ValWord child)),z) ->lower<=clock z ->
reg call ->(forall a,watch a ->memory call a=memory entry a) ->reg z /\forall a,watch a ->memory z a=memory call a.
Definition creation_restore_sites:=forall q args s child ls rt r z,
reached creation_body entry q s ->calls_here q(strlit "state_restore")args ->
Qz81.entry_call s(strlit "state_restore")args child ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(child,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
reg call ->reg z /\forall a,watch a ->memory z a=memory call a.
Definition creation_plain_sites:=creation_process_site /\creation_restore_sites.
Definition creation_deposit_origin (call:state 64 F) ptr:=
exists finish install last val,
reached creation_body entry(function_body guestFn_create_finish)finish /\
reached(function_body guestFn_create_finish)finish creation_install_tail install /\
evaluate(creation_install_tail,install)=(Some(panSem.Return val),last) /\
reached creation_install_tail install(function_body guestFn_set_code)call /\
heap_ptr_at install ptr /\deposit_address install call ptr /\has_word install(strlit "msg")msg /\
w2n msg+176<=w2n ptr /\forall a,watch a ->memory install a=memory entry a.
Definition creation_call_sites:=creation_plain_sites /\
(forall site fin hp len value,reached creation_body entry (function_body guestFn_set_code)site ->
creation_deposit_origin site hp ->has_word site(strlit "code")hp ->has_word site(strlit "code_len")len ->
w2n len<=65536 ->w2n hp+w2n len<=w2n heap_limit ->
evaluate(function_body guestFn_set_code,site)=(Some(panSem.Return value),fin) ->
lower<=clock fin ->reg site ->reg fin /\forall a,watch a ->memory fin a=memory site a).

Theorem placed_registered_return last val:mapped entry ->evaluate(creation_body,entry)=(Some(panSem.Return val),last) ->
lower<=clock last ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
global_word entry(strlit "evm_empty") ->
(forall s t fr,reached creation_body entry Qz1da.process_body s ->
evaluate(Qz1da.process_body,s)=(Some(panSem.Return(ValWord fr)),t) ->frame_record fr) ->
has_word entry(strlit "msg")msg ->storage_before entry tx fence ->
(forall (s t:state 64 F),mapped s ->memory_globals s=memory_globals entry ->memaddrs s=memaddrs entry ->be s=be entry ->
(forall key,gas_cell entry msg 32=Word key ->has_word s(strlit "target")key) ->
evaluate(discard_call(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->reg s ->
marked_creation_target t bs tx msg fence first owns /\reg t /\forall a,watch a ->memory t a=memory s a) ->
creation_nonce_children entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch ->creation_call_sites ->reg entry ->reg last /\forall a,watch a ->memory last a=memory entry a.
Proof.
intros M Run Time Owned Room Before Empty Place Msg Storage Mark Nonce ((Process & Restore) & Install) Init.
set(P:=fun s:state 64 F=>reg s /\forall a,watch a ->memory s a=memory entry a).
assert(Same:forall s t,state_frame t=state_frame s ->P s ->P t).
{ intros s t E (R & W);split;[exact(registered_message_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
assert(Heap:forall s,P s ->exists h,heap_ptr_at s h /\alignment.aligned 3 h /\w2n h<=w2n heap_limit).
{ intros s ((G & _) & _);destruct G as(h & old & fresh & warm & Ptr & Al & Max & _);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->P s ->P t).
{ intros s t h Ms Fr A I (R & W);split;[exact(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)|].
pose proof(proj1 R)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(table_heap_before _ _ _ _ Fr)as Eq;pose proof(eq_trans(eq_sym Ptr)Eq)as Ident;injection Ident as <-.
intros a K;rewrite(table_older_words _ _ _ _ Fr);[exact(W a K)|pose proof(Before a K);pose proof(Fits packet bytes Owned);lia]. }
assert(Move:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E D B Ps;destruct(Heap _ Ps)as(h & Ptr & Al & Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact D|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|exact Ps]. }
refine(placed_creation_return entry last val P M Run Same Move _ Empty Heap Transfer _ _ Place msg tx fence (fun s=>marked_creation_target s bs tx msg fence first owns) Msg Storage _ _ _ (conj Init(fun _ _=>eq_refl))).
- intros s v Ms (R & W);split;[exact(registered_ev_update s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v Ms Owned Room R)|exact W].
- intros q args Here s child ls rt r z At (R & W) Enter E Flow.
pose proof(entry_reached creation_body entry q s (strlit "state_restore") args child ls rt At Here Enter)as Visit.
pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Run,E in T;cbn[snd]in T.
destruct(Restore q args s child ls rt r z At Here Enter E Flow ltac:(lia)
(registered_message_frame s (set_locals ls(dec_clock s)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R))as(Rt & Keep).
exact(conj Rt(fun a K=>eq_trans(Keep a K)(W a K))).
- intros q args s body ls rt r z child message Original BoundMsg Here At Ps Active Fr Enter E Flow.
unfold has_word in Original,Msg;rewrite Msg in Original;injection Original as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:body=function_body guestFn_create_finish).
{ rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Ms) Enter).
exact finish_body. }
subst body;set(call:=set_locals ls(dec_clock s))in *.
pose proof(entry_reached creation_body entry q s _ args _ ls rt At Here Enter)as Visit.
destruct r as[[| | | |ret|tag err|event]|];try contradiction.
+ destruct(returning_deposit_prefix P child Fr Move Heap Transfer call z ret Ms Active (Same s call eq_refl Ps) E)
as(len & site & done_ & Path & Narg & Small & MsgSlot & Act & ExecInit & Exec & Close).
apply Close;pose proof(reached_trans _ _ _ _ _ _ Visit Path)as To.
assert(R:reg done_ /\forall a,watch a ->memory done_ a=memory site a).
{ refine(registered_code_install site done_ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch len _ (path_mapped _ _ _ _ M To)
Owned Room Before Narg Small _ Exec I (proj1 ExecInit)).
intros x fin hp v Step Code Len Range Ptr Addr Rx Ex.
pose proof(reached_trans _ _ _ _ _ _ To Step)as AtSet.
pose proof(reached_return_time _ _ _ _ AtSet)as T;rewrite Run,Ex in T;cbn[snd]in T.
refine(Install x fin hp len v AtSet _ Code Len Small Range Ex ltac:(lia) Rx).
exists call,site,done_,ret;refine(conj Visit(conj Path(conj Exec(conj Step(conj Ptr(conj Addr(conj _ (conj _ (proj2 ExecInit))))))))).
- unfold has_word;rewrite MsgSlot;exact BoundMsg.
- pose proof(proj1(proj1 ExecInit))as(h & os & fs & ws0 & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(eq_trans(eq_sym H)Ptr)as Equal;injection Equal as <-;pose proof(Bounds packet bytes Owned);lia. }
exact(conj(proj1 R)(fun a K=>eq_trans(proj2 R a K)(proj2 ExecInit a K))).
+ change(tag=strlit "EvmErr")in Flow;subst tag.
exact(caught_deposit_prefix P child Fr Move Heap Transfer call z err Ms (conj(Same s call eq_refl Ps)Active) E).
- intros s t Ms Data Dom Byte Named Eval (Rs & Old);destruct(Mark s t Ms Data Dom Byte Named Eval Rs)as(Key & Rt & Keep).
exact(conj(conj Rt(fun a W=>eq_trans(Keep a W)(Old a W)))Key).
- intros s t At Key (Rs & Old) Eval;pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,Eval in T;cbn[snd]in T.
destruct(marked_nonce_call entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s t
(path_mapped _ _ _ _ M At) At ltac:(lia) Key Rs Owned Room Before Nonce Eval)as(Rt & Keep).
exact(conj Rt(fun a W=>eq_trans(Keep a W)(Old a W))).
- intros s ls rt fr z Path At Enter Name (R & W) Ev.
pose proof(entry_reached creation_body entry create_route s (strlit "process_message") [Var Local(strlit "msg")] process_body ls rt At ltac:(split;reflexivity) Enter)as Inside.
pose proof(reached_return_time _ _ _ _ Inside)as Cut;rewrite Run,Ev in Cut;cbn[snd]in Cut.
destruct(Process s ls rt fr z Path At Enter Name Ev ltac:(lia)
(registered_message_frame s (set_locals ls(dec_clock s)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R) W)as(Rt & Cells).
exact(conj Rt(fun a Wa=>eq_trans(Cells a Wa)(W a Wa))).
Qed.
End Registration.
End Qz2e0c.

Module Qz2e0d.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz2e0c Qz8b8 Qz897 Qz3de Qz450 Qz1e62 Qz1e61 Qz1e6e Qz1d2a Qz15bf Qz3 Qz1e Qz18 Qz81 Qze1 Qz2ac Qz159 Qz1620 Qz670 Qz8b7 Qzd65 Qzd62.
Open Scope N_scope.

Import SourceSemantics.
Import Qz1e14 Qz17ea Qz8d7 Qz5d5 Qz1631 Qz44f Qzf0d Qz957 Qz8e9 Qzcee Qzd14 Qze3 Qz31e Qz477 Qz1 Qz4f Qzd64.
Import panProps.

Import Qz17e9 Qz23 Qz1659.
Import finite_map.
Import string.
Import mlstring.
Import Qzd5d Qz1e60 Qz1e64 Qz673 Qz1e5d Qz3b5 Qzddd.
Import panLang.
Import Qz616 Qz1d47 Qz1d35 Qz1c6c Qz60c Qz479.
Theorem creation_read_cold_return (body:prog 64) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:
creation_read_root body ->invariant_check pure_statement(phrase_tree_check account_witness_site deployable_leaf 7)body=true ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let registered:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
wrapper_packet_origin start lower body en msg packet ->reached Qz1e.entry_call start body en ->
evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(exists key,has_word en(strlit "addr")key /\owned_query 20 owns key) ->
read_updates_at en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet) owns watch body ->
registered en ->creation_cold_rows en tx fence ->
creation_cold_rows mid tx fence /\registered mid /\forall a,watch a ->memory mid a=memory en a.
Proof.
intros Source Checked D start registered U P Nib Sponge Pl Root At Run Cut Room Before Sub Key Updates Init Storage.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Protect:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
refine(read_observed en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns watch Room (Sub _ _ (or_intror(conj eq_refl eq_refl))) Before
body Checked (fun s=>creation_cold_rows s tx fence) mid val _ _ _ Me Run Cut Updates Init Storage).
- intros s z h top Reg Frame Q.
pose proof(proj1 Reg)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & Fm & Ff & Fh & _).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as E;injection E as <-.
refine(creation_cold_older s z bs tx msg fence first owns (proj1 Reg) Protect Q (table_memory_domain _ _ _ _ Frame)(table_byte_order _ _ _ _ Frame)(table_transaction_pointer _ _ _ _ Frame) _).
intros a L H;apply(table_older_words _ _ _ _ Frame);lia.
- intros site f args x child ls rt r z ->;exact(creation_cold_setter body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns Source Me Sub Key site args x child ls rt r z).
- intros child x z v Kind To Ev End Reg Q.
destruct(proj2 Updates child x z v Kind To Ev End Reg)as(Rz & _).
pose proof(proj1 Reg)as(h & os & fs & ws0 & Ptr & _ & Max & TxLo & _ & Fm & Ff & Fh & _ & Ts & _).
pose proof(proj1 Rz)as(h0 & os0 & fs0 & ws1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & TsZ & _).
pose proof(reached_trans _ _ _ _ _ _ At To)as Visit.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet child x pl D Root To Nib)as(nib & Bound & Gap).
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Code.
refine(creation_cold_older x z bs tx msg fence first owns (proj1 Reg) Protect Q (proj1(evaluate_invariants _ _ _ _ Ev))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ev))))(eq_trans TsZ(eq_sym Ts)) _).
intros a L H;destruct Kind as[->| ->].
+ apply(witness_word_kept x z a v Code);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia) Bound);try assumption;lia.
+ apply(witness_word_kept_sr x z a v Code);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia) Bound);try assumption;lia.
Qed.

Theorem deployable_storage_return input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let body:=function_body guestFn_account_deployable in
let registered:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
wrapper_packet_origin start lower body en msg packet ->reached Qz1e.entry_call start body en ->
evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(exists key,has_word en(strlit "addr")key /\owned_query 20 owns key) ->
deployable_updates en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet) owns watch ->
registered en ->creation_cold_rows en tx fence ->
creation_cold_rows mid tx fence /\registered mid /\forall a,watch a ->memory mid a=memory en a.
Proof.
apply(creation_read_cold_return (function_body guestFn_account_deployable) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val (or_introl eq_refl) deployable_body_checked).
Qed.
End Qz2e0d.

Module Qz2e0e.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz8b8 Qz897 Qz3de Qz450 Qz1e62 Qz1e61 Qz1d2a Qz15bf Qz3 Qz1e Qz18 Qz81 Qze1 Qz2ac Qz159 Qz1620 Qz670 Qz8b7 Qzd65 Qzd62.
Open Scope N_scope.

Import SourceSemantics.
Import Qz1e14 Qz17ea Qz8d7 Qz5d5 Qz1631 Qz44f Qzf0d Qz957 Qz8e9 Qzcee Qzd14 Qze3 Qz31e Qz477 Qz1 Qz4f Qzd64.
Import panProps.

Import Qz17e9 Qz23 Qz1659.
Import finite_map.
Import string.
Import mlstring.
Import Qz1e60 Qz2e0d Qz673 Qz1e5d Qz3b5 Qzddd.
Import panLang.
Import Qz616 Qz1d47 Qz60c Qz1d35 Qz1c6c Qz55 Qz184 Qz479.
Local Abbreviation getter:=(function_body guestFn_get_account).
Example nonce_getter_checked:invariant_check pure_statement(phrase_tree_check account_witness_site deployable_leaf 7)getter=true.
Proof. vm_compute;reflexivity. Qed.
Theorem nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word 64->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached Qz1e.entry_call start getter en ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->reg en ->creation_cold_rows en tx fence ->
creation_cold_rows mid tx fence /\reg mid /\forall a,watch a ->memory mid a=memory en a.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand Init Cold.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(creation_read_cold_return getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val
(or_intror(or_introl eq_refl)) nonce_getter_checked D U P Nib Sponge Bl Origin Root Run Time Room
(fun a W=>proj2(Range a W)) Sub (ex_intro _ key(conj Addr Operand)) _ Init Cold).
split;[exact(creation_read_setters getter en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch
(or_intror(or_introl eq_refl)) Me Sub Covered (ex_intro _ key(conj Addr Operand)))|].
intros body x z v Kind At Ev Cut R.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet body x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(path_code _ _ (proj1 M) _ _ To)as C.
split.
- exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto) D To Bound ltac:(lia) ltac:(lia) ltac:(lia) U P R Ev Cut).
- destruct(proj1 R)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros a W;destruct(Range a W);pose proof(Fits packet (w2n stop-w2n packet)(Sub _ _ (or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
+ apply(witness_word_kept x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
+ apply(witness_word_kept_sr x z a v C);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
Qed.
End Qz2e0e.

Module Qz2e0f.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz8b8 Qz897 Qz3de Qz450 Qz1e62 Qz1e61 Qz1d2a Qz15bf Qz3 Qz1e Qz18 Qz81 Qze1 Qz2ac Qz159 Qz1620 Qz670 Qz8b7 Qzd65 Qzd62.
Open Scope N_scope.

Import SourceSemantics.
Import Qz1e14 Qz17ea Qz8d7 Qz5d5 Qz1631 Qz44f Qzf0d Qz957 Qz8e9 Qzcee Qzd14 Qze3 Qz31e Qz477 Qz1 Qz4f Qzd64.
Import panProps.

Import Qz17e9 Qz23 Qz1659.
Import finite_map.
Import string.
Import mlstring.
Import Qz1e60 Qz2e0d Qz673 Qz1e5d Qz3b5 Qzddd.
Import panLang.
Import Qz616 Qz1d47 Qz60c Qz1d35 Qz1c6c Qz55 Qz184 Qz479.
Local Abbreviation getter:=(function_body guestFn_get_account).
Import Qz2e0e Qz1e61.
Local Abbreviation pre_getter:=(function_body guestFn_get_pre_state_account).
Import Qz60c Qz1c6c Qz1e61.
Local Example pre_getter_checked:invariant_check pure_statement(phrase_tree_check account_witness_site deployable_leaf 7)pre_getter=true.
Proof. vm_compute;reflexivity. Qed.
Theorem registered_account_read_updates body (reader:body=getter \/body=pre_getter) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word 64->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower body en msg packet ->reached Qz1e.entry_call start body en ->
evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
read_updates_at en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns watch body.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
split;[exact(creation_read_setters body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch
(or_intror reader) Me Sub Covered (ex_intro _ key(conj Addr Operand)))|].
intros sub x z v Kind At Ev Cut R.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet sub x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(path_code _ _ (proj1 M) _ _ To)as C.
split.
- exact(account_witness_mode false sub input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v owns
Kind ltac:(apply Sub;left;left;left;right;right;right;right;right;auto) D To Bound ltac:(lia) ltac:(lia) ltac:(lia) U P R Ev Cut).
- destruct(proj1 R)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros a W;destruct(Range a W);pose proof(Fits packet (w2n stop-w2n packet)(Sub _ _ (or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
+ apply(witness_word_kept x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
+ apply(witness_word_kept_sr x z a v C);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
Qed.

Theorem returning_registered_account_read body (reader:body=getter \/body=pre_getter) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word 64->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower body en msg packet ->reached Qz1e.entry_call start body en ->
evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->reg en ->
reg mid /\forall a,watch a ->memory mid a=memory en a.
Proof.
intros D start reg U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(proj2(read_observed en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns watch Room (Sub _ _ (or_intror(conj eq_refl eq_refl)))
(fun a W=>proj2(Range a W)) body ltac:(destruct reader as[->| ->];[exact nonce_getter_checked|exact pre_getter_checked]) (fun _=>True) mid val
ltac:(intros;exact I) ltac:(intros;exact I) ltac:(intros;exact I) Me Run Time _ Init I)).
exact(registered_account_read_updates body reader input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key D U P Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Addr Operand).
Qed.

Theorem returning_code_account_read input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word 64->Prop) en mid val key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached Qz1e.entry_call start getter en ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->reg en ->
reg mid /\forall a,watch a ->memory mid a=memory en a.
Proof. apply(returning_registered_account_read getter (or_introl eq_refl)). Qed.
End Qz2e0f.

Module Qz2e10.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e84 Qz15bf Qz15c3 Qzf0d Qz18 Qz1e Qz159 Qz81 Qz54 Qz1 Qzddd Qz473 Qz3 Qz5 Qz4f.
Open Scope N_scope.


Import Qz1864 Qz177f Qzd62 Qz107e.
Import alignment.
Theorem reserve_hashed_buffer {F}(s t:state 64 F)bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top lo:
let reg:=fun st extra=>registered_heap st bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes in
mapped s ->reg s owns ->owns(n2w 88)(w2n bs+80-88) ->heap_ptr_at s hp ->heap_ptr_at t top ->
aligned 3 top ->88<=w2n hp ->w2n hp+32<=w2n top<=w2n heap_limit ->
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
reg t (add_interval owns hp top).
Proof.
intros reg M Init Prefix H T Al Base Span L F0 Ix Names Dom Byte Mem.
pose proof(proj1 Init)as(mark & old & fresh & warm & Ptr & A & Max & _).
unfold heap_ptr_at in Ptr;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp))in H;rewrite H in Ptr;injection Ptr as <-.
(* The interval frame protects table reads above lo. Give the fresh-region
    frame an intermediate memory which already includes the scratch writes. *)
set(u:=set_memory(fun a=>if w2n a <? lo then memory t a else memory s a)s).
assert(Iu:reg u owns).
{ refine(registered_interval_by_mode false s u bs pl rows count bo arr tx log buf ws dir floor packet bytes msg fence first hp hp lo owns Prefix M Init H H A
(conj(N.le_refl _)Max) L F0 Ix (fun _ _=>eq_refl) eq_refl eq_refl _).
intros a Above End;change((if w2n a <? lo then memory t a else memory s a)=memory s a).
destruct(N.ltb_spec(w2n a)lo);[lia|reflexivity]. }
split.
- refine(reserved_tables_across_fresh_region u t bs tx msg fence first hp top owns _ _ (proj1 Iu) H T Al ltac:(lia)
(Names _ (or_introl eq_refl)) (Names _ (or_intror(or_introl eq_refl))) Dom Byte _).
+ intros b len [B|[-> ->]];[now left|right;lia].
+ intros a End;change(memory t a=(if w2n a <? lo then memory t a else memory s a)).
destruct(N.ltb_spec(w2n a)lo);[reflexivity|now apply Mem].
- exact(proj2(registered_interval_by_mode false s t bs pl rows count bo arr tx log buf ws dir floor packet bytes msg fence first hp top lo owns Prefix M Init H T Al
ltac:(lia) L F0 Ix Names Dom Byte Mem)).
Qed.
End Qz2e10.

Module Qz2e11.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz8b1 Qz477 Qz1e84 Qz201d Qz2024 Qz2025 Qz2e0b Qz2022 Qzd4 Qz1 Qz1e5d Qz2e08 Qz15bf Qz15c3 Qzf0d Qz3de Qz450 Qz5d5 Qz897 Qz18 Qz1e Qz3b5 Qz159 Qz81 Qz479 Qz55 Qz54 Qz2ac Qze3 Qz8b8 Qze1 Qz31e Qz150a Qz2e09 Qzddd Qz473 Qz3 Qz5 Qzde Qz4f.
Open Scope N_scope.

Import Qz19d2 Qz2e0c Qz2e10 Qz1e8d Qz1e85 Qz1e8e Qz44f Qz1659 Qzd62.
Import alignment.
Section Hash.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet:word 64)(bytes:N)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s extra:=(registered_heap s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition creation_hashed_sites:=creation_plain_sites entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch /\
forall call site fin hp ptr len value,
reached creation_body entry (function_body guestFn_set_code)call ->
creation_deposit_origin entry msg watch call ptr ->reached (function_body guestFn_set_code)call set_code_updates site ->
heap_ptr_at call hp ->has_word site(strlit "h")hp ->aligned 3 hp ->
has_word site(strlit "code")ptr ->has_word site(strlit "code_len")len ->
FLOOKUP(locals site)(strlit "addr")=FLOOKUP(locals call)(strlit "addr") ->
w2n len<=65536 ->w2n ptr+w2n len<=w2n heap_limit ->
let top:=heap_next hp(n2w 32)in
w2n hp+32<=w2n top ->heap_ptr_at site top ->
evaluate(set_code_updates,site)=(Some(panSem.Return value),fin) ->lower<=clock fin ->
reg site(add_interval owns hp top) ->reg fin(add_interval owns hp top) /\forall a,watch a ->memory fin a=memory site a.

Theorem registered_hash_publication start:mapped start ->base_addr start=n2w sourceBase ->
reached Qz1e.entry_call start creation_body entry ->owns(n2w 88)(w2n bs+80-88) ->owns packet bytes ->
w2n sponge_frontier<=w2n bs ->w2n sponge_frontier<=floor ->w2n sponge_frontier<=w2n arr+128 ->
(forall a,watch a ->w2n sponge_frontier<=w2n a /\w2n a+8<=w2n packet) ->
creation_hashed_sites ->creation_call_sites entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base Root Prefix Owned Bfloor Floor Ifloor Watches (Other & Updates);split;[exact Other|].
intros call fin ptr len value Path Origin Code Len Small Range Run Cut Init.
pose proof(reached_trans _ _ _ _ _ _ Root Path)as To.
pose proof(path_mapped _ _ _ _ M To)as Mc.
pose proof(proj1 Init)as(hp & os & fs & ws0 & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(Fits packet bytes Owned)as Fit.
destruct(placed_code_hash call fin hp len _ _ _ value Mc Ptr Max Len (reached_set_code_workspace start call M Base To)Run)
as(site & last & Visit & Hash & Size & Names & H & Room & Keys & Dom & Byte & Mem & Exec & Last).
set(top:=heap_next hp(n2w 32))in *.
assert(Group:reg site(add_interval owns hp top)).
{ refine(reserve_hashed_buffer call site bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns hp top
(w2n sponge_frontier) Mc Init Prefix Ptr H (aligned_heap_next _ _) ltac:(lia) Room Bfloor Floor Ifloor Keys Dom Byte Mem). }
assert(Cut':lower<=clock last)by(pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia).
destruct(Updates call site last hp ptr len value Path Origin Visit Ptr Hash Al
ltac:(unfold has_word;rewrite Names by discriminate;exact Code) Size (Names (strlit "addr") ltac:(discriminate) ltac:(discriminate))
Small Range (proj1 Room) H Exec Cut' Group)as((Gr & Cat) & Keep).
split.
- refine(registered_message_frame last fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Last (conj _ Cat)).
exact(runtime_table_restriction last bs tx msg fence first _ owns (fun b n R=>or_introl R) Gr).
- intros a W;rewrite(f_equal(fun x=>memory x a)Last:memory fin a=memory last a),(Keep a W);apply Mem;pose proof(Watches a W);lia.
Qed.
End Hash.
End Qz2e11.

Module Qz2e12.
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
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=
storage_before s tx fence /\exists hp,heap_ptr_at s hp /\creation_account_row s tx hp.

Import Qz1e72 Qz1e6f.
End Qz2e12.

Module Qz2e13.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz16e9 Qz64f Qz4f5 Qz55 Qz184 Qze3 Qz3 Qze1 Qz2ac Qz18 Qz5 Qz81 Qz54.
Local Abbreviation destroy := (function_body guestFn_destroy_storage).
Local Abbreviation mark := (function_body guestFn_htab_set).
Local Abbreviation make_key := (function_body guestFn_sk_make).
Local Abbreviation del := (function_body guestFn_jdel).

Local Opaque evaluate guest_table guestAst arithmetic_reader function_body.
Theorem observed_destroy_return {F}(en t:state 64 F)(P:state 64 F->Prop) ret:
mapped en ->evaluate(destroy,en)=(Some(panSem.Return ret),t) ->
(forall s z,state_frame z=state_frame s ->P s ->P z) ->
(forall s z,mapped s ->memory_globals z=memory_globals s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z) ->
(forall b u v value,(b=mark \/ b=make_key \/ b=del) ->reached destroy en b u ->
evaluate(b,u)=(Some(panSem.Return value),v) ->P u ->P v) ->
P en ->P t.
Proof.
intros M Run Lift Same Step Start.
destruct destroy_directory_checks as(Control & Mark & Make & Delete).
assert(Calls:returning_frame_calls destroy en P destroy_callee).
{ intros f vs body ls sh Allowed Lookup u v value Visit Eval Inv.
apply(Lift v (state_frame v)eq_refl).
pose proof(Lift (state_frame u)u eq_refl Inv)as Iu.
unfold destroy_callee in Allowed;repeat rewrite orb_true_iff in Allowed.
destruct Allowed as[[[Pure|W]|W]|W].
- destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _).
exact(Same u v (path_mapped _ _ _ _ M Visit)
(@arithmetic_reader_sound F 10 f Pure vs body ls sh Lookup u v _ (path_code _ _ (proj1 M)_ _ Visit) Eval) D B Iu).
- apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup;rewrite Mark in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Step mark u v value (or_introl eq_refl) Visit Eval Iu).
- apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup;rewrite Make in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Step make_key u v value (or_intror(or_introl eq_refl)) Visit Eval Iu).
- apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup;rewrite Delete in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
exact(Step del u v value (or_intror(or_intror eq_refl)) Visit Eval Iu). }
apply(Lift (state_frame t)t eq_refl).
exact(checked_normal_frame_control destroy en P (proj1 M)(fun _=>false)destroy_callee Calls
ltac:(intros p No;discriminate No) destroy Control en t _ (reached_root _ _)Run Logic.I (Lift en (state_frame en)eq_refl Start)).
Qed.
End Qz2e13.

Module Qz2e14.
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
Import Qz14b Qze98 Qze97 Qze99 Qze96 Qz2c8 Qzdf2 Qz5bc ProtectedGlobal Qz17c.
Import Qz8b7 Qz1432 Qz1394 Qzf0d Qz1834 Qz1835 Qz1836 Qze9b Qze9a Qze9f Qzeb3 Qz114d Qz118b Qz118e Qz10e1 Qz107e.
Local Opaque guest_table evaluate.
Import Qz15bc Qz118d.
Theorem registered_mutable_delete {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns spec tab ret:
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
runtime_tables_owning s bs tx msg fence first owns ->runtime_registered_packet s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->gas_cell s tx(record_offset spec)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->evaluate(function_body guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->
(ret=ValWord(n2w 1) ->forall hp r,heap_ptr_at s hp ->represents_block_row s tx spec r ->reusable_instance_ready s hp r ->linked_or_empty s r) ->
runtime_tables_owning t bs tx msg fence first owns /\runtime_registered_packet t bs pl rows n bo arr tx log buf cell dir floor packet bytes /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros reg Cover Tables Cat Spec Mut Slot M Arg Run Links.
destruct(reserved_linked_delete s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields spec tab ret owns Cover Tables Spec Slot M Arg Run Links)as(After & Words & _).
split;[exact After|split;[|exact Words]].
destruct Tables as(hp & os & fs & ws & Hp & Align & Lim & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & Warm & Gr & Unique & Bounds).
destruct Cat as(h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Packet & Gap).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
assert(OS:os=old).
{ apply(bound_reusable_rows_unique s hp hp bs _ os old Bl B);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl I)))). }
assert(FS:fs=fresh).
{ apply(bound_reusable_rows_unique s hp hp tx _ fs fresh Tr T);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))). }
subst os fs;rewrite map_app in Unique;apply NoDup_app_remove_r in Unique.
destruct(row_binding_member s tx _ _ spec T Spec)as(pre & r & post & Eq & Bind).
assert(R:List.In r fresh)by(rewrite Eq;apply in_or_app;right;now left).
pose proof(in_or_app old fresh r(or_intror R))as I.
pose proof(proj1(proj1 Group r I))as Live.
pose proof Bind as((_ & At) & _);rewrite Slot in At;injection At as Addr.
assert(ArgR:has_word s(strlit "t")(table_address r))by(congruence).
destruct(deleted_member_keeps_directory s t hp dir parts records zones r index bs tx(old++fresh)(w2n hp) ret M Dir (catalog_reads_before_frontier _ _ _ _ _ _ _ Dir (N.le_refl _)) (Sep r I) I Name Ready Apart Live ArgR Run)
as(DirT & IxT & NameT & ReadsT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Fit:w2n tx+72<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(New:reusable_table_contents t hp(table_address r)(table_bytes r)(table_stride r)(table_arrays_at r)).
{ destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss].
- exact(proj1(linked_member_delete s t hp r ret Live(Links Ok hp r Hp Bind Live)(proj1 M)ArgR Run)).
- pose proof(unsuccessful_deletion_preserves_frame s t ret (proj1 M)Run Miss)as E.
destruct Live as(L & W & Wide & Content);apply(reusable_contents_frame s t hp hp _ _ _ (table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros;now rewrite(f_equal (@memory 64 F)E:memory t=memory s). }
assert(GroupT:reusable_instance_group t hp reg(old++fresh)).
{ assert(E:old++fresh=(old++pre)++r::post)by(rewrite Eq,<-app_assoc;reflexivity).
rewrite E in Unique,Group|-*.
exact(proj1(runtime_mutated_member s t hp reg (old++pre) r post Group Unique Dom Byte (runtime_delete_writes s t r hp ret Live(proj1 M)ArgR Run)New)). }
exists hp,parts,records,zones,old,fresh,index.
split;[exact(proj1 DirT)|split;[exact DirT|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply(Words bs 80 a);[apply Cover;left;left;left;auto|exact C]]|exact B].
intros row Irow;apply in_app_or in Irow as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 Fit);[|split;[exact Dom|intros a C;apply(Words tx 72 a);[apply Cover;left;right;auto|exact C]]|exact T].
intros row Irow;unfold tx_rows in Irow;cbn[List.In]in Irow;repeat destruct Irow as[<-|Irow];try contradiction;reflexivity || (vm_compute;discriminate).
+ split;[exact GroupT|split].
* exact(mutable_delete_keeps_fresh s t hp tx old fresh reg r spec ret Group Unique T R Spec Bind Mut Strong (or_intror(conj eq_refl eq_refl)) Fit (proj1 M)ArgR Run).
* exact(conj Sep(conj NameT(conj Width(conj Start(conj IxT(conj Apart(conj Scratch(conj Safe(conj Floor(conj Bound(conj Regions(conj Packet Gap)))))))))))).
Qed.
End Qz2e14.

Module Qz2e15.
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
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.

Import Qz1e72 Qz1e6f.
Import Qz1e73 Qz1843 Qz1845.
Import Qz2e14 Qzeb3 Qz16de Qz1395 Qze99 Qz15bf Qzddd Qz1659.
Local Abbreviation del:=(function_body guestFn_jdel).
Theorem registered_mutable_jdel {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key rv:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped s ->(forall b len,base b len ->owns b len) ->creation_journal_names s log ->creation_journal_bounds bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->
gas_cell s tx(record_offset spec)=Word dst ->linked_transaction_target s dst ->
has_word s(strlit "t")dst ->has_word s(strlit "key")key ->reg s ->
evaluate(del,s)=(Some(panSem.Return rv),t) ->
reg t /\forall b len a,owns b len ->contained_word b len a ->
~(w2n log<=w2n a<w2n log+journal_bytes) ->memory t a=memory s a.
Proof.
intros base reg M Base (J & Cap) (Before & Bo & Arr & Tx & Floor) Room Spec Mut Slot Linked Tab Key R Run.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Ali & Max & BL & TL & MF & Ff & Fh & _ & Ts & _ & _ & _ & _ & _ & Bounds).
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len B;apply Base;now left).
assert(Tables:runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)
by(exact(runtime_table_restriction s bs tx msg fence first owns _ Cover (proj1 R))).
destruct(runtime_jdel_prepares_table_delete_frame_named del s s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first dst key rv M Tables Before ltac:(lia) J Cap Tab Key(reached_root _ _)Run)
as[Early|(en & last & v & At & Del & Frame & _ & Arg & _ & Fields & _ & hp & top & H & Next & Al & Span & Bs & Txs & Acc & Ix & Dom & Byte & Journal)].
- pose proof(f_equal fst Early:memory t=memory s)as Mem;pose proof(f_equal snd Early:globals t=globals s)as Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
assert(Fr:table_heap_frame s t h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Ali|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros;now rewrite Mem]. }
split;[refine(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M R (Base _ _ (or_intror(conj eq_refl eq_refl))) Room Fr _ _);now rewrite Gl|intros;now rewrite Mem].
- pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as <-.
assert(Older:journal_older_frame s en h log)by(intros a Fit Out;exact(Journal a(or_introl Fit)Out)).
assert(Own:owns log journal_bytes)by(apply Cover;left;left;unfold withdrawal_block_regions;right;right;right;left;right;auto).
assert(Names:forall nm,List.In nm [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm)by(intros nm [<-|[<-|[<-|[<-|[]]]]];assumption).
pose proof(journal_keeps_registered_heap s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top M R H Next Al Span Before ltac:(lia) ltac:(lia) ltac:(lia) Own Names Dom Byte Older)as Ren.
assert(Fit:record_offset spec+8<=72)by(unfold tx_rows in Spec;cbn[List.In]in Spec;repeat destruct Spec as[<-|Spec];try contradiction;vm_compute;discriminate).
pose proof(eq_trans(Fields _ Fit)Slot)as Field.
pose proof(linked_journal_target s en bs tx msg fence first owns h top spec dst log (proj1 R) H Next (proj1 Span) Own Spec Slot Linked Dom Byte Older)as Link.
destruct(registered_mutable_delete en last bs pl rows n bo arr tx log buf ws dir floor packet (w2n stop-w2n packet) msg fence first owns spec dst v Cover (proj1 Ren)(proj2 Ren)
Spec Mut Field (path_mapped _ _ _ _ M At) Arg Del)as(G & C & Words).
+ intros _ h0 row H0 ((_ & Sel) & _) Ready;exact(Link _ row H0 ltac:(congruence) Ready).
+ split;[exact(registered_message_frame last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(conj G C))|].
intros b len a O Cell Away;rewrite(f_equal(fun z=>memory z a)Frame:memory t a=memory last a),(Words b len a O Cell).
apply Older;[destruct(Bounds b len O)as(_ & _ & Hi);destruct Cell;lia|exact Away].
Qed.
End Qz2e15.

Module Qz2e16.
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
Open Scope N_scope.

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
Import Qzd65 Qzd4 Qz3 Qz1 Qzd57 Qz4a Qzd52 Qzdcd Qz1321 Qz18 Qz2ac Qzd5d Qzf19 Qz54 Qz81 Qzdd3 Qze97 Qz5 Qz670 Qz159 Qz4f.

Open Scope N_scope.

Import Qze99 Qzc0c Qz6aa Qzd60 Qz6a8 Qzd5b Qz8c5 Qzc06 Qzf0d.
Import Qz1395 Qz114d Qz118c.
Import Qz1396 Qz15bb Qz1136 Qz1105.
Import Qz16af Qz16ac Qz15c5 Qz1321 Qze98.
Import Qz15bf.
Theorem registered_key_scratch_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns p len:
mapped s ->registered_heap s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->
(p=buf /\len=64 \/p=block_key_address bs /\len=52 /\w2n p+52<=w2n arr+128) ->
w2n bs+80<=w2n p ->w2n p+len<=w2n tx ->owns p 64 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n p \/w2n p+len<=w2n a ->memory t a=memory s a) ->
registered_heap t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros M (Tables & hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Packet & IX) Choice Before After Own G Dom Byte Write.
pose proof Tables as(h & os & fs & ws & Ptr & Al & Max & Bl & Tr & Fence & Msg & Top & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
assert(Stop:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite G;exact H).
assert(Size:len<=64)by(destruct Choice as[[_ ->]|[_ [-> _]]];lia).
assert(WordFrame:forall b n a,segment_apart b n p len ->contained_word b n a ->memory t a=memory s a).
{ intros b k a Far [L U];apply Write;destruct Far;[left|right];lia. }
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Tables H)as(os0 & fs0 & ws0 & Block & Tx & Warm & Gr & Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;apply(WordFrame b k a);[|exact C].
destruct(proj2(proj1 Gr r I)p 64 b k Own Seg);unfold segment_apart;[right|left];lia. }
assert(BoEq:old=os0).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs /\n=80 \/ b=tx /\n=72 \/ b=msg /\ n=176) ->contained_word b n a ->memory t a=memory s a).
{ intros b k a [[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Write;[left|right|right];lia. }
assert(Full:runtime_tables_owning t bs tx msg fence first owns).
{ apply(Recover t hp Stop Al (conj(N.le_refl _)Max) ltac:(now rewrite G) ltac:(now rewrite G) Dom Byte).
intros a [C|[C|[C|(r & base & k & I & S & C)]]];[apply(FKeep _ _ _ (or_introl(conj eq_refl eq_refl)) C)|apply(FKeep _ _ _ (or_intror(or_introl(conj eq_refl eq_refl))) C)|apply(FKeep _ _ _ (or_intror(or_intror(conj eq_refl eq_refl))) C)|exact(RowWords r I base k a S C)]. }
pose proof Regions as(Bs & TxR & Pivot & Buf & Key).
assert(Protected:catalog_protected_region parts records zones p len)by(destruct Choice as[(-> & ->)|(-> & -> & _)];assumption).
assert(Dt:catalog_directory t hp dir parts records zones).
{ destruct Protected as(Cover & Rows & Zones);pose proof Dir as(_ & _ & _ & _ & _ & C).
eapply(catalog_directory_piece_frame s t hp hp dir parts parts records zones Dir M Dom Byte Stop (N.le_refl _) (or_introl eq_refl) ltac:(now rewrite G)).
intros b k Piece a W;exact(WordFrame b k a(catalog_pieces_apart s hp dir parts records zones p len C Cover Rows Zones b k Piece) W). }
assert(Move:forall r,instance_ready s hp r ->(forall b k a,instance_segments r b k ->contained_word b k a ->memory t a=memory s a) ->instance_ready t hp r).
{ intros r (Base & W & Wide & Live) Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp hp _ _ _ (table_lanes r)_ Live(N.le_refl _) W eq_refl Dom Byte Kept). }
assert(Ix:instance_ready t hp index).
{ apply(Move index Ready);intros b k a S W;apply(WordFrame b k a);[|exact W].
destruct Choice as[(-> & ->)|(-> & -> & E)].
- destruct(Scratch buf 64 b k (conj eq_refl eq_refl) S);[right|left];lia.
- right;pose proof(instance_span s hp index b k Ready S);lia. }
split;[exact Full|exists hp,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
- eapply runtime_group_data_frame;[exact Group|reflexivity|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _ (or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _ (or_introl I)))].
destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply(FKeep tx 72 _ (or_intror(or_introl(conj eq_refl eq_refl)))).
unfold contained_word;assert(i+8<=72)by(cbn in Off;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- now rewrite G.
Qed.
End Qz2e16.

Module Qz2e17.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz16e8 Qz1eab Qz31f Qz3 Qz1 Qz18 Qz5 Qz81 Qze3 Qze1 Qzd62 Qz670 Qz2ac Qz17ca Qzdef Qz8f2 Qzd65 Qzf0d Qz15bf Qz15bc Qz8b7 Qz6a5 Qz8c5 Qzd4 Qz184 Qz4a Qz662 Qzc06 Qz378 Qz10d5 Qz4f.
Open Scope N_scope.
Local Abbreviation destroy := (function_body guestFn_destroy_storage).
Local Abbreviation mark := (function_body guestFn_htab_set).

Lemma reached_mark_key {F}(en s:state 64 F) key:
code en=guest_table ->FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->
w2n key+52<=dimword 64 ->reached destroy en mark s ->has_word s(strlit "key")key.
Proof.
intros M Buf Fit At.
destruct ProofBatch0072.Qz16e8.storage_clear_set_checked as(Decl & Parents & Root & Off & Mark & _).
destruct(reached_incoming ProofBatch0072.Qz16e8.set_entry (fun _=>false) ProofBatch0072.Qz16e8.is_set
Decl Parents destroy en s mark M Root Off At Mark)
as(p & u & Path & _ & [No|(f & args & ls & rt & Tag & Called & Entry & ->)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
exact(clear_storage_mark_entry_key en u p args key ls rt M Buf Fit Path Called Entry).
Qed.

Theorem registered_storage_mark {F}(en s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns ret:
let key:=block_key_address bs in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
mapped en ->(forall b len,base b len ->owns b len) ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->
reached destroy en mark s ->reg s ->evaluate(mark,s)=(Some(panSem.Return ret),t) ->
reg t /\forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros key base reg M Cover Name At Init Run.
assert(Own:owns key 64)by(apply Cover;left;left;apply Qzdef.active_key_region).
pose proof(proj1 Init)as(h & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & _ & _ & _ & _ & Bounds).
destruct(Bounds key 64 Own)as(_ & _ & Hi).
assert(Fit:w2n key+52<=dimword 64)by(pose proof(w2n_lt h);lia).
destruct(clear_storage_set_operands en s tx (proj1 M) At Ts)as(dst & k & _ & Cell & T & K & V).
pose proof(reached_mark_key en s key (proj1 M) Name Fit At)as Key.
set(spec:=Build_record_table 24 52 56 32).
apply(registered_transaction_owned_set_mode false s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec dst key (n2w 1) ret owns Cover (path_mapped _ _ _ _ M At) Init).
- unfold tx_rows;cbn[List.In];tauto.
- change(List.In 24 [8;24;40;56]);cbn;auto.
- exact Cell.
- exact Fit.
- assert(Al:aligned 3 key)by(apply aligned_align).
apply aligned_iff in Al;change(w2n key mod 8=0)in Al.
intros a(j & J & ->);change(j<52)in J;exists key,64;split;[exact Own|].
unfold contained_word;rewrite(query_cell_address key 52 j Fit J).
pose proof(N.div_mod (w2n key)8 ltac:(discriminate)).
pose proof(N.div_mod (w2n key+j)8 ltac:(discriminate)).
pose proof(N.mod_lt (w2n key+j)8 ltac:(discriminate));lia.
- exact T.
- exact Key.
- exact V.
- exact Run.
Qed.
End Qz2e17.

Module Qz2e18.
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
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Import Qz1e74 Qz1843 Qz1e6b Qz1e6f Qz8b8.
Open Scope N_scope.

Import Qz2e13 Qz2e15 Qz2e16 Qz2e17 Qzdef Qz10d5 Qz16e2 Qz16a Qz9d.
Local Abbreviation mark:=(function_body guestFn_htab_set).
Local Abbreviation make_key:=(function_body guestFn_sk_make).
Local Abbreviation del:=(function_body guestFn_jdel).
Theorem registered_destroy_storage {F}(en t:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word64->Prop) ret:
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
let key:=block_key_address bs in
mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
(forall a,watch a ->w2n a+8<=w2n key \/w2n key+52<=w2n a) ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord key) ->w2n key+52<=w2n arr+128 ->
(forall u v value tab,reached clear_storage en del u ->gas_cell u tx 32=Word tab ->
reg u ->evaluate(del,u)=(Some(panSem.Return value),v) ->lower<=clock v ->linked_transaction_target u tab) ->
reg en ->evaluate(clear_storage,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
reg t /\forall a,watch a ->memory t a=memory en a.
Proof.
intros base reg key Map Base Room Cover Away Scratch (J & Cap) Geo Buf End Links Init Run Cut.
pose proof(proj1 Map)as Code.
assert(Owned:owns packet(w2n stop-w2n packet))by(apply Base;right;auto).
assert(OwnTx:owns tx 72)by(apply Base;left;left;right;auto).
assert(OwnKey:owns key 64)by(apply Base;left;left;apply Qzdef.active_key_region).
pose proof Geo as(Lo & Hi & Arr & Tx & Floor).
pose proof(proj1 Init)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _).
assert(Fit:w2n(tx+n2w 32)%w=w2n tx+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt h);lia);reflexivity).
assert(Low:w2n bs+80<=w2n key)by(apply block_key_above_record;lia).
set(seen:=fun a=>watch a \/a=(tx+n2w 32)%w).
assert(Saved:forall a,seen a ->exists b len,owns b len /\contained_word b len a).
{ intros a [W| ->];[exact(Cover a W)|exists tx,72;split;[exact OwnTx|unfold contained_word;lia]]. }
assert(Outside:forall a,seen a ->~(w2n log<=w2n a<w2n log+journal_bytes))by(intros a [W| ->];[exact(Away a W)|lia]).
set(P:=fun s:state 64 F=>reg s /\forall a,seen a ->memory s a=memory en a).
enough(Result:P t)by(exact(conj(proj1 Result)(fun a W=>proj2 Result a(or_introl W)))).
refine(observed_destroy_return en t P ret Map Run _ _ _ (conj Init(fun _ _=>eq_refl))).
- intros s z E (R & W);split;[exact(registered_message_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun st=>memory st a)E)(W a A)).
- intros s z Ms Data Dom Byte (R & W).
clear h os fs ws0 Ptr Max BL TL MF Ff Fh.
pose proof(f_equal fst Data:memory z=memory s)as Mem;pose proof(f_equal snd Data:globals z=globals s)as Gl.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros;now rewrite Mem]. }
split;[refine(registered_table_heap_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr _ _);now rewrite Gl|].
intros a Wa;rewrite Mem;exact(W a Wa).
- intros b u v value Kind At Eval (R & W).
pose proof(path_mapped _ _ _ _ Map At)as Mu.
pose proof(transfer_table_bindings_at_reached en u clear_storage b (or_intror(or_introl eq_refl)) Code At)as Bind.
destruct Kind as[->|[->| ->]].
+ destruct(registered_storage_mark en u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns value Map Base Buf At R Eval)as(Rt & Cells).
split;[exact Rt|intros a Wa;destruct(Saved a Wa)as(bb & len & O & C);exact(eq_trans(Cells bb len a O C)(W a Wa))].
+ assert(KeyName:FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord key))by(rewrite Bind;[exact Buf|cbn[transfer_table_bindings List.map List.In];tauto]).
destruct(storage_key_range u v key value (proj1 Mu) KeyName ltac:(pose proof(w2n_lt tx);lia) Eval)as(G & Cells).
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);split.
* exact(registered_key_scratch_frame u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns key 52 Mu R
(or_intror(conj eq_refl(conj eq_refl End))) Low ltac:(lia) OwnKey G D B Cells).
* intros a Wa;rewrite(Cells a);[exact(W a Wa)|destruct Wa as[Wa| ->];[exact(Scratch a Wa)|right;lia]].
+ destruct(clear_storage_delete_operands en u tx Code At Ts)as(tab & arg & _ & Slot & Tab & Arg).
assert(Field:gas_cell u tx 32=Word tab)by(unfold gas_cell;rewrite(W _ (or_intror eq_refl));exact Slot).
assert(Names:creation_journal_names u log)by(split;rewrite Bind;first [exact J|exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
pose proof(reached_return_time _ _ _ _ At)as Time;rewrite Run,Eval in Time;cbn[snd]in Time.
set(spec:=Build_record_table 32 20 24 8).
destruct(registered_mutable_jdel u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec tab arg value Mu Base Names Geo Room
ltac:(unfold tx_rows,spec;cbn[List.In];tauto) ltac:(vm_compute;intuition discriminate) Field
(Links u v value tab At Field R Eval ltac:(lia)) Tab Arg R Eval)as(Rt & Cells).
split;[exact Rt|intros a Wa;destruct(Saved a Wa)as(bb & len & O & C);exact(eq_trans(Cells bb len a O C (Outside a Wa))(W a Wa))].
Qed.
End Qz2e18.

Module Qz2e19.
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
Open Scope N_scope.

Import alignment.
Import Qz118b Qzd64 Qz8b7 Qz114e Qz1157 Qz10e4 Qzed2 Qzc08 Qzc09 Qzc0c Qz1390 Qz10e3 Qzd5d Qz8c5 Qz116d Qz1144 Qzd5a Qzd5e Qz10e0 Qz10e1 Qz670 Qzcb7 Qz159.
Import Qze97 Qz1394 Qzd65.
Import Qz6a5 Qze9a Qze9b Qze9f Qz10c2 Qzc06 Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81 Qz184 Qzd4 Qz378 Qz6a4.
Import Qz107e Qz114b Qz114a Qze99 Qzf0d Qzd52 Qzdcd Qz111f Qz6aa Qzd60 Qz6a8 Qzd5b Qz118d Qz1180.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz2ac Qz54 Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qzdd3 Qz1e5d Qz673 Qzd62 Qz4a Qz4f.
Import panLang.
Import Qz1e68 Qz4f5 Qz64f Qz1e69 Qzd6a Qz55 Qzddd Qz4a.
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation jset:=(function_body guestFn_jset).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Import Qz1e74 Qz1843 Qz1e6b Qz1e6f Qz8b8.
Open Scope N_scope.

Import Qz2e14 Qz1845 Qz1659 Qz1e7a Qzea1 Qz629 Qz64e Qz19d2.
Local Abbreviation undo:=(function_body guestFn_state_restore).
Local Abbreviation insert:=(function_body guestFn_htab_set).
Local Abbreviation del:=(function_body guestFn_htab_del).
Local Example undo_control:checked_frame_control journal_leaf restore_table_writer undo=true.
Proof. reflexivity. Qed.
Local Opaque evaluate guest_table guestAst function_body.
Section Replay.
Context {F:Type}(en:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word64)(floor:N)(msg fence first packet stop:word64)
(owns:word64->N->Prop)(watch:word64->Prop).
Let bytes:=w2n stop-w2n packet.
Let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop.
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition restore_transaction_operand (body:prog 64)(u:state 64 F):=
exists spec tab,List.In spec tx_rows /\~List.In(record_offset spec)[8;24;40;56] /\
gas_cell u tx(record_offset spec)=Word tab /\has_word u(strlit "t")tab /\linked_transaction_target u tab /\
(body=insert ->exists key value (wide:word64->N->Prop),has_word u(strlit "key")key /\has_word u(strlit "value")value /\
(forall b len,owns b len ->wide b len) /\runtime_tables_owning u bs tx msg fence first wide /\owned_query(record_key_size spec)wide key).
Definition restore_writer_sites:=forall body u v val,(body=insert \/body=del) ->reached undo en body u ->
reg u ->evaluate(body,u)=(Some(panSem.Return val),v) ->lower<=clock v ->
restore_transaction_operand body u \/ (reg v /\forall a,watch a ->memory v a=memory u a).
Theorem registered_state_restore t ret:
mapped en ->(forall b len,base b len ->owns b len) ->w2n msg+176<=w2n packet ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
restore_writer_sites ->reg en ->evaluate(undo,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
reg t /\forall a,watch a ->memory t a=memory en a.
Proof.
intros M Base Room Cover Sites Init Run Cut.
set(P:=fun u:state 64 F=>reg u /\forall a,watch a ->memory u a=memory en a).
assert(Lift:forall s z,state_frame z=state_frame s ->P s ->P z).
{ intros s z E (R & W);split;[exact(registered_message_frame s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun st=>memory st a)E)(W a A)). }
assert(Calls:returning_frame_calls undo en P restore_table_writer).
{ intros f vs body ls rt Name L u v val At Ev Iu.
assert(Which:body=insert \/body=del).
{ unfold restore_table_writer in Name;apply Bool.orb_true_iff in Name as[N|N];apply bool_decide_spec in N;subst f.
- lookup_merge_table_body L (function_body guestFn_htab_set);auto.
- lookup_merge_table_body L (function_body guestFn_htab_del);auto. }
destruct(Lift (state_frame u)u eq_refl Iu)as(R & W).
apply(Lift v (state_frame v)eq_refl).
pose proof(reached_return_time _ _ _ _ At)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(Sites body u v val Which At R Ev ltac:(lia))as[Operand|(Rv & Cells)].
2:{ exact(conj Rv(fun a A=>eq_trans(Cells a A)(W a A))). }
destruct Operand as(spec & tab & S & Mut & Slot & Tab & Links & Values).
pose proof(path_mapped _ _ _ _ M At)as Mu.
destruct Which as[->| ->].
- destruct(Values eq_refl)as(key & value & wide & K & V & Inc & Group & Fit & Words).
destruct(registered_transaction_linked_set false u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec tab key value val wide
(fun b len B=>Inc _ _ (Base _ _ B)) Mu (conj Group(proj2 R)) S Mut Links Slot Fit Words Tab K V Ev)
as(_ & (Gw & C) & Cells).
split;[exact(conj(runtime_table_restriction v bs tx msg fence first wide owns Inc Gw)C)|].
intros a A;destruct(Cover a A)as(b & len & O & FitW);exact(eq_trans(Cells b len a(Inc _ _ O)FitW)(W a A)).
- destruct(registered_mutable_delete u v bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns spec tab val
(fun b len B=>Base _ _ (or_introl B)) (proj1 R)(proj2 R) S Mut Slot Mu Tab Ev)as(G & C & Cells).
+ intros _ h row H ((_ & Field) & _) Ready;exact(Links _ row H ltac:(congruence) Ready).
+ split;[exact(conj G C)|]. intros a A;destruct(Cover a A)as(b & len & O & FitW);exact(eq_trans(Cells b len a O FitW)(W a A)). }
assert(Assign:forall p,journal_leaf p=true ->normal_frame undo en P p).
{ intros p Is;destruct p;try discriminate Is;destruct v;try discriminate Is;apply bool_decide_spec in Is;subst.
intros u v r At Ev Good Iu;destruct(Lift (state_frame u)u eq_refl Iu)as(R & W).
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & Al & Max & _).
rewrite evaluate_eqn in Ev;cbn[evaluate_body]in Ev.
destruct(eval u e);try destruct(is_valid_value _ _ _ _);injection Ev as <- <-;try exact Iu.
apply(Lift _ (state_frame _)eq_refl);split;[|exact W].
eapply registered_table_heap_frame with(hp:=h)(top:=h);[exact Mu|exact R|apply Base;right;auto|exact Room| | |].
- constructor;try reflexivity;[exact Ptr|exact Ptr|exact Al|exact(conj(N.le_refl _)Max)].
- reflexivity.
- reflexivity. }
apply(Lift (state_frame t)t eq_refl).
exact(checked_normal_frame_control undo en P (proj1 M)journal_leaf restore_table_writer Calls Assign undo undo_control en t _ (reached_root _ _)Run Logic.I (Lift en (state_frame en)eq_refl(conj Init(fun _ _=>eq_refl)))).
Qed.
End Replay.
End Qz2e19.

Module Qz2e1a.
Import Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz8b1 Qz477 Qz1e84 Qz201d Qz2024 Qz2025 Qz2e0b Qz2022 Qzd4 Qz1 Qz1e5d Qz2e08 Qz15bf Qz15c3 Qzf0d Qz3de Qz450 Qz5d5 Qz897 Qz18 Qz1e Qz3b5 Qz159 Qz81 Qz479 Qz55 Qz54 Qz2ac Qze3 Qz8b8 Qze1 Qz31e Qz150a Qz2e09 Qzddd Qz473 Qz3 Qz5 Qzde Qz4f.
Open Scope N_scope.

Import Qz19d2 Qz2e0c Qz2e10 Qz1e8d Qz1e85 Qz1e8e Qz44f Qz1659 Qzd62.
Import alignment.
Import Qz2d29 Qz6a5 Qz2e11 Qz2e12 Qz1e8b Qz8c5 Qz1843 Qz1e74 Qz17ca Qz8b7 Qz1e6f Qzd52 Qz673 Qz662 Qzd65 Qz670 Qz2ac.
Import Qz2e18 Qz8f2 Qzcca Qz2e19 Qzf41 Qz123e Qz16f5 Qz173.
Section Writers.
Context {F:Type}(entry:state 64 F)(lower:N)
(bs pl rows count bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s extra:=(registered_heap s bs pl rows count bo arr tx log buf ws dir floor msg fence first extra packet bytes).
Definition code_row_spec:=Build_record_table 48 32 32 8.
Local Abbreviation undo:=(function_body guestFn_state_restore).
Definition creation_replay_sites:=forall q args s ls rt rv z,
reached creation_body entry q s ->calls_here q(strlit "state_restore")args ->
Qz81.entry_call s(strlit "state_restore")args undo ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(undo,call)=(Some(panSem.Return rv),z) ->lower<=clock z ->
reg call owns ->FLOOKUP(locals call)(strlit "snap")<>FLOOKUP(globals call)(strlit "journal_n") ->
restore_writer_sites call lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch.
Theorem creation_restore_step:mapped entry ->
(forall b n,add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->
w2n msg+176<=w2n packet ->(forall a,watch a ->exists b n,owns b n /\contained_word b n a) ->
creation_replay_sites ->
forall q args s body ls rt r z,reached creation_body entry q s ->calls_here q(strlit "state_restore")args ->
Qz81.entry_call s(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->
reg call owns ->reg z owns /\forall a,watch a ->memory z a=memory call a.
Proof.
intros M Base Room Covered Replay.
intros q args s body ls rt r z At Here Enter call Ev Flow Time R.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Fn:FLOOKUP guest_table(strlit "state_restore")=Some([(strlit "snap",One)],(undo,One)))by(vm_compute;reflexivity).
destruct(quiet_call_finishes_as_return s z _ _ _ _ _ _ (proj1 Ms) restore_quiet Enter Ev Flow)as(rv & ->).
pose proof Enter as(vs & Args & Lookup & Tick).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Lookup)as ->.
destruct(classical_dec(FLOOKUP(locals call)(strlit "snap")=FLOOKUP(globals call)(strlit "journal_n")))as[Eq|Ne].
- pose proof(unchanged_restore call z rv Eq Ev)as ->.
exact(conj(registered_message_frame call (empty_locals call) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)(fun _ _=>eq_refl)).
- exact(registered_state_restore call lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop owns watch z rv
Ms Base Room Covered (Replay q args s ls rt rv z At Here Enter Ev Time R Ne) R Ev Time).
Qed.

Definition creation_publication_with (process:Prop):=
(process /\creation_replay_sites) /\
forall call site hash ptr len,
reached creation_body entry (function_body guestFn_set_code)call ->
creation_deposit_origin entry msg watch call ptr ->reached (function_body guestFn_set_code)call set_code_updates site ->
heap_ptr_at call hash ->has_word site(strlit "h")hash ->aligned 3 hash ->
has_word site(strlit "code")ptr ->has_word site(strlit "code_len")len ->
FLOOKUP(locals site)(strlit "addr")=FLOOKUP(locals call)(strlit "addr") ->
w2n len<=65536 ->w2n ptr+w2n len<=w2n heap_limit ->
let top:=heap_next hash(n2w 32)in let wide:=add_interval owns hash top in
w2n hash+32<=w2n top ->heap_ptr_at site top ->
(forall x fin v tab desc,reached set_code_updates site(function_body guestFn_jset)x ->
has_word x(strlit "t")tab ->has_word x(strlit "key")hash ->has_word x(strlit "value")desc ->
gas_cell x tx 48=Word tab ->reg x wide ->evaluate(function_body guestFn_jset,x)=(Some(panSem.Return v),fin) ->
lower<=clock fin ->linked_transaction_target x tab) /\
(forall x fin v key,reached set_code_updates site(function_body guestFn_modify_state_commit)x ->
has_word x(strlit "addr")key ->owned_query 20 wide key ->
reg x wide ->evaluate(function_body guestFn_modify_state_commit,x)=(Some(panSem.Return v),fin) ->lower<=clock fin ->
(forall u z value tab,reached(function_body guestFn_modify_state_commit)x(function_body guestFn_jset)u ->
gas_cell u tx 16=Word tab ->reg u wide ->evaluate(function_body guestFn_jset,u)=(Some(panSem.Return value),z) ->
lower<=clock z ->linked_transaction_target u tab) /\
(forall u z value,reached(function_body guestFn_modify_state_commit)x(function_body guestFn_destroy_storage)u ->
reg u wide ->evaluate(function_body guestFn_destroy_storage,u)=(Some(panSem.Return value),z) ->
lower<=clock z ->
forall d last rv tab,reached(function_body guestFn_destroy_storage)u(function_body guestFn_jdel)d ->
gas_cell d tx 32=Word tab ->reg d wide ->evaluate(function_body guestFn_jdel,d)=(Some(panSem.Return rv),last) ->
lower<=clock last ->linked_transaction_target d tab)).

Definition creation_publication_sites:=creation_publication_with
(creation_process_site entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).

Theorem registered_code_writers:mapped entry ->
(forall b n,add_interval(message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b n ->owns b n) ->
creation_journal_names entry log ->creation_journal_bounds bs tx log bo arr floor ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall a,watch a ->exists b n,owns b n /\contained_word b n a) ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
(forall (extra:word 64->N->Prop) x fin key v,(forall b n,owns b n ->extra b n) ->
reached creation_body entry(function_body guestFn_get_account)x ->has_word x(strlit "addr")key ->
owned_query 20 extra key ->reg x extra ->evaluate(function_body guestFn_get_account,x)=(Some(panSem.Return v),fin) ->
lower<=clock fin ->reg fin extra /\forall a,watch a ->memory fin a=memory x a) ->
(forall u,reached creation_body entry(function_body guestFn_destroy_storage)u ->installed_key_address u) ->
w2n(block_key_address bs)+52<=w2n arr+128 ->
(forall a,watch a ->w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->
watch(msg+n2w 32)%w ->(exists key,gas_cell entry msg 32=Word key /\owned_query 20 owns key) ->
creation_publication_sites ->creation_hashed_sites entry lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros M Base J Geo Room Before Covered Away Getter KeyAt KeyEnd Scratch WatchMsg (key & AtEntry & OwnedKey) ((Process & Replay) & Writers);split.
{ split;[exact Process|].
exact(creation_restore_step M Base Room Covered Replay). }
intros call site fin hash ptr len value At Origin Path H Hash Al Code Len Addr Small Bound top Fit Hp Exec End Init.
set(wide:=add_interval owns hash top).
set(P:=fun x:state 64 F=>reg x wide /\forall a,watch a ->memory x a=memory site a).
assert(Ms:mapped site)by exact(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At Path)).
assert(Owned:wide packet bytes)by(left;apply Base;right;auto).
destruct(Writers call site hash ptr len At Origin Path H Hash Al Code Len Addr Small Bound Fit Hp)as(Strong & Account).
assert(Address:has_word call(strlit "addr")key).
{ destruct Origin as(finish & install & last & rv & _ & _ & _ & _ & _ & (m & k & AtInstall & Address & Field) & Message & FloorMsg & Keep).
unfold has_word in AtInstall,Message;rewrite Message in AtInstall;injection AtInstall as <-.
specialize(Field ltac:(rewrite frame_slot_offset by(pose proof(w2n_lt ptr);lia);lia)).
unfold gas_cell in AtEntry,Field;rewrite(Keep _ WatchMsg),AtEntry in Field;injection Field as <-;exact Address. }
assert(Query:owned_query 20 wide key).
{ destruct OwnedKey as(BoundKey & Words);split;[exact BoundKey|].
intros a Read;destruct(Words a Read)as(b & n & O & FitW);exists b,n;exact(conj(or_introl O)FitW). }
refine(placed_code_updates site P tx ptr len hash Ms _ _ _ _ _ fin value _ Hash Code Len Exec (conj Init(fun _ _=>eq_refl))).
- intros x y E (R & W);split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)).
- intros x (((hp & os & fs & ws0 & Ptr & Ali & Max & _) & _) & _);exists hp;auto.
- intros x y hp next Mx Frame Keys (R & W);split.
+ refine(registered_table_heap_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp next Mx R Owned Room Frame _ _);apply Keys;cbn;tauto.
+ pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym Ptr)(table_heap_before _ _ _ _ Frame))as Same;injection Same as <-.
intros a K;rewrite(table_older_words _ _ _ _ Frame);[exact(W a K)|pose proof(Fits packet bytes Owned);pose proof(Before a K);lia].
- intros x out v tab desc Visit Tab Key Val Slot (R & Prev) Run.
pose proof(reached_trans _ _ _ _ _ _ At (reached_trans _ _ _ _ _ _ Path Visit))as To.
pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
assert(S:linked_transaction_target x tab)by exact(Strong x out v tab desc Visit Tab Key Val Slot R Run ltac:(lia)).
assert(Q:owned_query 32 wide hash).
{ split;[pose proof(w2n_lt top);lia|intros a W;exists hash,(w2n top-w2n hash);split;[right;auto|]].
apply(query_in_segment hash top hash 32 Al (aligned_heap_next _ _) (N.le_refl _) Fit a W). }
pose proof(creation_journal_reached creation_body entry _ x log (proj1 M) ltac:(split;reflexivity) To J)as Names.
destruct(registered_mutable_jset x out bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide code_row_spec tab hash desc v
(path_mapped _ _ _ _ M To) (fun b n B=>or_introl(Base b n B)) Names Geo ltac:(unfold tx_rows,code_row_spec;cbn[List.In];tauto)
ltac:(unfold code_row_spec;cbn;lia) Slot ltac:(vm_compute;intuition discriminate) S Q Tab Key Val R Run)as(Rt & Cells).
split;[exact Rt|intros a K;destruct(Covered a K)as(b & n & O & Cell);exact(eq_trans(Cells b n a(or_introl O)Cell(Away a K))(Prev a K))].
- intros b x out v Kind Visit K (R & Prev) Run;pose proof(reached_return_time _ _ _ _ Visit)as T;rewrite Exec,Run in T;cbn[snd]in T.
assert(Name:has_word x(strlit "addr")key)by(apply K;unfold has_word;rewrite Addr;exact Address).
assert(Keep:reg out wide /\forall a,watch a ->memory out a=memory x a).
{ destruct Kind as[->| ->].
- exact(Getter wide x out key v (fun b n O=>or_introl O)
(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit)) Name Query R Run ltac:(lia)).
- destruct(Account x out v key Visit Name Query R Run ltac:(lia))as(Ln & Clear).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Path Visit))as To.
pose proof(creation_journal_reached creation_body entry _ x log (proj1 M) ltac:(split;reflexivity) To J)as Names.
refine(registered_mutable_commit x out lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide watch key v
(path_mapped _ _ _ _ M To) Name Query (fun b n B=>or_introl(Base b n B)) Room _ Away Names Geo Ln _ R Run ltac:(lia)).
+ intros a W;destruct(Covered a W)as(b & n & O & FitW);exists b,n;exact(conj(or_introl O)FitW).
+ intros u z rv ClearAt Ru ClearRun ClearTime.
pose proof(reached_trans _ _ _ _ _ _ To ClearAt)as AtU.
destruct(KeyAt u AtU)as(bs0 & Bs0 & Buf0).
pose proof(proj1 Ru)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & Bs & _).
rewrite Bs in Bs0;injection Bs0 as <-.
pose proof(creation_journal_reached creation_body entry _ u log (proj1 M) ltac:(split;reflexivity) AtU J)as Ju.
refine(registered_destroy_storage u z lower bs pl rows count bo arr tx log buf ws dir floor msg fence first packet stop wide watch rv
(path_mapped _ _ _ _ M AtU) (fun b n B=>or_introl(Base b n B)) Room _ Away Scratch Ju Geo Buf0 KeyEnd
(Clear u z rv ClearAt Ru ClearRun ClearTime) Ru ClearRun ClearTime).
intros a W;destruct(Covered a W)as(b & n & O & FitW);exists b,n;exact(conj(or_introl O)FitW). }
exact(conj(proj1 Keep)(fun a W=>eq_trans(proj2 Keep a W)(Prev a W))).
- destruct(proj1 Init)as(h & os & fs & ws0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _);exact Ts.
Qed.
End Writers.
End Qz2e1a.

Module Qz2e1b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2e0b Qz15bf Qzf0d Qzd4 Qz1e5d Qz18 Qz1e Qz3b5 Qz3b7 Qze0 Qz81 Qz55 Qz54 Qz2ac Qze3 Qze1 Qzddd Qz1 Qz159 Qz2022 Qz5 Qz3 Qz4f Qz2e06 Qz19d2 Qz1b57.
Open Scope N_scope.
Section Prefix.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Theorem creation_route_nonce_post (s:state 64 F)(Q:state 64 F->Prop):
mapped entry ->has_word entry(strlit "msg")msg ->storage_before entry tx fence ->
caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
lower<=clock s ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall x y,state_frame y=state_frame x ->Q x ->Q y) ->
(forall (u z:state 64 F),mapped u ->memory_globals u=memory_globals entry ->memaddrs u=memaddrs entry ->be u=be entry ->
(forall key,gas_cell entry msg 32=Word key ->has_word u(strlit "target")key) ->
evaluate(discard_call(strlit "mark_account_created")[Var Local(strlit "target")],u)=(None,z) ->
reg u ->marked_creation_target z bs tx msg fence first owns /\reg z) ->
creation_nonce_children_post entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Q ->
reg entry ->Q s.
Proof.
intros M Msg Storage Path Time Owned Room Before Frame Mark Nonce Init.
destruct(cleared_creation_prefix entry s msg tx fence M Msg Storage Path)as(z & AtZ & Rest & Data & Dom & Byte & Named).
destruct(Qz19d2.path_seq_r creation_body entry _ create_route s _ _ z AtZ Rest eq_refl)as(marked & Execute & After & AtMark).
pose proof(proj1 Init)as(h & os & fs & ws0 & Ptr & Al & Max & _).
pose proof(f_equal fst Data:memory z=memory entry)as Mem.
pose proof(f_equal snd Data:globals z=globals entry)as Gl.
assert(Fr:table_heap_frame entry z h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a _;now rewrite Mem]. }
pose proof(registered_table_heap_frame entry z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h M Init Owned Room Fr
ltac:(now rewrite Gl) ltac:(now rewrite Gl))as Rz.
destruct(Mark z marked (path_mapped _ _ _ _ M AtZ) Data Dom Byte Named Execute Rz)as(Key & Reg).
destruct(Qz19d2.path_seq_r creation_body entry _ create_route s _ create_route marked AtMark After eq_refl)as(charged & Inc & EndPath & _).
pose proof(Qz1b57.path_at _ _ _ _ EndPath eq_refl)as Same;subst charged.
pose proof(reached_child _ _ _ _ _ _ AtMark(seq_left_run _ _ _))as AtNonce.
exact(proj1(marked_nonce_call_post entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
marked s Q Frame (path_mapped _ _ _ _ M AtMark) AtNonce Time Key Reg Owned Room Before Nonce Inc)).
Qed.
Lemma forget_nonce_post (Q:state 64 F->Prop):
creation_nonce_children_post entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Q ->
creation_nonce_children entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch.
Proof.
intros Calls en fin v key extra wide NAt Ev Cut Addr Query R Cold.
destruct(Calls en fin v key extra NAt Ev Cut Addr Query R Cold)as(Read & Commit).
split;[exact Read|intros u z rv Reach Arg Reg Rows Ret;exact(proj2(Commit u z rv Reach Arg Reg Rows Ret))].
Qed.
End Prefix.
End Qz2e1b.

Module Qz2e1c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1e5d Qz1e60 Qz1e5f Qz1e5e Qz17ca Qz15bf Qzf0d Qz1659 Qz15c3 Qzd65 Qz670 Qz8c5 Qz6a5 Qzc08 Qz6a8 Qzd60 Qz8f Qz8c3 Qz1c6 Qz184 Qz67 Qz1e62 Qz3 Qz5 Qz1e Qz18 Qz2ac Qz54 Qze1 Qz1 Qz8b7 Qzd62 Qzd4 Qz4a Qz159.
Import Qz2e06 Qz2e03 Qz11fd Qz2022 Qz2e07 Qz2ef Qz15b0 Qz81 Qz55.
Import extra.
Open Scope N_scope.
Theorem mark_creation_target_keeps_query {F}(en s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns:
let regular:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun u=>registered_heap u bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
(forall b len,regular b len ->owns b len) ->mapped s ->reg s ->
creation_key_at_route en bs tx msg fence first owns ->memory_globals s=memory_globals en ->memaddrs s=memaddrs en ->be s=be en ->
(forall key,gas_cell en msg 32=Word key ->has_word s(strlit "target")key) ->
evaluate(discard_call(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->
(creation_cold_rows en tx fence ->creation_cold_rows t tx fence) /\
(exists key,has_word t(strlit "target")key /\gas_cell t msg 32=Word key) /\creation_key_at_route t bs tx msg fence first owns /\reg t /\forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular reg Base M R Key Data Dom Byte Named Ev.
pose proof(creation_key_data en s bs tx msg fence first owns Data Dom Byte Key)as K.
destruct K as(key & extra & Field & Gr & Operand).
assert(LocalKey:has_word s(strlit "target")key).
{ apply Named;unfold gas_cell in *;now rewrite(f_equal fst Data:memory s=memory en)in Field. }
destruct(plain_call_none s t _ _ Ev)as(pc & ls & sh & v & fin & (args & Actual & Lookup & Tick) & Execute & Shape & ->).
assert(Fn:FLOOKUP guest_table(strlit "mark_account_created")=Some([(strlit "addr",One)],(function_body guestFn_mark_account_created,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(w & -> & Addr & ->).
cbn[extra.OPT_MMAP eval]in Actual;unfold has_word in LocalKey;rewrite LocalKey in Actual;injection Actual as <-.
set(call:=set_locals ls(dec_clock s))in *.
assert(Reg:reg call)by(exact(registered_message_frame s call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R)).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Group:runtime_tables_owning call bs tx msg fence first wide).
{ pose proof Gr as(h & os & fs & ws0 & Ptr & A & Max & _).
exact(reserved_tables_across_older_frame s call bs tx msg fence first h h _ Gr Ptr Ptr A
(conj(N.le_refl _)Max) eq_refl eq_refl eq_refl eq_refl(fun a _=>eq_refl)). }
assert(KR:deployable_key_region call bs tx msg fence first wide).
{ exists key,(fun _ _=>False);split;[exact Addr|split].
- exact(runtime_table_restriction call bs tx msg fence first wide (fun b len=>wide b len \/False) ltac:(intros b len [B|[]];exact B) Group).
- destruct Operand as(Fit & Words);split;[exact Fit|intros a W;destruct(Words a W)as(b & len & O & C);exists b,len;exact(conj(or_introl O)C)]. }
destruct(created_mark_registered call fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide v
(fun b len O=>or_introl(Base b len O)) M (conj Group(proj2 Reg)) KR Execute)as(Account & Final & Keep).
set(out:=set_locals(locals s)fin).
pose proof(registered_message_frame fin out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Final)as(G & C).
pose proof Group as(h & os & fs & ws0 & Ptr & _ & _ & _ & _ & Fm & Mf & _).
assert(FinalCell:gas_cell out msg 32=Word key).
{ unfold gas_cell;change(memory fin (msg+n2w 32)%w=Word key);rewrite(Keep fence(w2n first-w2n fence));[exact Field|left;apply Base;left;right;auto|].
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia. }
split.
{ intro Old;change(creation_cold_rows fin tx fence);apply Account.
pose proof(f_equal fst Data:memory s=memory en)as Mem.
pose proof(f_equal snd Data:globals s=globals en)as Globals.
change(creation_cold_rows s tx fence);destruct Old as(Storage & Row);split.
- apply(carried_storage_before en s tx fence Storage Dom);[now rewrite Globals|intros;now rewrite Mem].
- apply(creation_account_row_frame en s tx fence Row Dom Byte);[unfold gas_cell;now rewrite Mem|intros;now rewrite Mem]. }
split;[exists key;exact(conj LocalKey FinalCell)|split;[exists key,extra;exact(conj FinalCell(conj G Operand))|]].
split;[exact(conj(runtime_table_restriction out bs tx msg fence first wide owns(fun b len R=>or_introl R)G)C)|].
intros b len a O H;exact(Keep b len a(or_introl O)H).
Qed.
End Qz2e1c.

Module Qz2e1d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz3 Qz5 Qz18 Qzde Qz4a Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qze3 Qz895 Qz1b4 Qz1b3 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qz46e Qz46d Qzf42 Qzf3d Qze3 Qz46c Qz1bc Qz1c Qz464 Qz1bd Qz46b Qz2e4 Qzf43 Qz8c.
Import Qz15c0 Qzf44 Qz17c.
Import Qz320 Qz4d Qz325 Qz473 Qz470 Qz105.
Import Qz15bf Qz15c3 Qzf0d Qzddd Qz159 Qz4f Qz8b8.
Import Qz15c4 Qz173a Qz1757 Qz2ca Qz1756 Qz1b9 Qz1af Qz40 Qz1758.
Import Qz175d Qz175a Qz1661 Qz1576 Qz3c8.
Theorem registered_empty_root {F}(s t:state 64 F)rv k
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes
(owns:word 64->N->Prop)(watch:word 64->Prop):
mapped s ->matched_empty_root s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->
source_work statement_steps driver s=Some k ->
registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
k<=99+empty_byte_max /\registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\forall a,watch a ->memory t a=memory s a.
Proof.
intros M Ready Owned Room Before Run Work R.
set(P:=fun x:state 64 F=>registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\forall a,watch a ->memory x a=memory s a).
change(k<=99+empty_byte_max /\P t).
apply(matched_empty_root_driver s t rv k P M Ready Run Work).
- intros x y E (Rx & W);split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Rx)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)).
- intros x y Mx Root (Rx & W).
destruct(root_finish_registered bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch x y Mx Owned Room Root Rx)as(Ry & Words).
exact(conj Ry(fun a A=>eq_trans(Words a A)(W a A))).
- intros en last err v Eq Arg Body (Re & W).
destruct Ready as(ev & rec & w & Ev & Fr & Low & Emp & Cur & Gap & Rest).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Eq;exact M).
assert(A:active_child en ev)by(change(active_child(state_frame en)ev);rewrite Eq;exact Ev).
assert(Em:empty_word en)by(change(empty_word(state_frame en));rewrite Eq;exact Emp).
assert(Cr:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal (@globals _ _) Eq:globals en=globals s);exact Cur).
destruct(exception_catalog_footprint en last ev rec err v Me Em A Fr Cr Low Gap Arg Body)as(Keys & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
pose proof(proj1 Re)as(hp & os & fs & warm & Ptr & Al & Max & _);change(w2n hp<=scratchStart)in Max.
destruct(registered_catalog_data_words en last hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
Me Ptr Owned Room Before Dom Byte Keys (fun p B=>Words p ltac:(lia)) Re)as(Rz & Keep).
exact(conj Rz(fun a A0=>eq_trans(Keep a A0)(W a A0))).
- exact(conj R(fun _ _=>eq_refl)).
Qed.
End Qz2e1d.

Module Qz2e1e.
Import Qz5 Qz173 Qz4a Qzd4.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz8b8 Qz897 Qz3de Qz450 Qz1e62 Qz1e61 Qz1d2a Qz15bf Qz3 Qz1e Qz18 Qz81 Qze1 Qz2ac Qz159 Qz1620 Qz670 Qz8b7 Qzd65 Qzd62.
Open Scope N_scope.

Import SourceSemantics.
Import Qz1e14 Qz17ea Qz8d7 Qz5d5 Qz1631 Qz44f Qzf0d Qz957 Qz8e9 Qzcee Qzd14 Qze3 Qz31e Qz477 Qz1 Qz4f Qzd64.
Import panProps.

Import Qz17e9 Qz23 Qz1659.
Import finite_map.
Import string.
Import mlstring.
Import Qz1e60 Qz2e0d Qz673 Qz1e5d Qz3b5 Qzddd.
Import panLang.
Import Qz616 Qz1d47 Qz60c Qz1d35 Qz1c6c Qz55 Qz184 Qz479.
Local Abbreviation getter:=(function_body guestFn_get_account).
Import Qz2e0e Qz1e61.
Local Abbreviation pre_getter:=(function_body guestFn_get_pre_state_account).
Import Qz60c Qz1c6c.
Import Qz36d Qz2e0f Qz1e62 Qz1e61 Qz318 Qz61c Qz473 Qz670 Qz184 Qzf1b Qzeff Qz6a5 Qzc08 Qzd60 Qzc0c Qze97 Qz8c5 Qz6aa Qzd5d Qz873 Qz874 Qz48f Qz150a Qz187b Qz1d48 Qzd08 Qz60f Qz1e26 Qz6b4 Qz2c2.
Import Parameters.
Local Definition pre_read_family:=Eval vm_compute in grow_preparation 16 [strlit "get_pre_state_account"].
Local Definition pre_member f:=existsb(fun k=>bool_decide(f=k))pre_read_family.
Local Definition root_read_marker (p:prog 64):=match p with
|DecCall _ _ f _ (Seq (If _ (panLang.Return (Var Global k)) _) _)=>bool_decide(f=strlit "ws_get_account_optional") &&bool_decide(k=strlit "empty_trie_root")
|_=>false end.
Local Example pre_read_excludes_storage:forallb(excluded_entry root_read_marker pre_member)(functions guestAst)=true /\
excludes_site root_read_marker pre_member pre_getter=true /\root_read_marker(function_body guestFn_ws_storage_root_of)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma account_read_setter_high {F}(en x z:state 64 F)root site args body ls rt r bs tx msg fence first owns a:
creation_read_root root ->mapped en ->reached root en site x ->calls_here site(strlit "htab_set")args ->
Qz81.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in
runtime_tables_owning call bs tx msg fence first owns ->scratchStart<=w2n a ->
evaluate(body,call)=(r,z) ->finish_or_error r ->memory z a=memory x a.
Proof.
intros Source M At Here Enter call (hp & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & Bs & Ts & Bl & Tx & W & Group & _) High Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(entry_reached root en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Look)as ->.
destruct(read_set_destination root en call Source (proj1 M) Inside)as(field & holder & dst & key & Choice & Fields).
refine(reusable_field_setter_high call z field holder dst key a r Mx Fields _ High Run Flow).
destruct Choice as[->| ->];cbn[field_table_entry table_source]in Fields;destruct Fields as(G & _ & Slot & _).
- rewrite Ts in G;injection G as <-.
destruct(row_binding_member call tx tx_rows fresh (Build_record_table 8 20 24 32) Tx (or_introl eq_refl))as(pre & it & post & Eq & (_ & Field) & _).
change(gas_cell call tx 8=Word(table_address it))in Field;rewrite Slot in Field;injection Field as EqDst.
exists hp,it;split;[exact Ptr|split;[exact Max|split;[exact(eq_sym EqDst)|]]].
enough(I:List.In it((old++fresh)++warm))by(exact(proj1(proj1 Group it I)));apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt.
- rewrite Bs in G;injection G as <-.
destruct(row_binding_member call bs _ old account_index_table Bl ltac:(apply in_or_app;right;left;reflexivity))as(pre & it & post & Eq & (_ & Field) & _).
change(gas_cell call bs 72=Word(table_address it))in Field;rewrite Slot in Field;injection Field as EqDst.
exists hp,it;split;[exact Ptr|split;[exact Max|split;[exact(eq_sym EqDst)|]]].
enough(I:List.In it((old++fresh)++warm))by(exact(proj1(proj1 Group it I)));apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt.
Qed.

Local Example pre_read_plan:invariant_check pure_statement(phrase_tree_check account_witness_site deployable_leaf 7)pre_getter=true.
Proof. vm_compute;reflexivity. Qed.

Theorem creation_pre_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns depth en mid val key a cap:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower pre_getter en msg packet ->reached Qz1e.entry_call start depth_prepare depth ->
reached depth_prepare depth pre_getter en ->scratch_order cap(globals depth) ->cap<=w2n a ->scratchStart<=w2n a ->
evaluate(pre_getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Depth Read Order Cap High Run Time Room Sub Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Depth Read)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me.
set(watch:=fun _:word 64=>False).
pose proof(registered_account_read_updates pre_getter (or_intror eq_refl) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key D U P Nib Sponge Bl Arr Floor Origin Root Run Time Room ltac:(intros x []) Sub ltac:(intros x []) Addr Operand)as Updates.
set(Q:=fun x:state 64 HostMemory.HostMemory=>memory x a=memory en a).
refine(proj1(read_observed_at_allocations en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns watch Room (Sub _ _ (or_intror(conj eq_refl eq_refl))) (fun x (bad:watch x)=>False_rect _ bad)
pre_getter pre_read_plan Q mid val _ _ _ Me Run Time Updates Init eq_refl)).
- intros x z h top Reg Heap [Mem|(Site & v & Empty)] Prior;unfold Q in *;[now rewrite Mem|].
rewrite(initialized_empty_account_keeps_high input ctxt s0 k x z v a D (reached_trans _ _ _ _ _ _ Root Site) High Empty);exact Prior.
- intros site f args x body ls rt r z -> Visit Here Enter call Ev Flow Cut Reg Prior;unfold Q in *.
rewrite(account_read_setter_high en x z pre_getter site args body ls rt r bs tx msg fence first owns a (or_intror(or_intror eq_refl)) Me Visit Here Enter (proj1 Reg) High Ev Flow);exact Prior.
- intros body x z v [->| ->] Site Ev Cut Reg Prior;unfold Q in *.
+ pose proof(reached_trans _ _ _ _ _ _ Read Site)as Rw;destruct(depth_witness_order depth x cap (path_code _ _ (proj1 M) _ _ Depth) Order Rw)as(fp & sp & Fp & Sp & Lim).
destruct(proj1 Reg)as(h & os & fs & warm & Ptr & _ & Max & _).
destruct(wrapper_path_nibble input ctxt s0 k lower pre_getter en msg packet after_block_read x pl D Origin Site Nib)as(nib & Bound & Gap).
enough(Above:w2n nib+64<=w2n a)by(rewrite(reached_witness_high_cell input ctxt s0 k x z v nib a h sp lower D (reached_trans _ _ _ _ _ _ Root Site) High Ptr Max Sp ltac:(lia) U P Cut Bound Above Ev);exact Prior).
change(w2n heap_limit<=w2n a)in High;pose proof(proj1 Init)as(top & _ & _ & _ & _ & _ & HMax & Bst & Txf & Fenc & Msf & E & _);lia.
+ destruct pre_read_excludes_storage as(Closed & Base & Mark);pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 Me) Base Site)as Off;congruence.
Qed.
End Qz2e1e.

Module Qz2e1f.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1d48 Qze82 Qz459 Qz60f Qz458 Qz332 Qz45c Qz1d47 Qz81 Qz5 Qz3 Qz318 Qz8d7 Qze78 Qz319 Qz17c Qz61c.
Open Scope N_scope.
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Example getter_scratch_checker:excludes_site sp_unsafe neutral getter=true /\check_live false getter=true /\directly_safe getter.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem getter_witness_order {F}(en st:state 64 F) cap:
code en=guest_table ->scratch_order cap(globals en) ->reached getter en after_block_read st ->scratch_order cap(globals st).
Proof.
intros C Order At;destruct getter_scratch_checker as(Stable & Live & Safe).
exact(cap_reached_observer_order getter en st cap after_block_read account_witness_site witness_outside_arena_writers
C Stable Live Safe Order At eq_refl).
Qed.

Theorem getter_returns_order {F}(en st:state 64 F) cap rv:
code en=guest_table ->scratch_order cap(globals en) ->evaluate(getter,en)=(Some(panSem.Return rv),st) ->scratch_order cap(globals st).
Proof.
intros C Order Run;destruct getter_scratch_checker as(Stable & Live & Safe).
exact(cap_run getter en st cap _ C Stable Live Safe Order Run Logic.I).
Qed.
Local Definition getter_names:=Eval vm_compute in grow_preparation 16 [strlit "get_account"].
Local Definition getter_member name:=existsb(fun k=>bool_decide(k=name))getter_names.
Definition getter_frame_keys:=map strlit ["ev";"cur_cont";"evm_empty";"frame_mem_ptr"].
Local Example getter_keys_checked:forallb(fun key=>forallb(entry_ok key getter_member)(functions guestAst) &&
keeps_key key getter_member getter)getter_frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Theorem getter_keeps_frame_key {F}(en st:state 64 F)r key:
code en=guest_table ->List.In key getter_frame_keys ->evaluate(getter,en)=(r,st) ->
FLOOKUP(globals st)key=FLOOKUP(globals en)key.
Proof.
intros C I Run;pose proof(proj1(forallb_forall _ _) getter_keys_checked key I)as Check.
apply andb_true_iff in Check as(Closed & Base).
exact(run_keeps_key key getter_member Closed (getter,en) C Base _ _ Run).
Qed.
End Qz2e1f.

Module Qz2e20.
Import Qz5 Qz173 Qz4a Qzd4.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz8b8 Qz897 Qz3de Qz450 Qz1e62 Qz1e61 Qz1d2a Qz15bf Qz3 Qz1e Qz18 Qz81 Qze1 Qz2ac Qz159 Qz1620 Qz670 Qz8b7 Qzd65 Qzd62.
Open Scope N_scope.

Import SourceSemantics.
Import Qz1e14 Qz17ea Qz8d7 Qz5d5 Qz1631 Qz44f Qzf0d Qz957 Qz8e9 Qzcee Qzd14 Qze3 Qz31e Qz477 Qz1 Qz4f Qzd64.
Import panProps.

Import Qz17e9 Qz23 Qz1659.
Import finite_map.
Import string.
Import mlstring.
Import Qz1e60 Qz2e0d Qz673 Qz1e5d Qz3b5 Qzddd.
Import panLang.
Import Qz616 Qz1d47 Qz60c Qz1d35 Qz1c6c Qz55 Qz184 Qz479.
Local Abbreviation getter:=(function_body guestFn_get_account).
Import Qz2e0e Qz1e61.
Local Abbreviation pre_getter:=(function_body guestFn_get_pre_state_account).
Import Qz60c Qz1c6c.
Import Qz36d Qz2e0f Qz1e62 Qz1e61 Qz318 Qz61c Qz473 Qz670 Qz184 Qzf1b Qzeff Qz6a5 Qzc08 Qzd60 Qzc0c Qze97 Qz8c5 Qz6aa Qzd5d Qz873 Qz874 Qz48f Qz150a Qz187b Qz1d48 Qzd08 Qz60f Qz1e26 Qz6b4 Qz2c2.
Import Parameters.
Import Qz2e1e Qz1ec9 Qz3dc.
Local Definition pre_read_family:=Eval vm_compute in grow_preparation 16 [strlit "get_account"].
Local Definition pre_member f:=existsb(fun k=>bool_decide(f=k))pre_read_family.
Local Definition root_read_marker (p:prog 64):=match p with
|DecCall _ _ f _ (Seq (If _ (panLang.Return (Var Global k)) _) _)=>bool_decide(f=strlit "ws_get_account_optional") &&bool_decide(k=strlit "empty_trie_root")
|_=>false end.
Local Example pre_read_excludes_storage:forallb(excluded_entry root_read_marker pre_member)(functions guestAst)=true /\
excludes_site root_read_marker pre_member getter=true /\root_read_marker(function_body guestFn_ws_storage_root_of)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qz187c.
Theorem returning_getter_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached Qz1e.entry_call start getter en ->
(forall x,reached getter en after_block_read x ->scratch_order(w2n a)(globals x)) ->scratchStart<=w2n a ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Order High Run Time Room Sub Addr Operand Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
set(watch:=fun _:word 64=>False).
pose proof(registered_account_read_updates getter (or_introl eq_refl) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key D U P Nib Sponge Bl Arr Floor Origin Root Run Time Room ltac:(intros x []) Sub ltac:(intros x []) Addr Operand)as Updates.
set(Q:=fun x:state 64 HostMemory.HostMemory=>memory x a=memory en a).
refine(proj1(read_observed_at_allocations en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns watch Room (Sub _ _ (or_intror(conj eq_refl eq_refl))) (fun x (bad:watch x)=>False_rect _ bad)
getter nonce_getter_checked Q mid val _ _ _ Me Run Time Updates Init eq_refl)).
- intros x z h top Reg Heap [Mem|(Site & v & Empty)] Prior;unfold Q in *;[now rewrite Mem|].
rewrite(initialized_empty_account_keeps_high input ctxt s0 k x z v a D (reached_trans _ _ _ _ _ _ Root Site) High Empty);exact Prior.
- intros site f args x body ls rt r z -> Visit Here Enter call Ev Flow Cut Reg Prior;unfold Q in *.
rewrite(account_read_setter_high en x z getter site args body ls rt r bs tx msg fence first owns a (or_intror(or_introl eq_refl)) Me Visit Here Enter (proj1 Reg) High Ev Flow);exact Prior.
- intros body x z v [->| ->] Site Ev Cut Reg Prior;unfold Q in *.
+ destruct(Order x Site)as(fp & sp & Fp & Sp & Range).
destruct(proj1 Reg)as(h & os & fs & warm & Ptr & _ & Max & BL & TL & MF & Fst & Limit & _).
destruct(wrapper_path_nibble input ctxt s0 k lower getter en msg packet after_block_read x pl D Origin Site Nib)as(nib & Bound & Gap).
enough(Above:w2n nib+64<=w2n a)by(rewrite(reached_witness_high_cell input ctxt s0 k x z v nib a h sp lower D (reached_trans _ _ _ _ _ _ Root Site)
High Ptr Max Sp (proj2 Range) U P Cut Bound Above Ev);exact Prior).
change(w2n heap_limit<=w2n a)in High;lia.
+ destruct pre_read_excludes_storage as(Closed & Base & Mark);pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 Me) Base Site)as Off;congruence.
Qed.

Theorem creation_transfer_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns parent en mid val key a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached Qz1e.entry_call start prologue parent ->
reached prologue parent getter en ->scratch_order(w2n a)(globals parent) ->scratchStart<=w2n a ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
memory mid a=memory en a.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Depth Read Order High Run Time Room Sub Addr Operand Init.
exact(returning_getter_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a
D U P Nib Sponge Bl Arr Floor Origin (reached_trans _ _ _ _ _ _ Depth Read)
(fun x At=>prologue_witness_scratch_cap parent x (w2n a)(path_code _ start (evaluate_decls_functions _ guestAst s0 D) _ _ Depth)
Order (reached_trans _ _ _ _ _ _ Read At)) High Run Time Room Sub Addr Operand Init).
Qed.
End Qz2e20.

Module Qz2e21.
Import Qz5 Qz173 Qz4a Qzd4.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz8b8 Qz897 Qz3de Qz450 Qz1e62 Qz1e61 Qz1d2a Qz15bf Qz3 Qz1e Qz18 Qz81 Qze1 Qz2ac Qz159 Qz1620 Qz670 Qz8b7 Qzd65 Qzd62.
Open Scope N_scope.

Import SourceSemantics.
Import Qz1e14 Qz17ea Qz8d7 Qz5d5 Qz1631 Qz44f Qzf0d Qz957 Qz8e9 Qzcee Qzd14 Qze3 Qz31e Qz477 Qz1 Qz4f Qzd64.
Import panProps.

Import Qz17e9 Qz23 Qz1659.
Import finite_map.
Import string.
Import mlstring.
Import Qz1e60 Qz2e0d Qz673 Qz1e5d Qz3b5 Qzddd.
Import panLang.
Import Qz616 Qz1d47 Qz60c Qz1d35 Qz1c6c Qz55 Qz184 Qz479.
Local Abbreviation getter:=(function_body guestFn_get_account).
Import Qz2e0e Qz1e61.
Local Abbreviation pre_getter:=(function_body guestFn_get_pre_state_account).
Import Qz60c Qz1c6c.
Import Qz36d Qz2e0f Qz1e62 Qz1e61 Qz318 Qz61c Qz473 Qz670 Qz184 Qzf1b Qzeff Qz6a5 Qzc08 Qzd60 Qzc0c Qze97 Qz8c5 Qz6aa Qzd5d Qz873 Qz874 Qz48f Qz150a Qz187b Qz1d48 Qzd08 Qz60f Qz1e26 Qz6b4 Qz2c2.
Import Parameters.
Import Qz2e1e Qz1ec9 Qz3dc.
Import Qz2e1f Qz2e20 Qz18a4 Qz171a Qze93 Qze6f Qz8b1 Qz54 Qzde.
Theorem registered_getter_stack input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower getter en msg packet ->reached Qz1e.entry_call start getter en ->
frame_record ev ->w2n rec+104<=w2n ev ->startup_stack en ev rec ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
startup_stack mid ev rec.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Fr Gap St Run Time Room Sub Addr Operand Init.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ C _ _ Root)as Ce.
pose proof St as(Ev & Cur & Empty & Stack).
pose proof Stack as(b & h & c & fp & top & _ & _ & _ & _ & _ & _ & _ & Top & Fp & Lo & Ord & Hi).
assert(Ord0:scratch_order(w2n ev)(globals en))by(exists fp,top;auto).
assert(Keys:=fun key I=>getter_keeps_frame_key en mid _ key Ce I Run).
split;[unfold active_child in *;rewrite Keys by(now left);exact Ev|split;[rewrite Keys by(right;now left);exact Cur|split]].
- destruct Empty as(w & E);exists w;rewrite Keys by(right;right;now left);exact E.
- apply(placed_stack_from_fields en mid ev Stack).
+ intros a Field;pose proof(proj2(operand_stack_field_offset ev rec a Fr Gap Field))as Above.
assert(Order:scratch_order(w2n a)(globals en))by(exists fp,top;split;[exact Fp|split;[exact Top|lia]]).
refine(returning_getter_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key a
D U P Nib Sponge Bl Arr Floor Origin Root (fun x At=>getter_witness_order en x _ Ce Order At) _ Run Time Room Sub Addr Operand Init).
exact(N.le_trans _ _ _ (proj1 Fr) Above).
+ destruct(getter_returns_order en mid _ val Ce Ord0 Run)as(fp1 & sp1 & Fp1 & Sp1 & Range).
rewrite Keys in Fp1 by(right;right;right;now left);rewrite Fp in Fp1;injection Fp1 as <-.
exists fp,sp1;split;[rewrite Keys by(right;right;right;now left);exact Fp|auto].
Qed.
End Qz2e21.

Module Qz2e22.
Import Qz5 Qz173 Qz4a Qzd4.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz8b8 Qz897 Qz3de Qz450 Qz1e62 Qz1e61 Qz1d2a Qz15bf Qz3 Qz1e Qz18 Qz81 Qze1 Qz2ac Qz159 Qz1620 Qz670 Qz8b7 Qzd65 Qzd62.
Open Scope N_scope.

Import SourceSemantics.
Import Qz1e14 Qz17ea Qz8d7 Qz5d5 Qz1631 Qz44f Qzf0d Qz957 Qz8e9 Qzcee Qzd14 Qze3 Qz31e Qz477 Qz1 Qz4f Qzd64.
Import panProps.

Import Qz17e9 Qz23 Qz1659.
Import finite_map.
Import string.
Import mlstring.
Import Qz1e60 Qz2e0d Qz673 Qz1e5d Qz3b5 Qzddd.
Import panLang.
Import Qz616 Qz1d47 Qz60c Qz1d35 Qz1c6c Qz55 Qz184 Qz479.
Local Abbreviation getter:=(function_body guestFn_get_account).
Import Qz2e0e Qz1e61.
Local Abbreviation pre_getter:=(function_body guestFn_get_pre_state_account).
Import Qz60c Qz1c6c.
Import Qz36d Qz2e0f Qz1e62 Qz1e61 Qz318 Qz61c Qz473 Qz670 Qz184 Qzf1b Qzeff Qz6a5 Qzc08 Qzd60 Qzc0c Qze97 Qz8c5 Qz6aa Qzd5d Qz873 Qz874 Qz48f Qz150a Qz187b Qz1d48 Qzd08 Qz60f Qz1e26 Qz6b4 Qz2c2.
Import Parameters.
Import Qz2e1e Qz1ec9 Qz3dc.
Import Qz2e1f Qz2e20 Qz18a4 Qz171a Qze93 Qze6f Qz8b1 Qz54 Qzde.
Import Qz2e21 RegisteredStackPhrase.
Theorem initialized_getter_observation input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word 64->Prop) root site:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower root site msg packet ->reached Qz1e.entry_call start root site ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
forall en mid val key ev rec origin,reached root site getter en ->frame_record ev ->w2n rec+104<=w2n ev ->
evaluate(getter,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
let observed:=registered_stack_observation origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch in
observed en ->observed mid.
Proof.
intros D start U P Nib Sponge Bl Arr Floor O Root Room Bounds Includes Cover en mid val key ev rec origin Site Fr Gap Body Time Addr Query observed (R & St & W).
assert(Origin:wrapper_packet_origin start lower getter en msg packet).
{ destruct O as(x & ls & ret & V & E & Ex & C & N & Hp & Earlier);exists x,ls,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Site))))))). }
pose proof(reached_trans _ _ _ _ _ _ Root Site)as At.
destruct(returning_code_account_read input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val key
D U P Nib Sponge Bl Arr Floor Origin At Body Time Room Bounds Includes Cover Addr Query R)as(R1 & W1).
pose proof(registered_getter_stack input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en mid val key ev rec
D U P Nib Sponge Bl Arr Floor Origin At Fr Gap St Body Time Room Includes Addr Query R)as St1.
exact(conj R1(conj St1(fun a A=>eq_trans(W1 a A)(W a A)))).
Qed.
End Qz2e22.

Module Qz2e23.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1e Qz18a2 Qze34 Qz4eb Qz3de Qz1 Qz81 Qz18 Qzc Qz1b3 Qz1da Qz4a Qzde Qze93 Qze3 Qz479 Qz31b Qz5f7 Qzd4 Qz2ea Qze04 Qz1a9.
Import Qz8b1 Qz54 Qz5 Qz3 Qz2ac Qz23 Qz327 Qz173.
Open Scope N_scope.
Local Opaque evaluate.
Theorem initialized_preparation_height input ctxt s0 k s child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start preparation s ->active_child s child ->
gas_cell s child 16=panSem.Word(n2w 0).
Proof.
intros D start Site Active.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(preparation_open_field_path start s (proj1 M) Site)as(op & z & msg & ret & Open & Arg & K & Msg & Run & End & Clock).
pose proof(installed_frame_words input ctxt s0 k _ _ op(strlit "cur_cont") D Open ltac:(cbn;auto))as Cur.
destruct(installed_frame_words input ctxt s0 k _ _ op(strlit "ev") D Open ltac:(cbn;auto))as(parent & Ev).
pose proof(installed_frame_words input ctxt s0 k _ _ op(strlit "evm_empty") D Open ltac:(cbn;auto))as Em.
destruct(frame_open_stack_and_output op z parent (n2w 0) msg ret (path_mapped _ _ _ _ M Open) Em Ev Cur K Arg Run)
as(fp & sp & fr & rec & base & _ & _ & _ & Named & _ & _ & _ & _ & _ & _ & Height & _).
unfold active_child in Active;rewrite(f_equal (@globals _ _) End:globals s=globals z),Named in Active.
injection Active as <-;change(gas_cell(state_frame s)fr 16=panSem.Word(n2w 0));now rewrite End.
Qed.
End Qz2e23.

Module RegisteredDispatchFrame.
Import Qz473.
Import Qz2c Qzec Qz4a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz15af Qz15bf Qz15c4 Qz1a9 Qz1b3 Qzde Qz18 Qze93 Qz1576 Qz1578 Qz157b Qz1580 Qz1582 Qz1585 Qz4f Qz159 Qzddd Qze3 Qz31e Qzd65 Qzd4 Qz54.
Import Qz165c Qz1660 Qz1e Qz81 Qz2ac Qzf0d Qz15c3 Qze97 Qz107e.
Open Scope N_scope.
Import Qz1661 Qz1577 Qze6a Qze68 Qze6b Qz4a Qz477 Qz55.
Import RegisteredStackPhrase Qzc Qz10 Qze92 Qz2ee Qzf28 Qz4b7 Qz1a9 Qz1af Qz48f.
Section RegisteredDispatchFrame.
Context {F:Type}(origin:state 64 F)(ev rec bs pl rows n bo arr tx log buf ws dir:word 64)
(floor:N)(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation observe:= (registered_stack_observation origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Theorem registered_dispatch_frame s t op:
eval s frame_opcode_fetch=Some(ValWord op) ->mapped s ->frame_record ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall z r,evaluate(dispatcher,dispatch_entry s op)=(r,z) ->finish_or_error r ->observe z) ->
evaluate(frame_dispatch_call,s)=(None,t) ->observe t.
Proof.
intros Fetch M Fr Low Gap Owned Room Before Transfer Call;set(en:=dispatch_entry s op)in *.
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t op k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- eapply registered_stack_frame with (s:=z);[reflexivity|exact(Transfer z _ Run Logic.I)].
- destruct(Transfer z _ Run eq_refl)as(R & (Ez & Cz & Bz & Sz) & Words).
pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(exception_stack_placement entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(exception_catalog_footprint entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Keys & Wu).
pose proof(proj1 R)as(hp & os & fs & warm & Ptr & Al & Max & _).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
destruct(registered_catalog_data_words z u hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
Mz Ptr Owned Room Before Dom Byte Keys (fun p B=>Wu p ltac:(lia)) R)as(R1 & W1).
eapply registered_stack_frame with (s:=u);[exact End|].
exact(conj R1(conj Su(fun a A=>eq_trans(W1 a A)(Words a A)))).
Qed.
End RegisteredDispatchFrame.
End RegisteredDispatchFrame.

Module Qz2e25.
Import panLang.
Import Qz1 Qz5.
Import Qz3 Qz165f Qz173 Qz473.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz15af Qz15bf Qz15c4 Qz1a9 Qz1b3 Qzde Qz18 Qze93 Qz1576 Qz1578 Qz157b Qz1580 Qz1582 Qz1585 Qz4f Qz159 Qzddd Qze3 Qz31e Qzd65 Qzd4 Qz54.
Import Qz165c Qz1660 Qz1e Qz81 Qz2ac Qzf0d Qz15c3 Qze97 Qz107e.
Open Scope N_scope.
Import Qz1661 Qz1577 Qze6a Qze68 Qze6b Qz4a Qz477 Qz55.
Import RegisteredStackPhrase Qzc Qz10 Qze92 Qz2ee Qzf28 Qz4b7 Qz1a9 Qz1af Qz48f.
Import RegisteredDispatchFrame Qz20c6 Qz1593 Qz1cf8 Qze69 Qz2c Qz81 Qze1.
Import Ast.
Section RegisteredBalance.
Context {F:Type}(origin:state 64 F)(ev rec bs pl rows n bo arr tx log buf ws dir:word 64)
(floor:N)(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation observe:= (registered_stack_observation origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Theorem registered_balance_dispatch s t current target:
mapped s ->frame_record ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->owns packet bytes ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
eval s frame_opcode_fetch=Some(ValWord(n2w 71)) ->
w2n current+40<=scratchStart ->gas_cell s ev 112=Word current ->gas_cell s current 32=Word target ->
(forall x u v,reached frame_dispatch_call s (function_body guestFn_get_account)x ->
has_word x(strlit "addr")target ->observe x ->evaluate(function_body guestFn_get_account,x)=(Some(panSem.Return v),u) ->observe u) ->
observe s ->evaluate(frame_dispatch_call,s)=(None,t) ->observe t.
Proof.
intros M Fr Low Gap Owned Room Before Fetch Fit Ptr Target Getter Live Call.
pose proof(reached_dispatch_entry frame_dispatch_call s s t (n2w 71) (proj1 M) (reached_root _ _) Fetch Call)as At.
set(en:=dispatch_entry s(n2w 71))in *.
eapply registered_dispatch_frame;[exact Fetch|exact M|exact Fr|exact Low|exact Gap|exact Owned|exact Room|exact Before| |exact Call].
intros fin r Run Flow;change(evaluate(dispatcher,en)=(r,fin))in Run.
destruct balance_route as(cost & Route).
pose proof(selected_opcode_reached frame_dispatch_call s en (n2w 71) eq_refl dispatcher cost _ Route At)as Leaf.
eapply(nullary_dispatch_frame en fin (n2w 71) selfbalance_name (function_body guestFn_op_selfbalance) r observe
(registered_stack_frame origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch)
(ex_intro _ cost Route) balance_lookup eq_refl M);[|exact Run|exact Flow].
intros last o Tick Body Good.
assert(Look:lookup_code(code en)selfbalance_name (@nil(panSem.v 64))=Some(function_body guestFn_op_selfbalance,(FEMPTY,One)))by(change(code en)with(code s);rewrite(proj1 M);exact balance_lookup).
assert(Inner:reached frame_dispatch_call s(function_body guestFn_op_selfbalance)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|].
apply(called_run _ _ _ _ _ _ One);exists [];auto. }
eapply(selfbalance_body_preserves _ _ _ _ ev current target _ observe);[exact Inner|exact M|exact Fr|exact Fit|exact Ptr|exact Target| | | |exact Getter| |exact Body|exact Good].
- intros x (_ & St & _);exact(proj1 St).
- intros x y E;now apply registered_stack_frame.
- intros; eapply registered_stack_phrase;eassumption.
- eapply registered_stack_frame with (s:=s);[reflexivity|exact Live].
Qed.
End RegisteredBalance.
End Qz2e25.

Module Qz2e26.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz15af Qz15bf Qz15c4 Qz1a9 Qz1b3 Qzde Qz18 Qze93 Qz1576 Qz1578 Qz157b Qz1580 Qz1582 Qz1585 Qz4f Qz159 Qzddd Qze3 Qz31e Qzd65 Qzd4 Qz54.
Import Qz165c Qz1660 Qz1e Qz81 Qz2ac Qzf0d Qz15c3 Qze97 Qz107e.
Open Scope N_scope.
Theorem registered_blob_dispatch {F}(initial a b:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes
(owns:word 64->N->Prop)(watch:word 64->Prop):
mapped initial ->reached Qz1e.entry_call initial frame_dispatch_call a ->
blob_words_above initial (w2n pl) ->owns (n2w 88)(w2n bs+80-88) ->owns packet bytes ->
w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall x,watch x ->w2n pl<=w2n x /\w2n x+8<=w2n packet) ->
eval a frame_opcode_fetch=Some(ValWord(n2w 74)) ->driver_stack_placed a ->
evaluate(frame_dispatch_call,a)=(None,b) ->
registered_heap a bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
registered_heap b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
(forall x,watch x ->memory b x=memory a x) /\driver_stack_placed b.
Proof.
intros M Site Words Prefix Packet Low Floor Arr Watch Fetch (ev & rec & Fr & Small & Gap & Stack) Call Reg.
pose proof(proj1 Reg)as(hp & os & fs & warm & H & Al & Max & BL & TL & MF & Fst & Limit & BG & TG & Block & Tx & Warm & Gr & ND & Bounds).
change(w2n hp<=scratchStart)in Max.
destruct(blob_interval_dispatch initial a b ev rec (w2n pl) M Site Words ltac:(lia) Fetch Fr Small Gap Stack Call)
as(St & Keys & W).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
split.
- refine(registered_heap_above a b bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes (w2n pl)
(path_mapped _ _ _ _ M Site) Reg Prefix Low Floor Arr _ Dom Byte W).
intros k I;apply Keys;exact I.
- split;[|exists ev,rec;auto].
intros x X;destruct(Watch x X)as(L & Top);pose proof(Bounds _ _ Packet);apply W;lia.
Qed.
End Qz2e26.

Module Qz2e27.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz46c Qz1707 Qz1312 Qz1712 Qz15c4 Qz18 Qzd4 Qz54 Qzde Qz1710.

Open Scope N_scope.

Theorem registered_finish_catch {F}(s t:state 64 F) exn
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes
(owns:word 64->N->Prop)(watch:word 64->Prop):
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->exception_packet_frame s ->
FLOOKUP(locals s)(strlit "err2")=Some exn ->evaluate(child_catch,s)=(None,t) ->
registered_frame_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch s t.
Proof.
intros M Owned Room Before (ev & rec & Empty & Ev & Cur & Fr & Low & Gap) Err Call.
destruct(finish_catch_body s t exn (proj1 M) Err Call)as(err & ls & u & rv & _ & Arg & Body & End).
destruct(exception_scratch_frame (set_locals ls(dec_clock s))u ev rec err rv M Empty Ev Cur Fr Low Gap Arg Body)as(Keys & Words).
refine(scratch_registered_step child_catch s t None bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch M Owned Room Before _ Call).
split.
- intros k In;rewrite(f_equal (@globals 64 F) End:globals t=globals u);exact(Keys k In).
- intros a Bound;rewrite(f_equal (@memory 64 F) End:memory t=memory u);exact(Words a Bound).
Qed.
End Qz2e27.

Module Qz2e28.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz3 Qz5 Qz18 Qzde Qz4a Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qze3 Qz895 Qz1b4 Qz1b3 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qz46e Qz46d Qzf42 Qzf3d Qze3 Qz46c Qz1bc Qz1c Qz464 Qz1bd Qz46b Qz2e4 Qzf43 Qz8c.
Import Qz15c0 Qzf44 Qz17c.
Import Qz320 Qz4d Qz325 Qz473 Qz470 Qz105.
Import Qz15bf Qz15c3 Qzf0d Qzddd Qz159 Qz4f Qz8b8.
Import Qz3de Qz171e Qz201a Qz1713 Qz1711 Qz2c8 Qz17a Qze67 Qze7a Qz101f Qz150a Qz16f3 Qz15c4 Qz1712 Qz1710 Qz170f Qz2ac Qz31e Qz479 Qz477 Qz171a Qze50.

Import Qz1719 Qz18c4 Qz2026 Qz2027 Qz1718 Qz1336 Qz123e.
Import extra.
Import Qz18c5 Qz18c9.
Local Definition other_names f:=bool_decide(f=strlit "set_retdata") ||bool_decide(f=strlit "state_restore") ||
bool_decide(f=strlit "create_finish") ||bool_decide(f=strlit "rollback_child_access") ||
bool_decide(f=strlit "incorporate_child_on_success").
Local Example other_names_checked:forallb(fun f=>match classify_finish f with finish_other=>other_names f|_=>true end)finish_names=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma all_other_names f:finish_allow f=true ->classify_finish f=finish_other ->other_names f=true.
Proof.
intros P C;unfold finish_allow in P;apply existsb_exists in P as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
pose proof(proj1(forallb_forall _ _)other_names_checked f In)as Name;change (match classify_finish f with finish_other=>other_names f|_=>true end=true) in Name;now rewrite C in Name.
Qed.
Section ChildEffects.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@registered_heap F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).

Local Abbreviation step:=(registered_frame_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).

Definition restore_steps(root:prog 64)(start:state 64 F) lower :=
forall q args s body ls rt r z,reached root start q s ->calls_here q(strlit "state_restore")args ->
Qz81.entry_call s(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock s)in evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->step call z.

Definition live_merge_layout(x call:state 64 F)parent:=
exists child hp,has_word call(strlit "child")child /\w2n child+280<=w2n parent /\heap_ptr_at call hp /\
live_merge_input x call bs tx msg dir hp parent owns watch.
Definition other_finish_site(x call z:state 64 F) f (args:list(exp 64)) lower (r:option(result 64)) :=
if bool_decide(f=strlit "set_retdata") then
reg call ->exists ev,active_child x ev /\frame_record ev /\
(args<>[Var Local(strlit "empty");panLang.Const(n2w 0)] ->
registered_return_buffer bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns call ev)
else if bool_decide(f=strlit "state_restore") then True
else if bool_decide(f=strlit "create_finish") then reg call ->
(exists child,active_child call child /\frame_record child) /\
(forall ret,r=Some(panSem.Return ret) ->child_deposit_publications call lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch)
else if bool_decide(f=strlit "rollback_child_access") then
(~exists child,has_word call(strlit "child")child /\snapshot_covers(memory call)child 168 264 /\snapshot_covers(memory call)child 176 272) ->
reg call ->access_rollback_layout call bs tx dir msg fence first owns watch
else if bool_decide(f=strlit "incorporate_child_on_success") then reg call ->
exists parent,active_child call parent /\frame_record parent /\
(~empty_merge_input call parent ->~live_merge_layout x call parent ->collection_layouts bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch call lower)
else True.

Definition child_finish_sites(en:state 64 F) lower :=
(forall site f args x body ls rt r z,finish_allow f=true ->reached Qz325.finish_body en site x ->calls_here site f args ->
Qz81.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->finish_or_error r ->lower<=clock z ->classify_finish f<>finish_free ->
match classify_finish f with finish_other=>other_finish_site x call z f args lower r |_=>reg call ->finish_layout x f args end) /\
(forall de dv x r z,return_store(panLang.Store de dv)=true ->reached Qz325.finish_body en(panLang.Store de dv)x ->
evaluate(panLang.Store de dv,x)=(r,z) ->launch_flow r ->lower<=clock z ->reg x ->
exists ev,active_child x ev /\frame_record ev).

Theorem registered_child_finish(initial en z:state 64 F) r lower:
mapped initial ->reached Qz1e.entry_call initial Qz325.finish_body en ->mapped en ->empty_word en ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->restore_steps Qz325.finish_body en lower ->child_finish_sites en lower ->
evaluate(Qz325.finish_body,en)=(r,z) ->finish_or_error r ->lower<=clock z ->step en z.
Proof.
intros M0 Root M EmptyAtEntry Owned Room Before Restore (Calls & Stores) Run Flow Cut Init.
set(G:=fun x:state 64 F=>reg x /\forall a,watch a ->memory x a=memory en a).
set(P:=fun x:state 64 F=>exists y,mapped y /\G y /\memory_globals x=memory_globals y /\memaddrs x=memaddrs y /\be x=be y).
assert(Intro:forall x,mapped x ->G x ->P x)by(intros x Mx Gx;exists x;auto).
assert(Move:forall x y,memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y A D B (u & Mu & Gu & Ax & Dx & Bx);exists u;exact(conj Mu(conj Gu(conj(eq_trans A Ax)(conj(eq_trans D Dx)(eq_trans B Bx))))). }
assert(Get:forall x,P x ->G x).
{ intros x(y & My & (Ry & W) & E & D & B);injection E as Mem Gl.
pose proof(proj1 Ry)as(h & os & fs & ws0 & Ptr & Al & Max & _).
assert(H:table_heap_frame y x h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact D|exact B|intros;now rewrite Mem]. }
split;[refine(registered_table_heap_frame y x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h My Ry Owned Room H _ _);now rewrite Gl|intros;now rewrite Mem;apply W]. }
assert(Carry:forall x y,mapped y ->step x y ->P x ->P y).
{ intros x y My S Px;destruct(Get x Px)as(Rx & W);destruct(S Rx)as(Ry & Words);apply(Intro y My);split;[exact Ry|intros a A;exact(eq_trans(Words a A)(W a A))]. }
assert(Time:forall p x o y,reached Qz325.finish_body en p x ->evaluate(p,x)=(o,y) ->lower<=clock y).
{ intros p x o y At E;pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,E in T;cbn[snd]in T;lia. }
assert(Plan:preserves_phrase Qz325.finish_body en P Qz325.finish_body).
{ refine(finish_child_effects Qz325.finish_body en P M Move _ _ _ _).
- intros x y E;apply(Move x y);[exact(f_equal (@memory_globals F) E)|exact(f_equal (@memaddrs 64 F) E)|exact(f_equal (@be 64 F) E)].
- intros k e K x o y At Px E Out;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y (mapped_preserved _ _ _ _ E Mx));[|exact Px].
refine(scratch_registered_step _ x y o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before _ E).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[v|];[|injection E as <- <-;contradiction].
destruct(is_valid_value _ _ _ _);injection E as <- <-;[|contradiction].
split;[|reflexivity]. intros key In;cbn[set_global globals set_globals];rewrite FLOOKUP_UPDATE.
destruct(decide(k=key));[subst key|reflexivity]. destruct K as[->| ->];cbn in In;
repeat destruct In as[In|In];try contradiction;injection In as In;discriminate In.
- intros de dv H x o y At Px E Out;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(Carry x y (mapped_preserved _ _ _ _ E Mx));[|exact Px].
refine(scratch_registered_step _ x y o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before _ E).
split.
2:{ destruct(Stores de dv x o y H At E Out (Time _ _ _ _ At E)(proj1(Get x Px)))as(ev & Ev & Fr).
destruct(reached_global_word _ _ _ _ _ At EmptyAtEntry)as(empty & Name).
intros a Low;cbn[return_store]in H;destruct(ev_offset de)as[k|]eqn:Off in H;[|discriminate H].
destruct(store_step _ _ _ _ _ E)as[(_ & ->)|(_ & dst & val & m & Dst & Val & Write & ->)];[reflexivity|].
assert(Word:w2n k<280 /\exists w,val=ValWord w).
{ destruct dv;cbn[return_value]in H;try discriminate H.
- apply andb_true_iff in H as[O _];apply N.eqb_eq in O;split;[lia|exact(vw_const _ _ _ Val)].
- destruct v;cbn in H;try discriminate H;apply andb_true_iff in H as[O K];apply N.eqb_eq in O;apply bool_decide_spec in K;subst.
split;[lia|exact(vw_global _ _ _ Name _ Val)]. }
destruct Word as(Offset & w & ->);refine(misses_words_sound _ _ _ _ _ _ _ Write).
rewrite(ev_offset_eval x de k ev dst Off Ev Dst);cbn;split;[apply(scratch_frame_slot_disjoint ev (w2n k) a Fr Offset);lia|exact Logic.I]. }
intros key _;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
repeat match type of E with context[match ?c with _=>_ end]=>destruct c end;injection E as _ <-;reflexivity.
- intros site f args Pick Here x body ls rt o y At Px Enter Body End.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)as Inside.
apply(Carry (set_locals ls(dec_clock x)) y (mapped_preserved _ _ _ _ Body(path_mapped _ _ _ _ M Inside))).
+ pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Calls site f args x body ls rt o y Pick At Here Enter Body End(Time _ _ _ _ Inside Body))as Site.
intros R;assert(Choice:finish_layout x f args \/step (set_locals ls(dec_clock x)) y).
{ destruct(classify_finish f)eqn:Kind.
- left;unfold finish_layout;rewrite Kind;exact Logic.I.
- left;exact(Site ltac:(discriminate) R).
- left;exact(Site ltac:(discriminate) R).
- left;exact(Site ltac:(discriminate) R).
- left;exact(Site ltac:(discriminate) R).
- right;specialize(Site ltac:(discriminate));unfold other_finish_site in Site.
destruct(bool_decide(f=strlit "set_retdata"))eqn:Rd.
2:{ destruct(bool_decide(f=strlit "state_restore"))eqn:Undo.
- apply bool_decide_spec in Undo;subst f.
exact(Restore site args x body ls rt o y At Here Enter Body End (Time _ _ _ _ Inside Body)).
- destruct(bool_decide(f=strlit "create_finish"))eqn:Create.
+ apply bool_decide_spec in Create;subst f.
destruct(Site R)as((child & Active & Placed) & Publish).
assert(B:body=function_body guestFn_create_finish)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body;intros AtCall.
exact(registered_child_deposit (set_locals ls(dec_clock x)) lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
y child o Mx Owned Room Before Active Placed Publish Body End (Time _ _ _ _ Inside Body) AtCall).
+ destruct(bool_decide(f=strlit "rollback_child_access"))eqn:UndoAccess.
2:{ destruct(bool_decide(f=strlit "incorporate_child_on_success"))eqn:Success.
2:{ pose proof(all_other_names f Pick Kind)as Name;unfold other_names in Name;rewrite Rd,Undo,Create,UndoAccess,Success in Name;discriminate. }
apply bool_decide_spec in Success;subst f;destruct(Site R)as(parent & Active & Placed & Writes).
destruct(classic(empty_merge_input (set_locals ls(dec_clock x)) parent))as[Empty|Nonempty].
- destruct(quiet_call_finishes_as_return x y (strlit "incorporate_child_on_success") args body ls rt o (proj1 Mx)
ltac:(vm_compute;reflexivity) Enter Body End)as(rv & ->).
assert(B:body=function_body guestFn_incorporate_child_on_success)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body;exact(scratch_registered_step _ (set_locals ls(dec_clock x)) y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before
(proj1(empty_registered_merge (set_locals ls(dec_clock x)) y parent rv Mx Active Placed Empty Body)) Body).
- assert(B:body=function_body guestFn_incorporate_child_on_success)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Root Inside)as Reach;rewrite B in Reach.
destruct(classic(live_merge_layout x (set_locals ls(dec_clock x)) parent))as[Live|Remaining].
+ destruct Live as(child & hp & Name & Gap & Ptr & Geometry).
destruct(quiet_call_finishes_as_return x y (strlit "incorporate_child_on_success") args body ls rt o (proj1 Mx)
ltac:(vm_compute;reflexivity) Enter Body End)as(rv & ->).
pose proof(reached_success_body initial x site args body ls rt M0 (reached_trans _ _ _ _ _ _ Root At) Here Enter)as Origin.
rewrite B in Origin,Body;intros Present.
destruct(registered_live_merge x (set_locals ls(dec_clock x)) bs tx msg dir hp parent owns watch y child rv
pl rows n bo arr log buf ws floor fence first packet bytes Mx Origin Placed Gap Active Active Name
Ptr Ptr Geometry Present Body)as(Post & Words & Capacity);exact(conj Post Words).
+ exact(registered_success_merge bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
x y args body ls rt o parent lower Mx Owned Room Before Active Placed Enter
(collection_sites_from_layout bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch initial _ lower M0 Reach (Writes Nonempty Remaining)) Body End (Time _ _ _ _ Inside Body)). }
apply bool_decide_spec in UndoAccess;subst f.
destruct(quiet_call_finishes_as_return x y (strlit "rollback_child_access") args body ls rt o (proj1 Mx) ltac:(vm_compute;reflexivity) Enter Body End)as(rv & ->).
assert(B:body=function_body guestFn_rollback_child_access)by(rewrite(ep_entry_body _ _ _ _ _ _ (proj1 Mx) Enter);vm_compute;reflexivity).
subst body.
lazymatch type of Site with (~?P0 ->_)=>destruct(classic P0)as[Matched|Different] end.
* destruct Matched as(child & Ch & Ac & St).
exact(scratch_registered_step _ (set_locals ls(dec_clock x)) y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before
(matched_access_frame (set_locals ls(dec_clock x)) y child rv Mx Ch Ac St Body) Body).
* intros AtCall;exact(registered_access_rollback (set_locals ls(dec_clock x)) bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
y rv Mx (Site Different AtCall) Body AtCall). }
apply bool_decide_spec in Rd;subst f.
destruct(Site R)as(ev & Active & Placed & Reuse).
refine(registered_finish_retdata bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
x y args body ls rt o ev Mx Owned Room Before Active Placed (reached_global_word _ _ _ _ _ At EmptyAtEntry) Enter _ Body End).
intros len cap Arg Cap NZ Fits.
destruct(decide(args=[Var Local(strlit "empty");panLang.Const(n2w 0)]))as[->|Nonliteral].
+ destruct(Qz1bce.retdata_arguments x _ body ls rt (proj1 Mx) Enter)as(src & size & Args & _ & N).
cbn[extra.OPT_MMAP]in Args;destruct(eval x (Var Local(strlit "empty")))in Args;[|discriminate].
injection Args as _ E;subst size;change(FLOOKUP ls(strlit "n")=Some(ValWord len))in Arg.
exfalso;apply NZ;unfold ValWord in N,Arg;congruence.
+ exact(registered_buffer_read bs pl rows n bo arr tx log buf ws dir floor msg packet bytes owns
(set_locals ls(dec_clock x)) ev len cap Mx Active Placed (Reuse Nonliteral) Cap NZ Fits). }
destruct Choice as[Layout|Keep];[|exact(Keep R)].
exact(scratch_registered_step body (set_locals ls(dec_clock x)) y o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mx Owned Room Before
(laid_out_finish_frame x y f args body ls rt o Mx (reached_global_word _ _ _ _ _ At EmptyAtEntry) Enter Layout Body End) Body R).
+ exact(Move x _ eq_refl eq_refl eq_refl Px). }
apply(Get z);refine(Plan _ _ _ (reached_root _ _)(Intro en M(conj Init(fun _ _=>eq_refl))) Run _).
destruct r as[[]|];cbn in Flow|-*;auto.
Qed.
End ChildEffects.
End Qz2e28.

Module Qz2e29.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz1707 Qz1712 Qz15c4 Qz15c3 Qzf0d Qz15bf Qze3 Qz1a9 Qz1b3 Qz2c Qzc Qz10 Qze71 Qz2ee Qz81 Qz54 Qz55 Qz473 Qzde Qz18 Qz1e Qz1.
Open Scope N_scope.

Section Dispatch.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@registered_heap F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step:=(registered_frame_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition registered_opcode_leaf(s:state 64 F)(byte:word 8) lower:=
let entry:=dispatch_entry s(w2w byte) in
forall steps leaf,dispatch_route(w2w byte)dispatcher=Some(steps,Some leaf) ->
forall res z,evaluate(leaf,entry)=(res,z) ->finish_or_error res ->lower<=clock z ->reg entry ->
reg z /\(forall a,watch a ->memory z a=memory entry a) /\
(forall exn,res=Some(Exception(strlit "EvmErr")exn) ->exception_packet_frame z).

Theorem selected_registered_dispatch(s t:state 64 F)(byte:word 8) lower:
eval s frame_opcode_fetch=Some(ValWord(w2w byte)) ->mapped s ->owns packet bytes ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
registered_opcode_leaf s byte lower ->evaluate(frame_dispatch_call,s)=(None,t) ->lower<=clock t ->step s t.
Proof.
intros Fetch M Own Room Before Leaf Call Time Reg;set(en:=dispatch_entry s(w2w byte))in *.
assert(In:List.In(N.to_nat(w2n byte))opcode_bytes)by(apply List.in_seq;pose proof(w2n_lt byte);change(dimword 8)with 256 in *;lia).
pose proof checked_dispatch_routes as Check;apply List.forallb_forall with(x:=N.to_nat(w2n byte))in Check;[|exact In].
unfold route_ceiling in Check;rewrite N2Nat.id in Check;change(n2w(w2n byte):word 64)with(w2w byte:word 64)in Check.
destruct(dispatch_route (w2w byte) dispatcher)as[[cost[p|]]|]eqn:R in Check;try discriminate Check.
pose proof(dispatch_route_sound _ _ _ R en (eq_refl:has_word en(strlit "op")(w2w byte)))as(_ & Route & _).
assert(Re:reg en)by exact(registered_message_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Reg).
destruct(source_work_total statement_steps frame_dispatch_call s)as(k & W).
destruct(frame_call_execution s t (w2w byte) k (proj1 M) Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- fold en in Run;rewrite Route in Run.
destruct(Leaf cost p R _ z Run Logic.I Time Re)as(End & Words & _).
split;[exact(registered_message_frame z (set_locals(locals s)z) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl End)|exact Words].
- fold en in Run;pose proof(mapped_preserved _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
assert(Cut:lower<=clock z)by(pose proof(evaluate_clock _ _ _ _ Handler)as T;change(clock t<=clock z)in T;lia).
rewrite Route in Run;destruct(Leaf cost p R _ z Run eq_refl Cut Re)as(Rz & Words & Layout).
destruct(Layout exn eq_refl)as(ev & rec & Empty & Ev & Cur & Fr & Low & Gap).
destruct(caught_handler_body caught t exn (proj1 Mz) eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(e:=set_locals ls(dec_clock caught))in *.
pose proof(exception_scratch_frame e u ev rec err v Mz Empty Ev Cur Fr Low Gap Arg Body)as Foot.
pose proof(registered_message_frame z e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rz)as RegE.
destruct(scratch_registered_step _ e u _ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch Mz Own Room Before Foot Body RegE)as(Ru & Older).
split;[exact(registered_message_frame u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Ru)|].
intros a A;exact(eq_trans(f_equal(fun st=>memory st a)End)(eq_trans(Older a A)(Words a A))).
Qed.
End Dispatch.
End Qz2e29.

Module Qz2e2a.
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
Import Qz81 Qze1 Qz54 Qz3 Qz5 Qzdf Qz8f Qz173 Qz36d Qz8aa Qz1c6 Qzf0 Qz1 Qz18 Qz51 Qz50 Qz4a Qze3 Qz8b1 Qz8b0 Qzdc2 Qz8b2 Qz8af Qz899.
Open Scope N_scope.
Import Parameters.
Import Qz1e Qzf5 Qzf3e Qze45 Qz1ba Qz40 Qz1af Qz382 Qz36e Qze03 Qz328 Qzf3f Qzf40 Qz23 Qz5d5 Qz330 Qz2ac Qz897 Qz63 Qz2e0 Qz18.
Import lemmas.
Local Opaque evaluate guest_table.
Import Qzf41 Qzf3d Qz46d Qz67 Qz4d Qz8c.
Import Qz890 Qz31e Qz150a.
Lemma epilogue_restore_frame {F}(s t:state 64 F)(P:state 64 F->Prop) lower:
code s=guest_table ->
(forall x y,state_frame y=state_frame x ->P x ->P y) ->
(forall q args x body ls rt v z,reached Qz46d.epilogue_call s q x ->
calls_here q(strlit "state_restore")args ->Qz81.entry_call x(strlit "state_restore")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(Some(panSem.Return v),z) ->
lower<=clock z ->P call ->P z) ->
evaluate(Qz46d.epilogue_call,s)=(None,t) ->lower<=clock t ->P s ->P t.
Proof.
intros C Move Restore Run Cut Ps.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & rv & z & Args & L & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "frame_epilogue")=Some([],(function_body guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(Hit:reached Qz46d.epilogue_call s(function_body guestFn_frame_epilogue)en).
{ eapply reached_child;[apply reached_root|apply called_run with (rt:=rt)].
exists vs;exact(conj Args(conj L(returned_discard_has_clock _ _ _ _ Run))). }
cbv[function_body guestFn_frame_epilogue body]in Body,Hit.
lazymatch type of Body with evaluate(Seq ?p _,_)=_=>destruct(seq_return_after _ _ _ _ _ (fun x y v H=>falls_through_sound p eq_refl x y _ H) Body)as(mid & Choose & End);
pose proof(reached_child _ _ _ _ _ _ Hit(seq_left_run _ _ en))as IfSite end.
assert(Final:state_frame(set_locals(locals s)z)=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _ <-;reflexivity. }
apply(Move mid _ Final).
assert(Pen:P en)by exact(Move s en eq_refl Ps).
rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
lazymatch type of IfSite with reached _ _ (If ?g ?a ?b) _=>
destruct(eval en g)as[[[w]| |]|]eqn:G in Choose;try discriminate Choose;
pose proof(branch_run g a b en w G)as Arm end.
destruct(negb _)in Choose,Arm.
- pose proof(reached_child _ _ _ _ _ _ IfSite Arm)as Site.
destruct(ordinary_call_exit _ _ _ _ _ Choose Logic.I)as(vs2 & p & locals2 & shape2 & value & out & Args2 & Lookup & E & _ & ->).
apply(Move out (set_locals(locals en)out) eq_refl).
refine(Restore _ _ en p locals2 shape2 value out Site (conj eq_refl eq_refl) _ E _ (Move en (set_locals locals2(dec_clock en)) eq_refl Pen)).
+ exists vs2;exact(conj Args2(conj Lookup(returned_discard_has_clock _ _ _ _ Choose))).
+ pose proof(evaluate_clock _ _ _ _ End)as ClockEnd;cbn[set_locals clock]in Cut,ClockEnd|-*;lia.
- rewrite evaluate_eqn in Choose;injection Choose as <-;exact Pen.
Qed.
End Qz2e2a.

Module Qz2e2b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz46c Qz464 Qz46d Qzf3d Qz1bc Qz1c Qz1b3 Qz1 Qz1da Qz1b0 Qz18 Qz2e4 Qz3 Qz5 Qz1bd Qz46b Qzc.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Lemma done_finish_branches {F}(s t:state 64 F):
has_word s(strlit "done")(n2w 1) ->evaluate(frame_finish_select,s)=(None,t) ->
exists ep,evaluate(Qz46d.epilogue_call,s)=(None,ep) /\
(evaluate(root_finish,ep)=(None,t) \/ (eval ep kind_test=Some(ValWord(n2w 0)) /\evaluate(child_arm,ep)=(None,t))).
Proof.
intros Done Run;change(evaluate(If finish_condition finish_when_done panLang.Skip,s)=(None,t))in Run.
assert(On:eval s finish_condition=Some(ValWord(n2w 1)))by(cbn[finish_condition frame_finish_select frame_iteration function_body guestFn_run_frames body eval];rewrite Done;reflexivity).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite On in Run;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite choose_child_shape in Run.
destruct(seq_done _ _ _ _ Run)as(x & Skip & Tail);rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(seq_done _ _ _ _ Tail)as(ep & Epi & Choose);exists ep;split;[exact Epi|].
unfold choose_child in Choose;rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose.
destruct(eval ep kind_test)as[[[w]| |]|]eqn:Kind;try discriminate Choose.
destruct(bool_decide(w=n2w 0))eqn:Zero;[right;apply bool_decide_spec in Zero;subst w;auto|left;exact Choose].
Qed.
End Qz2e2b.

Module Qz2e2c.
Import RegisteredStackPhrase Qz2e25 Qz673 Qze93.
Import Qz2e26 Qz1660.
Import Qz15aa Qz3b9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1e Qz3 Qz5 Qz18 Qzde Qz4a Qz2c2 Qzd4 Qz8af Qz899 Qz8b2 Qz8b1 Qz321 Qz1da Qz81 Qze1 Qze3 Qz895 Qz1b4 Qz1b3 Qz2e5 Qzc Qz10 Qzf Qz4e8 Qz3d2 Qz8b4 Qz703 Qz54 Qz1c6 Qz8f Qz173 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qzd65.
Import Qzf02 Qz1a9 Qze71 Qze6a Qzde Qz4a Qz2ac Qz472 Qz1b0 Qz1b3 Qz46f Qz40 Qzf03 Qz55 Qz2c Qze6b.
Import Parameters.
Import Qz46e Qz46d Qzf42 Qzf3d Qze3 Qz46c Qz1bc Qz1c Qz464 Qz1bd Qz46b Qz2e4 Qzf43 Qz8c.
Import Qz15c0 Qzf44 Qz17c.
Import Qz320 Qz4d Qz325 Qz473 Qz470 Qz105.
Import Qz15bf Qz15c3 Qzf0d Qzddd Qz159 Qz4f Qz8b8.
Import Qz15c4 Qz1712 Qz2e27 Qz2e28 Qz1707 Qz2e29 Qz15af Qz1661 Qz1742 Qz173a.
Import Qz2e2a Qz1713 Qz3de.
Lemma done_epilogue_site {F}(s:state 64 F):
has_word s(strlit "done")(n2w 1) ->reached frame_finish_select s Qz46d.epilogue_call s.
Proof.
intros Done.
assert(On:eval s finish_condition=Some(ValWord(n2w 1)))by(cbn[finish_condition frame_finish_select frame_iteration function_body guestFn_run_frames body eval];rewrite Done;reflexivity).
assert(At:reached frame_finish_select s finish_when_done s).
{ apply(reached_child _ _ _ _ _ _ (reached_root _ _));change(child_run(If finish_condition finish_when_done panLang.Skip)s finish_when_done s);
exact(branch_run _ _ _ _ _ On). }
rewrite choose_child_shape in At.
eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run].
Qed.
Import Qz2e2b.
Lemma done_finish_branches {F}(s t:state 64 F):
has_word s(strlit "done")(n2w 1) ->evaluate(frame_finish_select,s)=(None,t) ->
exists ep,evaluate(Qz46d.epilogue_call,s)=(None,ep) /\
(evaluate(root_finish,ep)=(None,t) \/ (eval ep kind_test=Some(ValWord(n2w 0)) /\evaluate(child_arm,ep)=(None,t))).
Proof. apply Qz2e2b.done_finish_branches. Qed.
Section DriverBranches.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@registered_heap F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Local Abbreviation step := (registered_frame_step bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch).
Definition driver_finish_writers(s:state 64 F) lower :=
(forall en res z,reached frame_finish_select s Qz325.finish_body en ->finish_or_error res ->
evaluate(Qz325.finish_body,en)=(res,z) ->lower<=clock z ->
child_finish_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch en lower) /\
(forall h last exn,reached frame_finish_select s child_catch h ->FLOOKUP(locals h)(strlit "err2")=Some exn ->
evaluate(child_catch,h)=(None,last) ->lower<=clock last ->reg h ->finish_exception_layout h).

Definition balance_target_owned(a:state 64 F):=forall ev,active_child a ev ->
exists current target,w2n current+40<=scratchStart /\gas_cell a ev 112=Word current /\
gas_cell a current 32=Word target /\owned_query 20 owns target.
Definition driver_getter_observation(s:state 64 F) lower:=forall en mid val key ev rec origin,
reached driver s (function_body guestFn_get_account) en ->frame_record ev ->w2n rec+104<=w2n ev ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
has_word en(strlit "addr")key ->owned_query 20 owns key ->
let observed:=registered_stack_observation origin ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch in
observed en ->observed mid.

Definition registered_driver_sites(s:state 64 F) lower :=
(forall a b,reached driver s frame_finish_select a ->has_word a(strlit "done")(n2w 1) ->
evaluate(frame_finish_select,a)=(None,b) ->lower<=clock b ->
forall ep,evaluate(Qz46d.epilogue_call,a)=(None,ep) ->eval ep kind_test=Some(ValWord(n2w 0)) ->evaluate(child_arm,ep)=(None,b) ->reg a ->driver_stack_placed a ->driver_finish_writers a lower /\
(has_word b(strlit "go")(n2w 0) \/driver_stack_placed b)) /\
(forall a b (op:word 8),reached driver s frame_dispatch_call a ->
eval a frame_opcode_fetch=Some(ValWord(w2w op)) ->
evaluate(frame_dispatch_call,a)=(None,b) ->lower<=clock b ->
~priced_stack_at a op ->w2n op<>74 ->(w2n op=71 ->~balance_target_owned a) ->memory_globals a<>memory_globals s ->(forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\
(cell_nat a ev 16=0 ->w2n op=71)) ->reg a ->driver_stack_placed a ->
registered_opcode_leaf bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch a op lower /\driver_stack_placed b).

Theorem registered_driver_from_sites(initial s t:state 64 F) rv lower:
mapped initial ->reached Qz1e.entry_call initial driver s ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall a,watch a ->w2n a+8<=w2n packet) ->evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
blob_words_above initial (w2n pl) ->owns(n2w 88)(w2n bs+80-88) ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 ->
(forall a,watch a ->w2n pl<=w2n a) ->driver_getter_observation s lower ->balance_target_owned s ->(forall ev,active_child s ev ->cell_nat s ev 16=0) ->driver_stack_placed s ->restore_steps bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch driver s lower ->registered_driver_sites s lower ->step s t.
Proof.
intros M0 Root M Owned Room Before Run Cut Blob Prefix PlLow Floor Arr WatchLow Getter TargetAtStart EmptyAtStart Stack Restore (Finish & Dispatch) Init.
set(G:=fun u:state 64 F=>reg u /\forall a,watch a ->memory u a=memory s a).
assert(Pass:forall x y,step x y ->G x ->G y).
{ intros x y Step (R & W);destruct(Step R)as(End & Move);split;[exact End|intros a A;exact(eq_trans(Move a A)(W a A))]. }
change(G t);apply(placed_catalog_driver_return s t rv lower G);[exact M|exact(conj(conj Init(fun _ _=>eq_refl))Stack)| | | | | |exact Run|exact Cut].
- intros x y E (R & W);split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)).
- intros x (((hp & os & fs & warm & H & Al & Max & _) & _) & _);exists hp;auto.
- intros x y hp At Ex H Keys Words;apply(Pass x y).
exact(registered_catalog_dispatch_words x y hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
(path_mapped _ _ _ _ M At) H Owned Room Before Ex Keys Words).
- intros a b At Done E Time (Ga & Sa);pose proof(path_mapped _ _ _ _ M At)as Ma.
assert(Rollback:forall ep,evaluate(Qz46d.epilogue_call,a)=(None,ep) ->lower<=clock ep ->step a ep).
{ intros ep Epi TimeEp Ra.
set(Q:=fun y:state 64 F=>reg y /\forall w,watch w ->memory y w=memory a w).
change(Q ep);refine(epilogue_restore_frame a ep Q lower (proj1 Ma) _ _ Epi TimeEp (conj Ra(fun _ _=>eq_refl))).
+ intros x y Same (Rx & W);split;[exact(registered_message_frame x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Same Rx)|].
intros w Ww;exact(eq_trans(f_equal(fun st=>memory st w)Same)(W w Ww)).
+ intros q args x body ls rt v z Visit Here Enter call Eval Tz (Rc & W).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ (done_epilogue_site a Done)Visit))as Hit.
destruct(Restore q args x body ls rt (Some(panSem.Return v)) z Hit Here Enter Eval Logic.I Tz Rc)as(Rz & Words).
split;[exact Rz|intros w Ww;exact(eq_trans(Words w Ww)(W w Ww))]. }
destruct(done_finish_branches a b Done E)as(ep & Epi & [Exit|(Kind & Arm)]).
{ split;[|left;exact(root_finish_clears_go ep b Exit)].
apply(Pass ep b(root_finish_registered bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
ep b (mapped_preserved _ _ _ _ Epi Ma) Owned Room Exit)).
apply(Pass a ep);[apply(Rollback ep Epi);pose proof(evaluate_clock _ _ _ _ Exit);lia|exact Ga]. }
destruct(Finish a b At Done E Time ep Epi Kind Arm (proj1 Ga) Sa)as((Child & Handler) & Next).
assert(EmptyA:empty_word a)by(destruct Sa as(ev & rec & Fr & Low & Gap & Ev & Cur & Empty & _);exact Empty).
assert(Gb:G b).
{ apply(Pass a b);[|exact Ga].
refine(registered_finish_select _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b lower Ma Owned Room Done E Time (conj (fun ep0 E0 _ _=>Rollback ep0 E0)(conj _ _))).
- intros en r z Here Flow Body TimeZ.
exact(registered_child_finish bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
initial en z r lower M0 (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Here)) (path_mapped _ _ _ _ Ma Here) (reached_global_word _ _ _ _ _ Here EmptyA) Owned Room Before (fun q args x body ls rt out fin Hit=>Restore q args x body ls rt out fin (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Here Hit))) (Child en r z Here Flow Body TimeZ) Body Flow TimeZ).
-
intros h last exn Here Err Call TimeH Rh.
exact(registered_finish_catch h last exn bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
(path_mapped _ _ _ _ Ma Here) Owned Room Before (finish_exception_packet h (reached_global_word _ _ _ _ _ Here EmptyA)(Handler h last exn Here Err Call TimeH Rh)) Err Call Rh). }
split;[exact Gb|destruct Next as[Stop|Next];[now left|right;exact(conj Gb Next)]].
- intros a b op At Fetch No E Time (Ga & Sa).
destruct(N.eq_dec(w2n op)74)as[Fee|Other].
{ change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Fee in Fetch.
destruct(registered_blob_dispatch initial a b bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
M0 (reached_trans _ _ _ _ _ _ Root At) Blob Prefix Owned PlLow Floor Arr (fun x X=>conj(WatchLow x X)(Before x X))
Fetch Sa E (proj1 Ga))as(Rb & W & Sb).
exact(conj(conj Rb(fun x X=>eq_trans(W x X)(proj2 Ga x X)))Sb). }
destruct(classic(w2n op=71 /\balance_target_owned a))as[(Byte & Identified)|Missing].
{ destruct Sa as(ev & rec & Fr & Small & Gap & St).
destruct(Identified ev(proj1 St))as(current & target & Fit & Link & Field & Query).
change(eval a frame_opcode_fetch=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch.
destruct(registered_balance_dispatch a ev rec bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
a b current target (path_mapped _ _ _ _ M At) Fr Small Gap Owned Room Before Fetch Fit Link Field
(fun x z v Here Addr Obs Body=>Getter x z v target ev rec a (reached_trans _ _ _ _ _ _ At Here) Fr Gap Body
ltac:(pose proof(reached_return_time _ _ _ _ Here)as T;rewrite E,Body in T;exact(N.le_trans _ _ _ Time T)) Addr Query Obs)
(conj(proj1 Ga)(conj St(fun _ _=>eq_refl))) E)as(Rb & Sb & W).
split;[exact(conj Rb(fun x X=>eq_trans(W x X)(proj2 Ga x X)))|exists ev,rec;auto]. }
assert(Operands:forall ev,active_child a ev ->opcode_pop_prefix(w2w op)<=cell_nat a ev 16 /\(cell_nat a ev 16=0 ->w2n op=71)).
{ intros ev Active;destruct(unpriced_operands a op ev No Active)as(Enough & Empty).
split;[exact Enough|intro Zero;destruct(Empty Zero)as[Same|[Bad|[]]];congruence]. }
assert(Changed:memory_globals a<>memory_globals s).
{ intro Same;pose proof(f_equal snd Same:globals a=globals s)as Gl;pose proof(f_equal fst Same:memory a=memory s)as Mem.
assert(Active:forall ev,active_child a ev ->active_child s ev)by(unfold active_child;now rewrite Gl).
destruct Sa as(ev & rec & Fr & Small & Gap & St).
pose proof(proj1 St)as Ev;apply Missing;split.
- apply(proj2(Operands ev Ev)).
unfold cell_nat,gas_cell;rewrite Mem;exact(EmptyAtStart ev(Active ev Ev)).
- intros frame Ef;destruct(TargetAtStart frame(Active frame Ef))as(current & target & Fit & Link & Field & Q).
exists current,target;unfold gas_cell in *;now rewrite Mem. }
destruct(Dispatch a b op At Fetch E Time No Other ltac:(tauto) Changed Operands (proj1 Ga) Sa)as(Leaf & Sb);split;[|exact Sb].
apply(Pass a b);[|exact Ga].
exact(selected_registered_dispatch bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
a b op lower Fetch (path_mapped _ _ _ _ M At) Owned Room Before Leaf E Time).
Qed.
End DriverBranches.
End Qz2e2c.

Module Qz2e2d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qzddd Qz15b0 Qz15be Qzf0d Qz15bc Qz1394 Qz107e Qz18 Qz5 Qz3 Qze63 Qz139d Qz139b Qzd78 Qzde Qz4a Qz2c2 Qz670.
Open Scope N_scope.

Import Qz15bf Qz55.
Import Qz1ec6 Qz54 Qz8b8 Qz479 Qz31e Qz150a Qz81 Qze1 Qze3 Qze89 Qz123e Qz173 Qz2ac Qz159 Qz4f Qz1.
Import panProps.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation getter:=(function_body guestFn_get_account).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Example get_returns:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",panLang.One)],(getter,panLang.One)) /\evm_quiet_fn(strlit "get_account")=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate guest_table.
Theorem registered_transfer_with_invariant {F}(en t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes (watch:word 64->Prop) (Q:state 64 F->Prop) lower ret:
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes in
(forall u v h top,mapped u ->reg u ->table_heap_frame u v h top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->Q u ->Q v) ->
mapped en ->Q en ->reg en ->owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->
lower<=clock v ->reg u ->Q u ->reg v /\Q v /\forall a,watch a ->memory v a=memory u a) ->
evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
reg t /\Q t /\forall a,watch a ->memory t a=memory en a.
Proof.
intros reg Preserve M InitialQ Init Owned Room Before Sites Run Cut.
set(P:=fun x:state 64 F=>reg x /\Q x /\forall a,watch a ->memory x a=memory en a).
set(R:=fun x:state 64 F=>exists y,mapped y /\P y /\memory_globals x=memory_globals y /\memaddrs x=memaddrs y /\be x=be y).
assert(Intro:forall x,mapped x ->P x ->R x)by(intros x Mx Px;exists x;auto).
assert(Heap:forall x,R x ->exists hp,heap_ptr_at x hp /\alignment.aligned 3 hp /\w2n hp<=w2n heap_limit).
{ intros x(y & My & ((Group & _) & _) & Data & _);destruct Group as(h & os & fs & ws0 & Ptr & Al & Max & _).
exists h;split;[unfold heap_ptr_at;rewrite(f_equal snd Data:globals x=globals y);exact Ptr|auto]. }
assert(Carry:forall u v hp top,mapped u ->P u ->table_heap_frame u v hp top ->(forall a,scratchStart<=w2n a ->memory v a=memory u a) ->
FLOOKUP(globals v)(strlit "bal_accounts")=FLOOKUP(globals u)(strlit "bal_accounts") ->
FLOOKUP(globals v)(strlit "bal_idx_accts")=FLOOKUP(globals u)(strlit "bal_idx_accts") ->P v).
{ intros u v h top Mu (Ru & Qu & Words) Frame High Names Ix;split;[exact(registered_table_heap_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mu Ru Owned Room Frame Names Ix)|].
split;[exact(Preserve u v h top Mu Ru Frame High Qu)|].
pose proof(proj1 Ru)as(h0 & os & fs & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(table_heap_before _ _ _ _ Frame)as H;pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as <-.
intros a A;rewrite(table_older_words _ _ _ _ Frame);[exact(Words a A)|pose proof(Before a A);pose proof(Fits _ _ Owned);lia]. }
assert(Extract:forall x,R x ->P x).
{ intros x(y & My & Py & Data & Dom & Byte).
destruct(Heap y(Intro y My Py))as(h & Ptr & Al & Max).
pose proof(f_equal snd Data:globals x=globals y)as G;pose proof(f_equal fst Data:memory x=memory y)as Mem.
apply(Carry y x h h My Py);[constructor;[exact Ptr|unfold heap_ptr_at;now rewrite G|exact Al|lia|now rewrite G|now rewrite G|exact Dom|exact Byte|intros;now rewrite Mem]|intros a _;now rewrite Mem|now rewrite G|now rewrite G]. }
assert(Same:forall u v,memory_globals v=memory_globals u ->memaddrs v=memaddrs u ->be v=be u ->R u ->R v).
{ intros u v Data Dom Byte(y & My & Py & D & B & E);exists y;exact(conj My(conj Py(conj(eq_trans Data D)(conj(eq_trans Dom B)(eq_trans Byte E))))). }
assert(Act:forall b u v value,(b=getter \/b=commit) ->reached move en b u ->evaluate(b,u)=(Some(panSem.Return value),v) ->R u ->R v).
{ intros b u v value Kind At Ex Ru;destruct(Extract u Ru)as(Reg & Q0 & W).
pose proof(reached_return_time _ _ _ _ At)as T;rewrite Run,Ex in T;cbn[snd]in T.
destruct(Sites b u v value Kind At Ex ltac:(lia) Reg Q0)as(End & Qend & Move).
apply(Intro v (mapped_preserved _ _ _ _ Ex(path_mapped _ _ _ _ M At)));exact(conj End(conj Qend(fun a A=>eq_trans(Move a A)(W a A)))). }
apply(Extract t);refine(returning_transfer_observed en t R ret M (Intro en M(conj Init(conj InitialQ(fun _ _=>eq_refl)))) Same Heap _ _ _ Run).
- intros u v h top Mu Mv Ru Frame High A I;exact(Intro v Mv(Carry u v h top Mu(Extract u Ru)Frame High A I)).
- intros site args Here x body ls rt r y At Rx Enter Body Flow;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(quiet_call_finishes_as_return x y _ args body ls rt r C(proj2 get_returns)Enter Body Flow)as(value & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ C(proj1 get_returns)L)as ->.
exact(Act getter _ y value (or_introl eq_refl)(entry_reached _ _ _ _ _ _ _ _ _ At Here Enter)Body(Same x (set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Rx)).
- intros u v value At Ru Body;exact(Act commit u v value(or_intror eq_refl)At Body Ru).
Qed.
End Qz2e2d.

Module Qz2e2e.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzd4 Qz3 Qz1 Qz18 Qz2ac Qz3dc Qz12a1 Qz55 Qze1 Qz31e Qz81 Qz5.

Import Qz1ec8 Qz123d.
Local Opaque evaluate guest_table.
Local Example prologue_move_decl:
exists amount,FLOOKUP guest_table(strlit "move_ether")=
Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",amount)],
(function_body guestFn_move_ether,One)).
Proof. eexists;vm_compute;reflexivity. Qed.


Local Lemma successful_load_domain {F}(s:state 64 F)msg off value:
has_word s(strlit "msg")msg ->eval s(panLang.Load One(increment(strlit "msg")(n2w off)))=Some(ValWord value) ->
memaddrs s(msg+n2w off)%w.
Proof.
intros M E;cbn[eval]in E;rewrite(increment_eval _ _ _ _ M)in E;cbn[ValWord mem_load mem_load_f is_wf_shape]in E.
destruct(classical_dec _);[assumption|discriminate].
Qed.

Theorem returning_transfer_fields {F}(p x:state 64 F)q args body ls rt ev msg from dst:
mapped p ->reached prologue p q x ->calls_here q(strlit "move_ether")args ->
FLOOKUP(globals p)(strlit "ev")=Some(ValWord ev) ->memaddrs p(ev+n2w 112)%w ->gas_cell p ev 112=Word msg ->
gas_cell p msg 16=Word from ->gas_cell p msg 32=Word dst ->
entry_call x(strlit "move_ether")args body ls rt ->
body=function_body guestFn_move_ether /\has_word(set_locals ls(dec_clock x))(strlit "sender")from /\
has_word(set_locals ls(dec_clock x))(strlit "recipient")dst.
Proof.
intros M At Here Ev Dom Link Src Dst Enter.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(prologue_move_message p x q _ msg (proj1 M) At Here (prologue_loads_message _ _ _ Ev Dom Link))as Named.
pose proof(prologue_move_operands p x q args (proj1 M) At Here)as Eq;subst args.
destruct prologue_move_decl as(amount & Decl).
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 0%nat _ _ (proj1 Mx) Enter Decl eq_refl eq_refl)as(w & _ & S & _).
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 1%nat _ _ (proj1 Mx) Enter Decl eq_refl eq_refl)as(w' & _ & T & _).
assert(D:memaddrs p=memaddrs x)by(now rewrite(proj2 M),(proj2 Mx)).
destruct(prologue_transfer_addresses p x q _ body ls rt ev msg from dst M At Here Ev Dom Link
ltac:(rewrite D;exact(successful_load_domain x msg 16 w Named S)) Src
ltac:(rewrite D;exact(successful_load_domain x msg 32 w' Named T)) Dst Enter)as(B & _ & H).
exact(conj B H).
Qed.
End Qz2e2e.

Module Qz2e2f.
Import Qz5.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz2e0c Qz8b8 Qz897 Qz3de Qz450 Qz1e62 Qz1e61 Qz1e6e Qz1d2a Qz15bf Qz3 Qz1e Qz18 Qz81 Qze1 Qz2ac Qz159 Qz1620 Qz670 Qz8b7 Qzd65 Qzd62.
Open Scope N_scope.

Import SourceSemantics.
Import Qz1e14 Qz17ea Qz8d7 Qz5d5 Qz1631 Qz44f Qzf0d Qz957 Qz8e9 Qzcee Qzd14 Qze3 Qz31e Qz477 Qz1 Qz4f Qzd64.
Import panProps.

Import Qz17e9 Qz23 Qz1659.
Import finite_map.
Import string.
Import mlstring.
Import Qzd5d Qz1e60 Qz1e64 Qz673 Qz1e5d Qz3b5 Qzddd.
Import panLang.
Import Qz616 Qz1d47 Qz1d35 Qz1c6c Qz60c Qz479.
Import Qz1e63 Qz1e68 Qz1e5e Qzc08 Qzc06.
Local Opaque evaluate guest_table guestAst.
Lemma regular_rows_older {F}(s t:state 64 F)bs tx msg fence first owns h:
runtime_tables_owning s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->heap_ptr_at s h ->
commit_rows s tx fence ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n h ->memory t a=memory s a) ->
storage_before t tx fence /\creation_account_row t tx h.
Proof.
intros R Low Ptr (Storage & bound & Hb & Acct) Dom Byte Ts Keep.
pose proof R as(h0 & os & fs & ws & H & _ & _ & Bt & Tf & Fm & Mf & First & _).
unfold heap_ptr_at in Ptr,H,Hb;rewrite Ptr in H,Hb;injection H as <-;injection Hb as <-.
split.
- refine(carried_storage_before s t tx fence Storage Dom Ts _);intros;apply Keep;lia.
- exact(carried_account_at s t bs tx msg fence first owns h R Low ltac:(lia) Acct Dom Byte Keep).
Qed.

Lemma raise_account_row {F}(s:state 64 F)tx h top:
creation_account_row s tx h ->w2n h<=w2n top ->creation_account_row s tx top.
Proof.
intros(r & Slot & L & Wd & Wide & Live) Le;exists r;split;[exact Slot|split;[exact L|split;[exact Wd|split;[exact Wide|]]]].
exact(table_contents_frame s s h top _ _ _ (table_lanes r) _ Live Le Wd eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.

Lemma commit_rows_heap_frame {F}(s z:state 64 F)bs tx msg fence first owns h top:
runtime_tables_owning s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->
table_heap_frame s z h top ->commit_rows s tx fence ->commit_rows z tx fence.
Proof.
intros R Protect Frame Q.
destruct(regular_rows_older s z bs tx msg fence first owns h R Protect (table_heap_before _ _ _ _ Frame) Q
(table_memory_domain _ _ _ _ Frame)(table_byte_order _ _ _ _ Frame)(table_transaction_pointer _ _ _ _ Frame)
(fun a _ H=>table_older_words _ _ _ _ Frame a H))as(Storage0 & Acct).
split;[exact Storage0|exists top;split;[exact(table_heap_after _ _ _ _ Frame)|exact(raise_account_row z tx h top Acct (proj1(table_heap_span _ _ _ _ Frame)))] ].
Qed.

Theorem regular_account_read (body:prog 64) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch en mid val:
creation_read_root body ->invariant_check pure_statement(phrase_tree_check account_witness_site deployable_leaf 7)body=true ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let registered:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
wrapper_packet_origin start lower body en msg packet ->reached Qz1e.entry_call start body en ->
evaluate(body,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(exists key,has_word en(strlit "addr")key /\owned_query 20 owns key) ->
read_updates_at en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet) owns watch body ->
registered en ->commit_rows en tx fence ->
commit_rows mid tx fence /\registered mid /\forall a,watch a ->memory mid a=memory en a.
Proof.
intros Source Checked D start registered U P Nib Sponge Pl Root At Run Cut Room Before Sub Key Updates Init Storage.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Protect:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
refine(read_observed en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) owns watch Room (Sub _ _ (or_intror(conj eq_refl eq_refl))) Before
body Checked (fun s=>commit_rows s tx fence) mid val _ _ _ Me Run Cut Updates Init Storage).
- intros s z h top Reg Frame Q.
exact(commit_rows_heap_frame s z bs tx msg fence first owns h top (proj1 Reg) Protect Frame Q).
- intros site f args x child ls rt r z -> Visit Here Enter call Ev Flow Cut0 R (S & h & Ptr & A).
destruct(creation_read_setter_rows body en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns h Source Me Sub Key site args x child ls rt r z Visit Here Enter Ev Flow Cut0 R (conj S A))as(Sz & Az).
pose proof(proj1(proj1 Updates site _ args x child ls rt r z eq_refl Visit Here Enter Ev Flow Cut0 R))as Rz.
pose proof(proj1 Rz)as(top & _ & _ & _ & H & _).
split;[exact Sz|exists top;exact(conj H(account_row_at_heap z bs tx msg fence first owns h top (proj1 Rz) H Az))].
- intros child x z v Kind To Ev End Reg Q.
destruct(proj2 Updates child x z v Kind To Ev End Reg)as(Rz & _).
pose proof(proj1 Reg)as(h & os & fs & ws0 & Ptr & _ & Max & TxLo & _ & Fm & Ff & Fh & _ & Ts & _).
pose proof(proj1 Rz)as(h0 & os0 & fs0 & ws1 & Top & _ & _ & _ & _ & _ & _ & _ & _ & TsZ & _).
pose proof(reached_trans _ _ _ _ _ _ At To)as Visit.
destruct(wrapper_path_nibble input ctxt s0 k lower body en msg packet child x pl D Root To Nib)as(nib & Bound & Gap).
pose proof(path_code _ _ (proj1 M) _ _ Visit)as Code.
enough(Pair:storage_before z tx fence /\creation_account_row z tx h).
{ split;[exact(proj1 Pair)|exists h0;exact(conj Top(account_row_at_heap z bs tx msg fence first owns h h0 (proj1 Rz) Top(proj2 Pair)))]. }
refine(regular_rows_older x z bs tx msg fence first owns h (proj1 Reg) Protect Ptr Q (proj1(evaluate_invariants _ _ _ _ Ev))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Ev))))(eq_trans TsZ(eq_sym Ts)) _).
intros a L H;destruct Kind as[->| ->].
+ apply(witness_word_kept x z a v Code);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia) Bound);try assumption;lia.
+ apply(witness_word_kept_sr x z a v Code);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D Visit Ptr Max ltac:(lia) Bound);try assumption;lia.
Qed.
End Qz2e2f.

Module Qz2e30.
Import Qzd5d.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz8b8 Qz897 Qz3de Qz450 Qz1e62 Qz1e61 Qz1d2a Qz15bf Qz3 Qz1e Qz18 Qz81 Qze1 Qz2ac Qz159 Qz1620 Qz670 Qz8b7 Qzd65 Qzd62.
Open Scope N_scope.

Import SourceSemantics Parameters.
Import Qz1e14 Qz17ea Qz8d7 Qz5d5 Qz1631 Qz44f Qzf0d Qz957 Qz8e9 Qzcee Qzd14 Qze3 Qz31e Qz477 Qz1 Qz4f Qzd64.
Import panProps.

Import Qz17e9 Qz23 Qz1659.
Import finite_map.
Import string.
Import mlstring.
Import Qz1e60 Qz2e0d Qz673 Qz1e5d Qz3b5 Qzddd.
Import panLang.
Import Qz616 Qz1d47 Qz60c Qz1d35 Qz1c6c Qz55 Qz184 Qz479.
Local Abbreviation getter:=(function_body guestFn_get_account).
Import Qz2e0e Qz1e61.
Import Qz2e2f Qz1e6b Qz1e68 Qz2e0f Qz2e2d Qz2d29 Qz2e18 Qz1ec3 Qz1e69 Qz1eb8 Qz1e6f Qzd52 Qz8f2 Qzd4 Qz1843 Qzdef Qz5.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Opaque evaluate guest_table guestAst.
Theorem initialized_regular_transfer_cells input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word64->Prop) (high:word64->Prop) en t ret sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower move en msg packet ->reached Qz1e.entry_call start move en ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,base b len ->owns b len) ->(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->owned_query 20 owns sender ->owned_query 20 owns recipient ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
creation_journal_names en log ->creation_journal_bounds bs tx log bo arr floor ->
(forall a,high a ->scratchStart<=w2n a) ->
(forall u v value key,reached move en getter u ->wrapper_packet_origin start lower getter u msg packet ->
has_word u(strlit "addr")key ->owned_query 20 owns key ->reg u ->evaluate(getter,u)=(Some(panSem.Return value),v) ->lower<=clock v ->
forall a,high a ->memory v a=memory u a) ->
commit_rows en tx fence ->reg en ->evaluate(move,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->
reg t /\(commit_rows t tx fence /\forall a,high a ->memory t a=memory en a) /\forall a,watch a ->memory t a=memory en a.
Proof.
intros D start base reg U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Covered Sender Recipient QS QR Away Names Geo High ReadHigh InitialRows Init Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Globals:forall b u,reached move en b u ->forall key,List.In key transfer_table_bindings ->FLOOKUP(globals u)key=FLOOKUP(globals en)key).
{ intros b u At;exact(transfer_table_bindings_at_reached en u move b (or_intror(or_intror eq_refl))(proj1 Me)At). }
assert(J:forall b u,reached move en b u ->creation_journal_names u log).
{ intros b u At;destruct Names as(A & B);split;rewrite(Globals b u At);try assumption;cbn[transfer_table_bindings List.map List.In];tauto. }
assert(Protect:owns(n2w 88)(w2n bs+80-88))by(apply Sub;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
refine(registered_transfer_with_invariant en t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _ watch (fun s=>commit_rows s tx fence /\forall a,high a ->memory s a=memory en a) lower ret
ltac:(intros s z h top _ R Frame Upper (C & W);split;[exact(commit_rows_heap_frame s z bs tx msg fence first owns h top (proj1 R) Protect Frame C)|intros a A;exact(eq_trans(Upper a(High a A))(W a A))])
Me (conj InitialRows(fun _ _=>eq_refl)) Init (Sub _ _ (or_intror(conj eq_refl eq_refl))) Room (fun a W=>proj2(Range a W)) _ Run Cut).
intros b u v value [->| ->] At Body Time Reg (Rows & Held).
- assert(O:wrapper_packet_origin start lower getter u msg packet).
{ destruct Origin as(o & ls & ret0 & V & E & Ex & C & N & Hp & Earlier);exists o,ls,ret0.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier At))))))). }
assert(Key:exists key,has_word u(strlit "addr")key /\owned_query 20 owns key).
{ destruct(transfer_getter_address en u sender recipient (proj1 Me)At Sender Recipient)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key & Addr & Operand).
pose proof(registered_account_read_updates getter (or_introl eq_refl) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u v value key D U P Nib Sponge Bl Arr Floor O (reached_trans _ _ _ _ _ _ Root At) Body Time Room Range Sub Covered Addr Operand)as Updates.
destruct(regular_account_read getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u v value
(or_intror(or_introl eq_refl)) nonce_getter_checked D U P Nib Sponge Bl O (reached_trans _ _ _ _ _ _ Root At) Body Time Room
(fun a W=>proj2(Range a W)) Sub (ex_intro _ key(conj Addr Operand)) Updates Reg Rows)as(Next & End & W).
exact(conj End(conj(conj Next(fun a A=>eq_trans(ReadHigh u v value key At O Addr Operand Reg Body Time a A)(Held a A)))W)).
- assert(Key:exists key,has_word u(strlit "addr")key /\owned_query 20 owns key).
{ destruct(transfer_commit_reads_its_address en u sender recipient(proj1 Me)Sender Recipient At)as[A|A];[exists sender|exists recipient];auto. }
destruct Key as(key & Addr & Operand);destruct Geo as(BL & LB & BA & AT & AF);destruct(J _ u At)as(Ju & Cap).
set(keep:=fun a=>watch a \/high a).
assert(Below:w2n tx<=scratchStart).
{ pose proof(proj1 Reg)as(h & os & fs & ws0 & Ptr & _ & Max & Bt & Tf & Fm & Mf & End & _).
change(w2n h<=scratchStart)in Max;lia. }
destruct(registered_regular_commit_cells u v bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns keep key value
(path_mapped _ _ _ _ Me At) Addr Operand Sub Room
(fun a K=>match K with or_introl A=>or_intror(Covered a A)|or_intror A=>or_introl(High a A)end)
ltac:(intros a [W|A];[exact(Away a W)|pose proof(High a A);lia]) BL ltac:(lia) ltac:(lia) ltac:(lia) Ju Cap Reg Rows Body)as(Next & End & W).
exact(conj End(conj(conj Next(fun a A=>eq_trans(W a(or_intror A))(Held a A)))(fun a A=>W a(or_introl A)))).
Qed.
End Qz2e30.

Module Qz2e31.
Import Base.
Import words.
Import string.
Import Parameters.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz459 Qz2c5 Qz3 Qz318 Qz32a Qz31f Qz44b Qz44a Qz453 Qz18 Qz1da Qz454 Qz5d5 Qz5f7 Qz54 Qz55 Qze1 Qz31e Qz81 Qz327 Qz321 Qz330 Qz5 Qz1e Qz44d Qz63.

Open Scope N_scope.

Local Abbreviation start_body := (function_body guestFn_frame_start).
Local Definition startup_name (f:funname) := bool_decide(f=strlit "frame_start").
Local Definition startup_body_mark (p:prog 64) :=
match p with Dec k _ _ (Dec d _ _ (Seq(Call _ f _) _)) =>
bool_decide(k=strlit "err")&&bool_decide(d=strlit "done")&&bool_decide(f=strlit "frame_prologue")
| _=>false end.
Local Definition startup_call_mark p := discard_named(strlit "frame_start")p.
Definition child_start_tail_mark (p:prog 64) :=
match p with
| Seq a (panLang.Return(Const w))=>discard_named(strlit "frame_start")a && bool_decide(w=n2w 0)
| _=>false end.
Local Definition startup_tail_mark p := at_start_tail p || child_start_tail_mark p.

Local Example startup_origins_checked:
origins_checked startup_body_mark no_origin startup_name /\
origins_checked startup_call_mark startup_tail_mark no_origin /\
excludes_site(disallowed_parent startup_body_mark no_origin)(fun _=>true)Qz1e.entry_call=true /\
excludes_site(disallowed_parent startup_call_mark startup_tail_mark)(fun _=>true)Qz1e.entry_call=true /\
startup_body_mark Qz1e.entry_call=false /\startup_call_mark Qz1e.entry_call=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Definition invokes_startup (p:prog 64) :=
match p with Call _ f _ | DecCall _ _ f _ _ =>startup_name f |_=>false end.

Local Example only_startup_call:
List.forallb startup_call_mark(guest_sites invokes_startup Qz1e.entry_call)=true.
Proof. vm_compute;reflexivity. Qed.

Local Example startup_body_checked:startup_body_mark start_body=true.
Proof. reflexivity. Qed.

Local Lemma child_start_tail_exact p:
child_start_tail_mark p=true ->p=Qz2c5.start_frame_call.
Proof.
unfold child_start_tail_mark;intro Mark.
repeat match type of Mark with context[match ?q with _=>_ end]=>destruct q;try discriminate Mark end.
apply andb_true_iff in Mark as(Call & Zero).
apply discard_named_exact in Call;apply bool_decide_spec in Zero.
subst;reflexivity.
Qed.

Local Opaque guest_table evaluate.

Theorem frame_start_caller_tail {F}(start entry:state 64 F):
code start=guest_table ->reached Qz1e.entry_call start start_body entry ->
exists caller, state_frame entry=state_frame caller /\
(reached Qz1e.entry_call start process_launch_tail caller \/
reached Qz1e.entry_call start Qz2c5.start_frame_call caller).
Proof.
intros Code Visit.
destruct startup_origins_checked as((D0 & P0) & (D1 & P1) & E0 & E1 & Off0 & Off1).
destruct(reached_incoming _ _ _ D0 P0 _ _ _ _ Code E0 Off0 Visit
startup_body_checked)as(p & s & At & Edge & [Impossible|(f & args & ls & rt & Name & Call & Enter & ->)]);
[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
assert(Mark:invokes_startup p=true).
{ destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];reflexivity. }
pose proof(reached_selected invokes_startup _ _ _ _ Code At Mark)as Member.
pose proof(proj1(List.forallb_forall _ _)only_startup_call _ Member)as Exact.
apply discard_named_exact in Exact.
change(p=start_call)in Exact;subst p.
destruct(reached_incoming _ _ _ D1 P1 _ _ _ _ Code E1 Off1 At
eq_refl)as(parent & pre & Path & InTail & [Tail|(g & a & l & r & Bad & _)]);[|discriminate Bad].
unfold startup_tail_mark in Tail;apply orb_true_iff in Tail as[Root|Child].
- apply start_tail_exact in Root;subst parent.
exists s;split;[reflexivity|left].
change(child_run(Seq start_call driver_tail)pre start_call s)in InTail.
inversion InTail;subst;exact Path.
- apply child_start_tail_exact in Child;subst parent.
exists s;split;[reflexivity|right].
unfold Qz2c5.start_frame_call in InTail.
inversion InTail;subst;exact Path.
Qed.

Local Example startup_arena_observed:
forallb(excluded_entry startup_body_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry startup_body_mark init_only)(functions guestAst)=true /\
excludes_site startup_body_mark init_only first_initializer=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem reached_frame_start_arenas {F}(start entry:state 64 F) lower:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start start_body entry ->lower<=clock entry ->guest_arenas entry.
Proof.
intros Map Base Standalone Saved Visit Low.
destruct startup_arena_observed as(A & I & M).
exact(paired_source_arena startup_body_mark start entry start_body lower
A I eq_refl eq_refl M ltac:(intros tag;destruct tag;reflexivity) ltac:(intros;reflexivity)
Map Base Standalone Saved startup_body_checked Visit Low).
Qed.
End Qz2e31.

Module Qz2e32.
Import Base.
Import list.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz3 Qz17c Qz1218 Qz1210 Qze78 Qze1 Qz31e Qz81 Qze3 Qz5 Qz1010 Qz1e.

Open Scope N_scope.

Local Definition mentions mark p:=List.existsb mark(Qz1218.callees p).






Local Opaque guest_table.






Local Definition prologue_name:=strlit "frame_prologue".
Local Definition dispatch_name:=strlit "run_precompile".
Local Definition named (k f:funname):=bool_decide(f=k).
End Qz2e32.

Module Qz2e33.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import Qz88b Qz2e9 Qzf3 Qz2c5 Qz3 Qz17c Qz60f Qz450 Qzde Qz2e31 Qzfc Qz23 Qz31b Qz1210 Qz4fa Qz3b8 Qz18 Qz6b4 Qz1d3 Qz5d5 Qz309 Qz2e32 Qze1 Qz630 Qz31e Qz81 Qz54 Qz55 Qz88a Qze3 Qz327 Qz321 Qz5 Qz1e Qz1732 Qz173 Qz8f Qz17a Qz63 Qz30f Qze8e Qze83.

Open Scope N_scope.

Local Abbreviation child_body := (function_body guestFn_start_child).
Local Definition child_start_edges :=
[declaration_tail]++List.repeat seq_second 6++[binding_tail]++List.repeat seq_second 8.

Local Example child_start_route_checked:
unique_route child_start_edges child_start_tail_mark child_body Qz2c5.start_frame_call /\
spine_check child_start_edges child_start_tail_mark frame_start_mark child_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Definition child_preparation := before_mark frame_start_mark after_open.
Local Definition child_prep_callee(f:funname):=bool_decide(f=strlit "state_snapshot").

Local Definition order_keys:=List.map strlit["cur_cont";"frame_mem_ptr";"scratch_ptr"].

Local Example child_prep_keeps_order_keys:
List.forallb (fun k=>List.forallb(entry_ok k child_prep_callee)(functions guestAst) &&
keeps_key k child_prep_callee child_preparation) order_keys=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque evaluate guest_table.

Local Lemma child_setup_globals {F}(en caller:state 64 F):
code en=guest_table ->resume_path caller after_open en ->
forall key,List.In key order_keys ->FLOOKUP(globals caller)key=FLOOKUP(globals en)key.
Proof.
intros Code Path key Member.
destruct(before_mark_state _ _ _ _ _ Path)as(finish & Run & Same).
pose proof(proj1(List.forallb_forall _ _)child_prep_keeps_order_keys key Member)as C.
apply andb_true_iff in C as(Table & Kept).
rewrite <-(f_equal snd Same:globals finish=globals caller).
exact(run_keeps_key key child_prep_callee Table (child_preparation,en)Code Kept _ _ Run).
Qed.

Local Lemma reached_child_start_record_order {F}(start caller:state 64 F):
code start=guest_table ->
reached Qz1e.entry_call start Qz2c5.start_frame_call caller ->
ordered_record_globals(globals caller).
Proof.
intros Code At.
destruct child_start_route_checked as(Route & Stops).
destruct(recover_route _ _ _ _ _ _ Route Code At)as(en & Origin & Follow).
pose proof(path_code _ _ Code _ _ Origin)as Ce.
pose proof(lexical_prefix _ _ _ _ _ _ _ Route Stops Ce Follow)as Path.
change(resume_path caller (Dec(strlit "csnap")One(Const(n2w 0))
(Seq child_prelude child_after_prelude))en)in Path.
pose proof(word_path_decl frame_start_mark frame_start_leaf caller en (strlit "csnap")One(Const(n2w 0))
(Seq child_prelude child_after_prelude)(n2w 0)eq_refl eq_refl Path)as Enter.
destruct(follow_sequence frame_start_mark frame_start_leaf caller _ child_prelude child_after_prelude
eq_refl Enter)as(checked & Prefix & Rest).
destruct(follow_sequence frame_start_mark frame_start_leaf caller checked child_depth_check _
eq_refl Rest)as(guarded & Guard & Tail).
pose proof(skip_resume_path caller guarded _ Tail)as Before.
destruct(follow_sequence frame_start_mark frame_start_leaf caller guarded open_child_call after_open
eq_refl Before)as(setup & Open & After).
assert(Cguard:code guarded=guest_table).
{ rewrite(evaluate_code_invariant _ _ _ _ Guard),(evaluate_code_invariant _ _ _ _ Prefix);exact Ce. }
destruct(ordinary_call_exit _ _ guarded setup None Open Logic.I)
as(vs & body & ls & rt & value & out & Args & Lookup & Run & _ & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cguard frame_open_lookup Lookup)as ->.
pose proof(frame_open_record_order (set_locals ls(dec_clock guarded))out value Cguard Run)as(_ & rec & Current & Order).
set(z:=set_locals(locals guarded)out)in *.
assert(Cz:code z=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cguard).
pose proof(child_setup_globals z caller Cz After)as K.
exists rec;split.
- rewrite K;[exact Current|left;reflexivity].
- destruct Order as(fp & sp & Fp & Sp & Le).
exists fp,sp;split;[rewrite K;[exact Fp|right;left;reflexivity]|split].
+ rewrite K;[exact Sp|right;right;left;reflexivity].
+ exact Le.
Qed.







Local Transparent guest_table.
End Qz2e33.

Module Qz2e34.
Import Qz1277.
Import Qz31e Qz2ac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz18ba Qz18c0 Qz172e Qz18bd Qz3dc Qz1e Qze1 Qz81 Qz1010 Qz18b6 Qz32a Qz8b3 Qz17c Qze3 Qz123d Qz18 Qz3 Qz5 Qzde.
Open Scope N_scope.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).

Import Qz18ca Qz6e3 Qz1951 Qz190e Qz4f5 Qz82 Qz55 Qz101f Qz67 Qz54 Qz8f Qz1c6 Qz18d Qzc Qz10 Qz1318 Qz8b1 Qz172e Qz1952 Qz318 Qz3ae Qz3ad Qz319 Qz2db Qz5be Qz1269 Qz7c1 Qz3ab Qz18b5 Qz1953.
Local Definition tail_test(p:prog 64):=match p with Seq(Call _ f _) _=>bool_decide(f=strlit "log_append")|_=>false end.
Local Definition log_args:list(exp 64):=[Var Global(strlit "ev");Var Local(strlit "log")].
Local Definition log_site:prog 64:=Call(Some(None,None))(strlit "log_append")log_args.
Local Definition payload:=match emitter with DecCall _ _ _ _ (Seq _ q)=>q|_=>panLang.Skip end.
Local Definition test:=match emitter with DecCall _ _ _ _ (Seq p _)=>p|_=>panLang.Skip end.
Local Example tail_checked:returned_tail tail_test payload=Some(Seq log_site(panLang.Return(Const(n2w 0)))).
Proof. reflexivity. Qed.
Local Opaque evaluate guest_table.
Lemma emitter_return_append {F}(en t:state 64 F)rv:
mapped en ->evaluate(emitter,en)=(Some(panSem.Return rv),t) ->
memory t=memory en \/exists x body ls rt v z,reached emitter en log_site x /\
Qz81.entry_call x(strlit "log_append")log_args body ls rt /\
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) /\memory t=memory z.
Proof.
intros M Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ (reached_root emitter en) Run)
as(vs & b & ls & sh & w & z & last & Args & Look & _ & Reader & At & Tail & ->).
change(evaluate(Seq test payload,set_var(strlit "z")w(set_locals(locals en)z))=(Some(panSem.Return rv),last))in Tail.
change(lookup_code(code en)(strlit "u256_is_zero")vs=Some(b,(ls,sh)))in Look;rewrite(proj1 M)in Look.
pose proof(@arithmetic_functions_sound F 2 (strlit "u256_is_zero")eq_refl vs b ls sh Look (set_locals ls(dec_clock en)) z _ (proj1 M) Reader)as Read.
destruct(seq_some _ _ _ _ _ Tail)as[Zero|(u & Gate & Rest)].
- left;unfold test in Zero;cbn[function_body guestFn_emit_transfer_log body]in Zero.
rewrite evaluate_eqn in Zero;cbn[evaluate_body]in Zero.
lazymatch type of Zero with context[match eval ?s ?e with _=>_ end]=>destruct(eval s e)as[[[k]| |]|]eqn:Cond in Zero end;try discriminate Zero.
destruct(negb _)in Zero;rewrite evaluate_eqn in Zero;cbn[evaluate_body eval]in Zero;injection Zero as <- <- || discriminate Zero.
exact(f_equal(fun o=>fst o) Read).
- right;pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Gate))as Ru.
destruct(returned_tail_with_frame _ _ _ tail_checked _ en u last rv Ru Rest)as(x & fin & Rx & Split & Back).
destruct(returning_sequence log_site _ _ _ _ eq_refl Split)as(done_ & Call & End);apply return_zero_state in End;subst fin.
destruct(source_work_total statement_steps log_site x)as(cost & Work).
destruct(discard_returned_grade _ _ _ _ _ Call Work)as(lvs & lb & ll & lr & v & z' & _ & A & L & B & _ & -> & _).
assert(Tick:clock x<>0).
{ intro C;unfold log_site in Call;rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;rewrite A,L,C in Call;discriminate. }
exists x,lb,ll,lr,v,z';split;[exact(reached_child _ _ _ _ _ _ Rx(seq_left_run _ _ _))|].
split;[exists lvs;auto|split;[exact B|exact(f_equal memory Back)]].
Qed.

Import Qz4a Qzd4 Qz1 Qz159 Qz4f Qz3e4.
Local Example heap_checks:forallb(excluded_entry append_arena_observer writer_family)(functions guestAst)=true /\
check_marks [] emitter=true /\writes_other_heap emitter=true /\excludes_site mem_init_mark after_memory_init emitter=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example ev_check:keeps_key(strlit "ev")leaves_active emitter=true.
Proof. vm_compute;reflexivity. Qed.
Local Example append_decl:FLOOKUP guest_table(strlit "log_append")=
Some([(strlit "e",One);(strlit "log",One)],(function_body guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem initialized_transfer_log_vector input ctxt s0 k en t parent cursor hp rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached Qz1e.entry_call start emitter en ->frame_record parent ->active_child en parent ->
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->fresh_logs_above en parent cursor ->scratchStart<=w2n cursor ->
evaluate(emitter,en)=(Some(panSem.Return rv),t) ->scratch_log_vector_from t parent (w2n cursor+1).
Proof.
intros D start M Enter Fr Ev H Hi Fresh Lower Run.
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(emitter_return_append en t rv Me Run)as[Same|(x & b & ls & rt & v & z & At & E & Ex & Same)].
- exact(scratch_vector_same en t parent _ Same (fresh_scratch_log_vector en parent cursor Lower Fresh)).
- pose proof(path_code _ _ (proj1 Me) _ _ At)as Cx.
destruct(emitter_append_live input ctxt s0 k en x log_site log_args parent cursor D (proj1 M) Enter Fr Fresh Lower At (conj eq_refl eq_refl))
as(l & data & Lo & Bounds & End & Field & Data & Count & Cap).
destruct(heap_checks)as(Table & Marks & Pure & NoInit).
assert(NoReset:forall q y args,reached emitter en q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;pose proof(excluded_reach _ _ (proj1 permanent_sponge_checks) _ _ _ _ (proj1 Me) NoInit Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
destruct(runtime_heap_floor emitter en (w2n hp)(proj1 Me) NoReset append_arena_observer Table Marks Pure
(ex_intro _ hp(conj H(conj(N.le_refl _)Hi))) log_site x At eq_refl)as(h & Ptr & Bound).
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Me) ev_check At)) Ev)as Owner.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 0%nat _ _ Cx E append_decl eq_refl eq_refl)as(w & -> & Read & Name).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Read;rewrite Owner in Read;injection Read as <-.
destruct(checked_scalar_call_argument x _ _ _ _ _ _ _ _ 1%nat _ _ Cx E append_decl eq_refl eq_refl)as(entry & _ & _ & Log).
destruct(append_spare_scratch_vector (set_locals ls(dec_clock x)) z parent l data 0 4 h entry v
(path_mapped _ _ _ _ Me At) Fr Ptr (proj2 Bound) Field (conj Data(conj Count Cap)) ltac:(lia) ltac:(lia) Bounds End Name Log Ex)
as(_ & Scratch).
apply(scratch_vector_same z t parent _ Same);exact(scratch_vector_weaken z parent (w2n data) (w2n cursor+1) ltac:(lia) Scratch).
Qed.
End Qz2e34.

Module Qz2e35.
Import Qz17c.
Import Qz150a Qz8c Qz54 Qz173 Qz321 Qz4f Qzde Qz1c6.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz8b8 Qz897 Qz3de Qz450 Qz1e62 Qz1e61 Qz1d2a Qz15bf Qz3 Qz1e Qz18 Qz81 Qze1 Qz2ac Qz159 Qz1620 Qz670 Qz8b7 Qzd65 Qzd62.
Open Scope N_scope.

Import SourceSemantics.
Import Qz1e14 Qz17ea Qz8d7 Qz5d5 Qz1631 Qz44f Qzf0d Qz957 Qz8e9 Qzcee Qzd14 Qze3 Qz31e Qz477 Qz1 Qz4f Qzd64.
Import panProps.

Import Qz17e9 Qz23 Qz1659.
Import finite_map.
Import string.
Import mlstring.
Import Qz1e60 Qz2e0d Qz673 Qz1e5d Qz3b5 Qzddd.
Import panLang.
Import Qz616 Qz1d47 Qz60c Qz1d35 Qz1c6c Qz55 Qz184 Qz479.
Local Abbreviation getter:=(function_body guestFn_get_account).
Import Qz2e0e Qz1e61.
Import Qz2e0f Qz2e2d Qz2d29 Qz2e18 Qz1ec3 Qz1e69 Qz1eb8 Qz1e6f Qzd52 Qz8f2 Qzd4 Qz1843 Qzdef Qz5.
Local Abbreviation move:=(function_body guestFn_move_ether).
Local Abbreviation commit:=(function_body guestFn_modify_state_commit).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Import Qzd5d Qz12a1 Qze50 Qz15b0 Qz2e2e Qz2e30 Qz2e2f Qz1e68 Qz1952 Qz172e Qz18bd Qz1c70 Qz1c6d Qz1ec8 Qze89 Qz50 Qz473 Qz15c3 Qz2e02 Qzde Qz3dc Qz3e2 Qz1da Qz4a Qz2c2 Qz159 Qz3d2 Qz15c4 Qz123e Qz8b1 Qz18c0.
Import Qz1b0b Qz1b5b Qz2e20 Qz2e31 Qz2e33 Qz60f Qz172f Qz6b4 Qz1732.
Import Parameters.
Import Qz18ca Qz2e34.
Local Abbreviation emitter:=(function_body guestFn_emit_transfer_log).
Local Abbreviation startup:=(function_body guestFn_frame_start).
Local Opaque guest_table evaluate guestAst.
Local Example emitter_decl: FLOOKUP guest_table(strlit "emit_transfer_log")=
Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(emitter,One)).
Proof. vm_compute;reflexivity. Qed.
Local Example transfer_quiet:evm_quiet_fn(strlit "move_ether")=true /\evm_quiet_fn(strlit "emit_transfer_log")=true.
Proof. vm_compute;split;reflexivity. Qed.

Import Qz1fe2 Qz16da Qz1b60.

Theorem creation_start_from_transfer_inputs input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word64->Prop) s child:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower startup s msg packet ->reached Qz1e.entry_call start startup s ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
(exists dst,gas_cell s msg 32=Word dst /\owned_query 20 owns dst) ->
active_child s child ->frame_record child ->gas_cell s child 112=Word msg ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
creation_journal_bounds bs tx log bo arr floor ->
(forall en,reached startup s move en ->creation_journal_names en log) ->
(exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n(rec+n2w 103)%w /\w2n rec+104<=w2n child /\fresh_logs_above s child(rec+n2w 103)%w) ->
commit_rows s tx fence ->message_sender_region s bs tx msg fence first ->
creation_start_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns (fun w=>watch w \/w2n child<=w2n w) s lower.
Proof.
intros D start U P Nib Sponge Bl Arr Floor Origin Root Room Range Sub Covered (dst & Target & QD) Active Fr Link Away Geo Journal (rec & Cur & Low & Gap & FreshS) RowsStart (from & extra & FromS & FromQuery & GroupS)
p To Frame CutP RegP site f args x body ls rt r z Pick Here Visit Enter Run Flow Cut Reg.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root To)as Rp;pose proof(path_mapped _ _ _ _ M Rp)as Mp.
assert(Ap:active_child p child)by(change(active_child(state_frame p)child);now rewrite Frame).
assert(LinkP:gas_cell p child 112=Word msg)by(exact(eq_trans(f_equal(fun z=>gas_cell z child 112)Frame)Link)).
assert(Dp:memaddrs p(child+n2w 112)%w)by(exact(scalar_frame_access p child 112 Mp Fr ltac:(lia) eq_refl)).
set(decl:=Dec(strlit "msg")One(gas_load(strlit "ev")112)(Seq prologue_prefix prologue_dispatch):prog 64).
assert(Decl:reached prologue p decl p).
{ change(reached(Seq panLang.Skip decl)p decl p);eapply reached_child;[exact(reached_root _ _)|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Both:reached prologue p (Seq prologue_prefix prologue_dispatch)(prologue_entry p msg)).
{ eapply reached_child;[exact Decl|apply dec_run;[exact(prologue_loads_message p child msg Ap Dp LinkP)|reflexivity]]. }
assert(Pre:reached prologue p prologue_prefix(prologue_entry p msg))by(eapply reached_child;[exact Both|constructor]).
set(wide:=fun b len=>owns b len \/extra b len).
assert(Extra:runtime_tables_owning p bs tx msg fence first extra)by exact(runtime_tables_frame s p bs tx msg fence first extra Frame GroupS).
pose proof(combine_runtime_regions p bs tx msg fence first owns extra (proj1 RegP) Extra)as Group.
assert(QF:owned_query 20 wide from).
{ destruct FromQuery as(Fit & Words);split;[exact Fit|intros a W;destruct(Words a W)as(b & len & R & Cell);exists b,len;exact(conj(or_intror R)Cell)]. }
assert(From:gas_cell p msg 16=Word from)by(exact(eq_trans(f_equal(fun z=>gas_cell z msg 16)Frame)FromS)).
assert(Order:forall a:word64,w2n(rec+n2w 103)%w<w2n a ->scratch_order(w2n a)(globals p)).
{ intros a Later;rewrite(f_equal (@globals _ _) Frame:globals p=globals s).
destruct(frame_start_caller_tail start s(proj1 M)Root)as(caller & Same & Path).
assert(Ordered:ordered_record_globals(globals s)).
{ change(ordered_record_globals(globals(state_frame s)));rewrite Same;destruct Path as[R|Ch].
- exact(timed_prepared_scratch_cap start caller(proj1 M)R).
- exact(Qz2e33.reached_child_start_record_order start caller(proj1 M)Ch). }
destruct Ordered as(ptr & Name & fp & sp & Fp & Sp & RangeO);rewrite Cur in Name;injection Name as <-.
rewrite frame_slot_offset in Later by(pose proof(w2n_lt child);lia).
exists fp,sp;repeat split;try assumption;lia. }
assert(Move:forall site args x body ls rt r z,calls_here site(strlit "move_ether")args ->
reached prologue p site x ->Qz81.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->lower<=clock z ->
registered_heap z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
(forall w,w2n(rec+n2w 103)%w<w2n w ->memory z w=memory x w) /\forall w,watch w ->memory z w=memory x w).
{ clear site f args x body ls rt r z Pick Here Visit Enter Run Flow Cut Reg.
intros site args x body ls rt r z Here Caller Enter Run Flow Cut.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Caller Here Enter)as At.
pose proof(reached_trans _ _ _ _ _ _ To At)as Nested.
pose proof(path_code _ _ (proj1 Mp) _ _ Caller)as Cx.
set(en:=set_locals ls(dec_clock x)).
assert(Rows:commit_rows p tx fence)by(change(commit_rows(state_frame p)tx fence);now rewrite Frame).
assert(Dst:gas_cell p msg 32=Word dst)by(exact(eq_trans(f_equal(fun z=>gas_cell z msg 32)Frame)Target)).
destruct(returning_transfer_fields p x site args body ls rt child msg from dst Mp Caller Here Ap Dp LinkP From Dst Enter)as(-> & Sender & Recipient).
destruct(quiet_call_finishes_as_return x z _ _ _ _ _ r Cx (proj1 transfer_quiet) Enter Run Flow)as(value & ->).
assert(O:wrapper_packet_origin start lower move en msg packet).
{ destruct Origin as(o & ls0 & rt0 & V & E & Ex & Cl & N & Hp & Earlier);exists o,ls0,rt0.
exact(conj V(conj E(conj Ex(conj Cl(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Nested))))))). }
pose proof(Journal en Nested)as J.
pose proof Group as(h & old & fresh & warm & Ptr & Al & Max & _).
pose proof(prologue_move_memory p x site args (proj1 Mp) Caller Here)as Data.
pose proof(f_equal snd Data:globals en=globals p)as G.
assert(F:table_heap_frame p en h h).
{ constructor;[exact Ptr|unfold heap_ptr_at;now rewrite G|exact Al|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|
exact(eq_trans(proj2(path_mapped _ _ _ _ Mp At))(eq_sym(proj2 Mp)))|exact(reached_byte_order _ _ _ _ At)|].
intros a _;exact(f_equal(fun m=>m a)(f_equal fst Data:memory en=memory p)). }
assert(Full:registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet)).
{ refine(registered_table_heap_frame p en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Mp (conj Group(proj2 RegP))
(or_introl(Sub _ _ (or_intror(conj eq_refl eq_refl)))) Room F _ _);now rewrite G. }
assert(Protect:wide(n2w 88)(w2n bs+80-88))by(left;apply Sub;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
pose proof(commit_rows_heap_frame p en bs tx msg fence first wide h h Group Protect F Rows)as RowsEn.
assert(Down:forall st:state 64 HostMemory.HostMemory,
registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) ->
registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ intros st(Gr & Cat);split;[exact(runtime_table_restriction st bs tx msg fence first wide owns (fun b len O=>or_introl O) Gr)|exact Cat]. }
set(high:=fun w:word64=>w2n(rec+n2w 103)%w<w2n w).
enough(B:registered_heap z bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\
(commit_rows z tx fence /\forall w,high w ->memory z w=memory en w) /\forall a,watch a ->memory z a=memory en a)
by(destruct B as(Rz & (_ & Hi) & Wa);exact(conj(Down z Rz)(conj Hi Wa))).
refine(initialized_regular_transfer_cells input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide watch high en z value from dst D U P Nib Sponge Bl Arr Floor O (reached_trans _ _ _ _ _ _ Root Nested) Room Range
(fun b len B=>or_introl(Sub b len B)) _ Sender Recipient QF _ Away J Geo ltac:(unfold high;intros;lia) _ RowsEn Full Run Cut).
+ intros a W;destruct(Covered a W)as(b & len & R & Fit);exists b,len;exact(conj(or_introl R)Fit).
+ destruct QD as(Fit & Words);split;[exact Fit|intros a W;destruct(Words a W)as(b & len & R & Cell);exists b,len;exact(conj(or_introl R)Cell)].
+ intros u v val key Read Ou Addr Operand Ru Body Time a Later.
exact(creation_transfer_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide p u v val key a D U P Nib Sponge Bl Arr Floor Ou Rp
(reached_trans _ _ _ _ _ _ At Read)(Order a Later) ltac:(unfold high in Later;lia) Body Time Room (fun b len B=>or_introl(Sub b len B)) Addr Operand Ru). }
pose proof(reached_trans _ _ _ _ _ _ Pre Visit)as Caller;pose proof(entry_reached _ _ _ _ _ _ _ _ _ Caller Here Enter)as At.
pose proof(reached_trans _ _ _ _ _ _ To At)as Nested.
pose proof(path_code _ _ (proj1 Mp) _ _ Caller)as Cx.
set(en:=set_locals ls(dec_clock x)).
assert(Re:registered_heap en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)).
{ exact(registered_message_frame x en bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns eq_refl Reg). }
unfold creation_transfer_call in Pick;apply orb_true_iff in Pick as[Transfer|Emit].
- apply bool_decide_spec in Transfer;subst f;destruct(Move site args x body ls rt r z Here Caller Enter Run Flow Cut)as(Rz & Above & W);split.
+ split;[exact Rz|intros w [Old|High];[exact(W w Old)|apply Above;rewrite frame_slot_offset by(pose proof(w2n_lt child);lia);lia]].
+ intros owner actual A Name;rewrite (f_equal (@globals _ _) Frame:globals p=globals s),Cur in Name;injection Name as <-.
replace (w2n rec+104) with (w2n(rec+n2w 103)%w+1) by(rewrite frame_slot_offset by(pose proof(w2n_lt child);lia);lia).
unfold active_child in Ap,A;rewrite Ap in A;injection A as <-.
apply(fresh_scratch_log_vector z child (rec+n2w 103)%w Low).
apply(fresh_log_fields_memory_frame p z child (rec+n2w 103)%w Fr).
* change(fresh_logs_above(state_frame p)child(rec+n2w 103)%w);now rewrite Frame.
* intros w Later;rewrite(Above w Later);exact(f_equal(fun m=>m w)(f_equal fst(prologue_move_memory p x site args (proj1 Mp) Caller Here))).
- apply bool_decide_spec in Emit;subst f.
destruct(quiet_call_finishes_as_return x z _ _ _ _ _ r Cx (proj2 transfer_quiet) Enter Run Flow)as(value & ->).
pose proof Enter as(vs & _ & L & _);pose proof(mapped_body x _ _ _ _ _ _ _ _ Cx emitter_decl L)as ->.
set(floorA:=(rec+n2w 103)%w).
assert(Fresh:fresh_logs_above p child floorA)by(change(fresh_logs_above(state_frame p)child floorA);now rewrite Frame).
assert(AtEmitter:forall q u actual,reached prologue p q u ->calls_here q(strlit "emit_transfer_log")actual ->
fresh_logs_above u child floorA).
{ intros q u actual Path H;apply(fresh_log_fields_memory_frame p u child floorA Fr Fresh);intros w Later.
refine(returning_prologue_prefix_cell input ctxt s0 k p u q w lower D Rp CutP _ Path(ex_intro _ actual H)).
intros site0 st moveArgs b ls0 sh o t Path0 H0 E Ex Good Time;exact(proj1(proj2(Move site0 moveArgs st b ls0 sh o t H0 Path0 E Ex Good Time))w Later). }
pose proof(initialized_emitter_log input ctxt s0 k p en z child floorA bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _ watch value D Rp At Ap Fr (AtEmitter site x args Caller Here) Low Re (Sub _ _ (or_intror(conj eq_refl eq_refl))) Room (fun a W=>proj2(Range a W)) Run)as(Rz & W).
split.
+ split;[exact Rz|intros w [Old|High];[exact(W w Old)|]].
exact(creation_emitter_record input ctxt s0 k p site x args _ ls rt child floorA w D (proj1 M) Rp Ap Fr Low High AtEmitter Caller Here Enter _ z Run Logic.I).
+ intros owner actual A Name;rewrite (f_equal (@globals _ _) Frame:globals p=globals s),Cur in Name;injection Name as <-.
replace (w2n rec+104) with (w2n(rec+n2w 103)%w+1) by(rewrite frame_slot_offset by(pose proof(w2n_lt child);lia);lia).
unfold active_child in Ap,A;rewrite Ap in A;injection A as <-.
destruct(proj1 Re)as(h & os & fs & warm & Ptr & _ & Max & _).
refine(initialized_transfer_log_vector input ctxt s0 k en z child floorA h value D M
(reached_trans _ _ _ _ _ _ Rp At) Fr _ Ptr Max (AtEmitter site x args Caller Here) Low Run).
exact(eq_trans(proj2(reached_keeps_key _ _ (proj1 Qz8b3.closed_active_frame) _ _ _ _ (proj1 Mp)
(proj1 Qz8b3.prologue_keeps_active) At)) Ap).
Qed.
End Qz2e35.

Module Qz2e36.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qze99 Qzf0d Qz16af Qz170b Qz170d Qzc08 Qz670 Qzddd Qz159 Qzc09 Qzc0c Qz16ac Qz111f Qz116d Qz114a Qz114b Qz15c5 Qze98 Qz2ac Qz4a Qz18 Qz1e Qz1 Qze97 Qzd60 Qz184 Qz4f Qzc06 Qz1395 Qz114d Qz107e Qzd4 Qzed2 Qzd65 Qz6a8 Qzd5d Qz8c5 Qzd5b Qz6aa Qz6a5 Qz6a4 Qz378 Qz118d Qz1180.
Open Scope N_scope.

Theorem runtime_message_field_frame {F}(s t:state 64 F)bs tx msg fence first owns hp top offset:
offset<=168 ->offset<>152 ->offset<>160 ->
runtime_tables_owning s bs tx msg fence first owns ->owns fence (w2n first-w2n fence) ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
(forall k,k=strlit "bs" \/k=strlit "ts" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->a<>(msg+n2w offset)%w ->memory t a=memory s a) ->
runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros OffBound NotAA NotAK Tables Region H Stop Al Span G Dom Byte Keep.
destruct Tables as(h & old & fresh & ws0 & Ptr & A & Max & Bl & Tr & Fence & Msg & Top & Bs & Ts & Block & Tx & Warm & Gr & ND & Fits).
unfold heap_ptr_at in Ptr;unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
assert(Off:w2n(msg+n2w offset)%w=w2n msg+offset)by(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Away:forall b k a,segment_apart b k msg 176 ->contained_word b k a ->a<>(msg+n2w offset)%w).
{ intros b k a S [L U] E;apply(f_equal w2n)in E;rewrite Off in E;destruct S;lia. }
assert(RowWords:forall r,List.In r((old++fresh)++ws0) ->forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a).
{ intros r I b k a Seg C;destruct(proj1 Gr r I)as((Base & W & Wide & Live) & Avoid).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b k Seg)as(Low & Len & Hi).
specialize(Avoid _ _ _ _ Region Seg);apply Keep;[destruct C;lia|apply(Away b k a);[destruct Avoid;unfold segment_apart;lia|exact C]]. }
assert(Before:forall a,w2n a+8<=w2n msg ->memory t a=memory s a).
{ intros a End;apply Keep;[lia|intros E;apply(f_equal w2n)in E;lia]. }
assert(Bt:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Before;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tt:List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Before;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Wt:List.Forall2(represents_block_row t msg)message_access_rows ws0).
{ assert(Move:forall row item,List.In row message_access_rows ->represents_block_row s msg row item ->represents_block_row t msg row item).
{ intros row item [<-|[<-|[]]] ((D & Word) & Len & Str);split;try exact(conj Len Str);split;try(now rewrite Dom);unfold gas_cell;rewrite Keep;try exact Word.
all:cbn[record_offset];try(rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia);intros E;apply(f_equal w2n)in E;rewrite Off,frame_slot_offset in E by(pose proof(w2n_lt hp);lia);lia. }
clear -Warm Move;induction Warm as[|row item more tail R Rs IH];[constructor|constructor;[apply Move;[now left|exact R]|apply IH;intros;apply Move;[now right|assumption]]]. }
assert(Gt:reusable_instance_group t top owns((old++fresh)++ws0)).
{ apply(runtime_group_data_frame s t hp top _ _ Gr (proj1 Span) Dom Byte);intros r b k a I;exact(RowWords r I b k a). }
exists top,old,fresh,ws0;do 15(split;[shelve|]);intros b k O;specialize(Fits b k O);lia.
Unshelve. all:try assumption;try lia;rewrite G by tauto;assumption.
Qed.
End Qz2e36.

Module Qz2e37.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz18 Qz1 Qzde Qz4a Qzd4 Qz8b0 Qz899 Qz8b1 Qzf3e Qz173 Qz8c Qz51 Qz50 Qz378 Qz1c6 Qz8f Qz8b2 Qz81 Qze1 Qz64e.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Parameters.
Import Qzf40 Qze26 Qzd66 Qz4f Qz159 Qz2ac Qzde9 Qz2b5 Qz3c9.
Import Qz13cc Qz13ce Qz170f Qze45 Qz36d Qze03 Qzf41 Qzf3f ProtectedGlobal Qz17c Qz2e36 Qz15bf Qz15bc Qz5d5 Qz1e Qze3 Qz54 Qzddd.
Lemma cleanup_reservoir_word {F}(s t:state 64 F)child msg bank err rv a:
mapped s ->frame_record child ->active_child s child ->has_word s(strlit "msg")msg ->has_word s(strlit "prep_reservoir")bank ->has_word s(strlit "perr")err ->
w2n a<scratchStart ->(a=(msg+n2w 48)%w ->memory s a=Word bank) ->evaluate(cleanup_stores,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Fr Ev Msg Bank Err Low Same Run.
change(evaluate(Seq(Store(increment(strlit "msg")(n2w 48))(Var Local(strlit "prep_reservoir")))
(Seq(Store(gas_addr(strlit "ev")200)(Const(n2w 0)))(Seq refill_call(Seq halt_call restore_parent))),s)=
(Some(panSem.Return rv),t))in Run.
lazymatch type of Run with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t rv eq_refl Run)as(u & First & Next)end.
lazymatch type of Next with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t rv eq_refl Next)as(y & Second & Rest)end.
lazymatch type of Rest with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t rv eq_refl Rest)as(z & Refill & End)end.
lazymatch type of End with evaluate(Seq ?a ?b,?st)=_=>destruct(returning_sequence a b st t rv eq_refl End)as(last & Halt & Restore)end.
destruct(store_keeps_bindings _ _ _ _ First)as(Lu & Gu),(store_keeps_bindings _ _ _ _ Second)as(Ly & Gy).
assert(Eu:active_child u child)by(unfold active_child;rewrite Gu;exact Ev).
assert(Ey:active_child y child)by(unfold active_child;rewrite Gy;exact Eu).
destruct(stored_word _ _ _ _ _ _ (increment_eval s _ msg (n2w 48) Msg) (Bank:eval s(Var Local(strlit "prep_reservoir"))=Some(ValWord bank)) First)as(_ & Written & Wu).
destruct(stored_word _ _ _ _ _ _ (gas_address_eval u _ child 200 Eu) (eq_refl:eval u(Const(n2w 0))=Some(ValWord(n2w 0))) Second)as(_ & _ & Wy).
pose proof(mapped_preserved _ _ _ _ First M)as Mu;pose proof(mapped_preserved _ _ _ _ Second Mu)as My.
destruct(refill_call_heap_word y z child a My Fr Ey Low Refill)as(Lz & Ez & Wz).
assert(Er:has_word z(strlit "perr")err)by(unfold has_word;rewrite Lz,Ly,Lu;exact Err).
pose proof(halt_call_heap_word z last child err a (mapped_preserved _ _ _ _ Refill My) Fr Ez Er Low Halt)as H.
rewrite(checked_normal_effect_body restore_parent last a (proj1(mapped_preserved _ _ _ _ Halt(mapped_preserved _ _ _ _ Refill My)))
(fun _=>false)(fun _ _=>false)(fun _=>false) ltac:(intros f vs b ls rt Bad;discriminate Bad)
ltac:(intros p Bad;discriminate Bad) ltac:(intros x e Bad;discriminate Bad) restore_parent eq_refl _ _ _ (reached_root _ _) Restore Logic.I).
rewrite H,Wz,Wy by(apply(heap_away_child child a Fr Low);lia).
destruct(classic(a=(msg+n2w 48)%w))as[->|Diff];[rewrite Written;now rewrite Same|apply Wu;exact Diff].
Qed.

Theorem matched_reservoir_handler {F}(start h t:state 64 F) lower child msg bank rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start(lower+1) ->
saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start prep_handler h ->lower<=clock h ->
frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
has_word h(strlit "prep_reservoir")bank ->gas_cell h msg 48=Word bank ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->
(forall k,List.In k registered_handler_keys ->FLOOKUP(globals t)k=FLOOKUP(globals h)k) /\
forall a,w2n a<scratchStart ->memory t a=memory h a.
Proof.
intros M B U P At Time Fr Ev Msg Snap Bank Cell Run.
split;[exact(proj1(matched_handler_footprint start h t lower child msg rv registered_handler_keys registered_handler_keys_checked M B U P At Time Fr Ev Msg Snap Run))|].
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(returning_handler_error_word h t _ Run)as(err & Err).
destruct(returning_handler_cleanup h t _ Run)as(Site & End);rewrite(proj2 cleanup_order)in End.
destruct(returning_sequence journal_call cleanup_stores h t _ eq_refl End)as(u & Call & Rest).
destruct(unchanged_journal_call h u (proj1 Mh) Snap Call)as(Frame & Names).
pose proof(f_equal (@memory _ _) Frame:memory u=memory h)as Mem.
intros a Low;rewrite <-Mem;apply(cleanup_reservoir_word u t child msg bank err rv a (mapped_preserved _ _ _ _ Call Mh) Fr).
- change(active_child(state_frame u)child);now rewrite Frame.
- unfold has_word;now rewrite Names.
- unfold has_word;now rewrite Names.
- unfold has_word;now rewrite Names.
- exact Low.
- intros ->;now rewrite Mem.
- exact Rest.
Qed.

Import Qzf0d Qzd65 Qz107e.
Theorem registered_reservoir_handler {F}(start h t:state 64 F) lower child msg bank rv bs pl rows n bo arr tx log buf ws dir floor fence first owns packet bytes:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start(lower+1) ->
saved_pair_words Qz1e.entry_call start(lower+1) ->
reached Qz1e.entry_call start prep_handler h ->lower<=clock h ->
frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
has_word h(strlit "prep_reservoir")bank ->gas_cell h msg 48=Word bank ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->
owns packet bytes ->w2n msg+176<=w2n packet ->
registered_heap h bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
registered_heap t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes /\
forall a,w2n a+8<=w2n packet ->memory t a=memory h a.
Proof.
intros M B U P At Time Fr Ev Msg Snap Bank Cell Run O Room Reg.
destruct(matched_reservoir_handler start h t lower child msg bank rv M B U P At Time Fr Ev Msg Snap Bank Cell Run)as(Keys & Words).
pose proof(proj1 Reg)as(hp & os & fs & ws0 & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(Fits _ _ O)as Bound.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Heap:table_heap_frame h t hp hp).
{ constructor;[exact Ptr|unfold heap_ptr_at;rewrite Keys by(now left);exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros a End;apply Words;change(w2n hp<=scratchStart)in Max;lia. }
split;[apply(registered_table_heap_frame h t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp (path_mapped _ _ _ _ M At) Reg O Room Heap);apply Keys;cbn;tauto|].
intros a End;apply Words;change(w2n hp<=scratchStart)in Max;lia.
Qed.
End Qz2e37.

Module Qz2e38.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import Qz1e Qz81 Qze1 Qz18 Qz31e Qz8c Qz2ac Qz3 Qz5 Qz8f Qze89 Qz473 Qz477 Qz890.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz873 Qz1d2f Qzcde Qzcdf Qz8c3 Qz32b Qz330 Qz6fb Qzdee Qze3 Qz1 Qz173 Qz17c ProtectedGlobal Qz2b5 Qz150.
Import Qz44a Qz323 Qzef Qzd77 Qz382 Qz149 Qz1d30 Qz621 Qzdc8 Qzdc7 Qz8da Qzcc6 Qz61b Qz318 Qz620 Qz42 Qz4f9 Qz4a Qz51 Qzd4 Qz60e Qzdc6 Qz8b1.
Import Qz1d31.
Import Qz184 Qz54 Qz1236 Qze01.
Local Example create_arm_exits: never_normal create_arm=true.
Proof. vm_compute;reflexivity. Qed.

Theorem finished_creation_preparation {F} raised root(start en t:state 64 F) child msg ret:
reached root start dispatch_body en ->
FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->leaf_table_slot en child 112 msg ->
gas_cell en msg 24=Word(n2w 0) ->
evaluate(dispatch_body,en)=(preparation_outcome raised ret,t) ->
exists s last,reached root start create_arm s /\has_word s(strlit "msg")msg /\
state_frame s=state_frame en /\state_frame t=state_frame last /\
evaluate(create_arm,s)=(preparation_outcome raised ret,last).
Proof.
intros At Ev (Dom & Link) Zero Run.
rewrite dispatch_reads_message in At,Run.
destruct(finished_decl raised _ _ _ _ _ _ _ Run)as(v & last & Read & Tail & Exit).
rewrite(frame_slot_read en child 112 msg Ev Dom Link)in Read;injection Read as <-.
set(s:=set_var(strlit "msg")(ValWord msg)en)in *.
assert(M:has_word s(strlit "msg")msg)by(unfold s;apply bind_same).
assert(R:reached root start dispatch_tail s).
{ eapply reached_child;[exact At|apply dec_run;[exact(frame_slot_read en child 112 msg Ev Dom Link)|reflexivity]]. }
rewrite recipient_prefix in Tail,R.
assert(One:forall w,eval s route_guard=Some(ValWord w) ->w=n2w 1).
{ intros w G;change(eval s(Cmp Equal message_target_load(panLang.Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s message_target_load)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(frame_operand_cell s _ 24 v V)as(m & Ptr & T);unfold has_word in Ptr,M;rewrite M in Ptr;injection Ptr as <-.
change(gas_cell en msg 24=Word v)in T;rewrite Zero in T;injection T as <-.
change(Some(ValWord(n2w 1))=Some(ValWord w))in G;now injection G. }
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval s route_guard)as[[[w]| |]|]eqn:G;try (destruct raised;discriminate Tail).
specialize(One w eq_refl);subst w.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Tail.
exists s,last;split.
- eapply reached_child;[eapply reached_child;[exact R|apply seq_left_run]|].
exact(branch_run route_guard create_arm panLang.Skip s (n2w 1) G).
- split;[exact M|split;[reflexivity|split;[subst t;reflexivity|]]].
destruct(evaluate(create_arm,s))as[[res|]z]eqn:E.
+ now inversion Tail.
+ exact(False_rect _(never_normal_sound _ create_arm_exits _ _ E)).
Qed.

Import Qze05 Qz2ef.
Import extra.
Definition after_creation_read:=match create_arm with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Local Example read_binding:create_arm=DecCall(strlit "pre") One(strlit "get_pre_state_account")[recipient_load]after_creation_read.
Proof. reflexivity. Qed.
Local Example pre_lookup:FLOOKUP guest_table(strlit "get_pre_state_account")=Some([(strlit "addr",One)],(function_body guestFn_get_pre_state_account,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque create_arm after_creation_read function_body.
Theorem finished_creation_read {F} raised root(start s t:state 64 F) msg key ret:
reached root start create_arm s ->code s=guest_table ->has_word s(strlit "msg")msg ->
gas_cell s msg 32=Word key ->evaluate(create_arm,s)=(preparation_outcome raised ret,t) ->
exists en fin v post last,reached root start (function_body guestFn_get_pre_state_account) en /\
has_word en(strlit "addr")key /\state_frame en=state_frame s /\
evaluate(function_body guestFn_get_pre_state_account,en)=(Some(panSem.Return v),fin) /\
reached root start after_creation_read post /\state_frame post=state_frame fin /\
evaluate(after_creation_read,post)=(preparation_outcome raised ret,last) /\state_frame t=state_frame last.
Proof.
rewrite read_binding;intros At C M K Run.
destruct(finished_bind_to_frame raised _ _ _ _ _ _ _ _ _ _ C (no_dispatch_nonfee_error (strlit "get_pre_state_account") eq_refl) At Run)
as(vs & b & ls & rt & v & fin & last & Args & Lookup & In & Read & Post & Tail & Exit).
rewrite C in Lookup;destruct(unary_entry_value _ _ _ _ _ _ _ _ pre_lookup Lookup)as(w & -> & Addr & ->).
change(match eval s recipient_load with Some a=>Some [a]|None=>None end=Some[ValWord w])in Args.
destruct(eval s recipient_load)as[a|]eqn:E;[injection Args as ->|discriminate].
destruct(frame_operand_cell s _ 32 w E)as(m & L & Cell).
unfold has_word in M,L;rewrite M in L;injection L as <-;rewrite K in Cell;injection Cell as <-.
do 5 eexists;split;[exact In|split;[exact Addr|split;[reflexivity|split;[exact Read|split;[exact Post|split;[reflexivity|split;[exact Tail|exact Exit]]]]]]].
Qed.
End Qz2e38.

Module Qz2e39.
Import Qzd4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz8b1 Qz4a Qzde Qz4f Qzddd Qz159 Qz81 Qz18 Qz1e Qz5 Qz3 Qz17b Qzcf7 Qzaa2 Qz1d34.
Import Qz201f Qz2022 Qz1e84 Qz1c6c Qz479 Qz55 Qz4f5 Qz473 Qz2023 Qz2ac Qze3 Qz2c8 Qz477 Qz496 ProtectedGlobal Qz36e Qz2b5 Qz150a.
Open Scope N_scope.
Local Abbreviation body:=(function_body guestFn_create_finish).
Import Qz201c Qz1 Qz60c Qz31e.
Import extra.
Local Opaque evaluate guest_table.
Import Qz2e38 Qze01 Qze05.
Import Qz2025.
Section Caught.
Context {F:Type}(P:state 64 F->Prop)(child:word 64).
Hypothesis Fr:frame_record child.
Hypothesis Move:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,heap_ptr_at x hp /\aligned 3 hp /\w2n hp<=w2n heap_limit.
Hypothesis Transfer:forall x y hp,mapped x ->table_heap_frame x y hp hp ->
FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals x)(strlit "bal_accounts") ->
FLOOKUP(globals y)(strlit "bal_idx_accts")=FLOOKUP(globals x)(strlit "bal_idx_accts") ->(forall a,outside_fee_words child a ->memory y a=memory x a) ->P x ->P y.
Let live(x:state 64 F):=P x /\active_child x child.

Definition creation_fee_tail:=match after_creation_read with DecCall _ _ _ _ tail=>tail|_=>panLang.Skip end.
Local Example emptiness_binding:after_creation_read=DecCall(strlit "e") One(strlit "acct_is_empty")[Var Local(strlit "pre")]creation_fee_tail.
Proof. reflexivity. Qed.

Local Example fee_tail_checked:invariant_check(arithmetic_read_only(arithmetic_reader 5)) fee_entry creation_fee_tail=true.
Proof. vm_compute;reflexivity. Qed.
Theorem creation_after_read raised (s t:state 64 F) ret:
mapped s ->live s ->evaluate(after_creation_read,s)=(preparation_outcome raised ret,t) ->P t.
Proof.
rewrite emptiness_binding;intros M (Ps & Ev) E.
destruct(finished_bind_to_frame raised _ _ _ _ _ _ _ _ _ _ (proj1 M)
(no_dispatch_nonfee_error(strlit "acct_is_empty")eq_refl) (reached_root _ _) E)
as(vs & b & ls & rt & v & fin & last & Args & Lookup & In & Read & Post & Tail & Exit).
rewrite(proj1 M)in Lookup.
pose proof(arithmetic_reader_sound 5 (strlit "acct_is_empty") eq_refl _ _ _ _ Lookup (set_locals ls(dec_clock s)) _ _ (proj1 M) Read)as Same.
destruct(evaluate_invariants _ _ _ _ Read)as(D & _ & Bt & _).
assert(Flow:launch_flow(preparation_outcome raised ret))by(destruct raised;[reflexivity|exact I]).
lazymatch type of Tail with evaluate(_,?post)=_=>set(u:=post)in * end.
assert(U:mapped u)by exact(mapped_preserved _ _ _ _ Read M).
assert(L:live u).
{ split;[apply(Move s u M Same D Bt Ps)|unfold active_child;rewrite(f_equal snd Same:globals u=globals s);exact Ev]. }
destruct(placed_fee_phrase_cells P child Fr Move Heap Transfer _ fee_tail_checked u _ last U L Tail Flow)as(Pl & _).
assert(Ml:mapped last)by exact(mapped_preserved _ _ _ _ Tail U).
apply(Move last t Ml);[exact(f_equal (@memory_globals F)Exit)|exact(f_equal (@memaddrs 64 F)Exit)|exact(f_equal (@be 64 F)Exit)|exact Pl].
Qed.

Import Qz184 Qz54 Qz621 Qzd4 Qz36d.
Local Example pre_read_active:call_global_check(strlit "ev")(enabled(checked_keys(strlit "ev")))(function_body guestFn_get_pre_state_account)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem creation_dispatch_frame raised(s t:state 64 F) msg key ret:
mapped s ->active_child s child ->leaf_table_slot s child 112 msg ->
gas_cell s msg 24=Word(n2w 0) ->gas_cell s msg 32=Word key ->
evaluate(dispatch_body,s)=(preparation_outcome raised ret,t) ->P s ->
(forall en fin v,reached dispatch_body s (function_body guestFn_get_pre_state_account) en ->
has_word en(strlit "addr")key ->evaluate(function_body guestFn_get_pre_state_account,en)=(Some(panSem.Return v),fin) ->P en ->P fin) ->P t.
Proof.
intros M Ev Link Zero Key Run Ps Read.
assert(Frame:forall u v:state 64 F,mapped u ->state_frame v=state_frame u ->P u ->P v).
{ intros u v Mu E;exact(Move u v Mu (f_equal (@memory_globals F)E)(f_equal (@memaddrs 64 F)E)(f_equal (@be 64 F)E)). }
destruct(finished_creation_preparation raised _ _ s t child msg ret (reached_root _ _) Ev Link Zero Run)
as(arm & end1 & To & Name & Fa & Fend & Body).
pose proof(path_mapped _ _ _ _ M To)as Ma.
assert(Ka:gas_cell arm msg 32=Word key)by(exact(eq_trans(f_equal(fun x=>gas_cell x msg 32)Fa)Key)).
destruct(finished_creation_read raised _ _ arm end1 msg key ret To (proj1 Ma) Name Ka Body)
as(en & fin & v & post & last & At & Addr & EnFrame & Ex & Post & Pf & Tail & Last).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(mapped_preserved _ _ _ _ Ex Me)as Mf.
pose proof(path_mapped _ _ _ _ M Post)as Mp;pose proof(mapped_preserved _ _ _ _ Tail Mp)as Ml.
assert(Active:active_child post child).
{ unfold active_child in *.
etransitivity;[exact(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))Pf)|].
etransitivity;[exact(full_globals_sound _ _ (@checked_keys_sound F _) _ pre_read_active en fin _ (proj1 Me) Ex)|].
exact(eq_trans(f_equal(fun x=>FLOOKUP(globals x)(strlit "ev"))(eq_trans EnFrame Fa)) Ev). }
assert(Ppost:P post)by(exact(Frame fin post Mf Pf (Read en fin v At Addr Ex (Frame s en M (eq_trans EnFrame Fa)Ps)))).
exact(Frame last t Ml (eq_trans Fend Last)(creation_after_read raised post last ret Mp (conj Ppost Active)Tail)).
Qed.
End Caught.
End Qz2e39.

Module Qz2e3a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz8b1 Qz477 Qz1e84 Qz201d Qz2024 Qz2025 Qz2e0b Qz2022 Qzd4 Qz1 Qz1e5d Qz2e08 Qz15bf Qz15c3 Qzf0d Qz3de Qz450 Qz5d5 Qz897 Qz18 Qz1e Qz3b5 Qz159 Qz81 Qz479 Qz55 Qz54 Qz2ac Qze3 Qz8b8 Qze1 Qz31e Qz150a Qz2e09 Qzddd Qz473 Qz3 Qz5 Qzde Qz4f.
Open Scope N_scope.

Import Qz8b8 Qz897 Qz3de Qz450 Qz1e62 Qz1e61 Qz1d2a Qz15bf Qz3 Qz1e Qz18 Qz81 Qze1 Qz2ac Qz159 Qz1620 Qz670 Qz8b7 Qzd65 Qzd62.
Open Scope N_scope.

Import SourceSemantics.
Import Qz1e14 Qz17ea Qz8d7 Qz5d5 Qz1631 Qz44f Qzf0d Qz957 Qz8e9 Qzcee Qzd14 Qze3 Qz31e Qz477 Qz1 Qz4f Qzd64.
Import panProps.

Import Qz17e9 Qz23 Qz1659.
Import finite_map.
Import string.
Import mlstring.
Import Qz1e60 Qz2e0d Qz673 Qz1e5d Qz3b5 Qzddd.
Import panLang.
Import Qz616 Qz1d47 Qz60c Qz1d35 Qz1c6c Qz55 Qz184 Qz479.

Import Qz2e0e Qz1e61.
Local Abbreviation pre_getter:=(function_body guestFn_get_pre_state_account).

Import Qz2e1e Qz60f Qz4a Qz2e0f Qz2e39 Qz184 Qze01 Qz621 Qze17 Qz36d.
Import Qz2e2f Qz1e68 Qzd5d Qz172f Qz172e Qz2025.
Import Qz171a Qz68.
Local Opaque evaluate guest_table guestAst function_body.
Theorem registered_empty_creation_depth input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns (watch:word 64->Prop) en mid val key raised fr te cursor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let reg:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
wrapper_packet_origin start lower depth_prepare en msg packet ->reached Qz1e.entry_call start depth_prepare en ->
evaluate(depth_prepare,en)=(preparation_outcome raised val,mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->(forall a,watch a ->w2n pl<=w2n a /\w2n a+8<=w2n packet) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
frame_record fr ->scratchStart<=w2n cursor<w2n fr ->fresh_logs_above en fr cursor ->scratch_order(w2n cursor)(globals en) ->active_child en fr ->leaf_table_slot en fr 112 msg ->gas_cell en msg 8=Word te ->gas_cell en te 152=Word(n2w 0) ->gas_cell en msg 24=Word(n2w 0) ->gas_cell en msg 32=Word key ->owned_query 20 owns key ->reg en ->commit_rows en tx fence ->
reg mid /\(forall a,watch a ->memory mid a=memory en a) /\gas_cell mid fr 112=Word msg /\commit_rows mid tx fence /\fresh_logs_above mid fr cursor /\forall a,operand_stack_field fr a ->memory mid a=memory en a.
Proof.
intros D start reg U Pa Nib Sponge Bl Arr Floor Origin Root Run Time Room Range Sub Covered Record Span Logs Order Ev Link Env NoAuth Zero Key Query Init Rows.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M0 Root)as M.
pose proof(Sub _ _ (or_intror(conj eq_refl eq_refl)))as Owned.
set(high:=fun a:word 64=>a=(fr+n2w 112)%w \/(w2n cursor<w2n a /\fresh_log_field_region fr a) \/operand_stack_field fr a).
assert(Fit:w2n fr+280<=dimword 64).
{ destruct Record as(_ & Top & _);change(w2n fr+280<=2965299200)in Top;change(dimword 64)with 18446744073709551616;lia. }
assert(HighRange:forall a,high a ->w2n cursor<=w2n a).
{ intros a [->|[[A _]|(i & In & ->)]];[rewrite frame_slot_offset by lia;lia|lia|].
assert(i<=232)by(destruct In as[<-|[<-|[<-|[]]]];lia);rewrite frame_slot_offset by lia;lia. }
assert(Apart:forall a,high a ->outside_fee_words fr a).
{ intros a [->|[[_ Loc]|(j & J & ->)]];[exact(message_outside_fee_words fr Record)| |].
2:{ intros i I E;destruct J as[<-|[<-|[<-|[]]]],I as[<-|[<-|[<-|[<-|[]]]]];
apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by lia;lia. }
intros i I E;subst a;destruct Loc as[L|E].
- destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite frame_slot_offset in L by lia;lia.
- apply(f_equal w2n)in E;destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite !frame_slot_offset in E by lia;lia. }
set(P:=fun s=>reg s /\(forall a,watch a ->memory s a=memory en a) /\(forall a,high a ->memory s a=memory en a) /\commit_rows s tx fence).
assert(Before:forall a,watch a ->w2n a+8<=w2n packet)by(exact(fun a W=>proj2(Range a W))).
assert(Same:forall s t,state_frame t=state_frame s ->P s ->P t).
{ intros s t E (R & W & L & Rows0);split;[exact(registered_message_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
split;[intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A))|split;[intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(L a A))|change(commit_rows(state_frame t)tx fence);now rewrite E]]. }
assert(Heap:forall s,P s ->exists h,heap_ptr_at s h /\alignment.aligned 3 h /\w2n h<=w2n heap_limit).
{ intros s ((G & _) & _);destruct G as(h & old & fresh & warm & Ptr & Al & Max & _);exists h;auto. }
assert(Transfer:forall s t h,mapped s ->table_heap_frame s t h h ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(strlit "bal_idx_accts")=FLOOKUP(globals s)(strlit "bal_idx_accts") ->(forall a,outside_fee_words fr a ->memory t a=memory s a) ->P s ->P t).
{ intros s t h Ms Fr A I Cell (R & W & L & Rows0);split;[exact(registered_table_heap_frame s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms R Owned Room Fr A I)|].
split;[|split;[intros a Ha;exact(eq_trans(Cell a(Apart a Ha))(L a Ha))|]].
2:{ refine(commit_rows_heap_frame s t bs tx msg fence first owns h h (proj1 R) _ Fr Rows0).
apply Sub;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
pose proof(proj1 R)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(table_heap_before _ _ _ _ Fr)as Eq;pose proof(eq_trans(eq_sym Ptr)Eq)as Ident;injection Ident as <-.
intros a K;rewrite(table_older_words _ _ _ _ Fr);[exact(W a K)|pose proof(Before a K);pose proof(Fits packet (w2n stop-w2n packet) Owned);lia]. }
assert(Move:forall s t,mapped s ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Ms E Dom B Ps;destruct(Heap _ Ps)as(h & Ptr & Al & Max).
pose proof(f_equal fst E:memory t=memory s)as Mem;pose proof(f_equal snd E:globals t=globals s)as Gl.
apply(Transfer s t h Ms);[constructor;[exact Ptr|unfold heap_ptr_at;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|
now rewrite Gl|now rewrite Gl|exact Dom|exact B|intros a _;now rewrite Mem]|now rewrite Gl|now rewrite Gl|intros a _;now rewrite Mem|exact Ps]. }

destruct(empty_depth_finished_dispatch raised en mid fr msg te val (proj1 M) Ev (proj1 Link)(proj2 Link) Env NoAuth Run)
as(site & last & v & To & Frame & Body & Exit).
pose proof(path_mapped _ _ _ _ M To)as Ms;pose proof(mapped_preserved _ _ _ _ Body Ms)as Ml.
enough(Pmid:P mid).
{ destruct Pmid as(R & W & H & C);split;[exact R|split;[exact W|split;[|split;[exact C|split]]]].
- exact(eq_trans(H _ (or_introl eq_refl))(proj2 Link)).
- apply(fresh_log_fields_memory_frame_bounded en mid fr cursor Record Logs);intros a A Loc;exact(H a(or_intror(or_introl(conj A Loc)))).
- intros a A;exact(H a(or_intror(or_intror A))). }
apply(Same last mid Exit).
refine(creation_dispatch_frame P fr Record Move Heap Transfer raised site last msg key v Ms
(eq_trans(f_equal(fun z=>FLOOKUP(globals z)(strlit "ev"))Frame)Ev) _
(eq_trans(f_equal(fun z=>gas_cell z msg 24)Frame)Zero)(eq_trans(f_equal(fun z=>gas_cell z msg 32)Frame)Key)
Body (Same en site Frame(conj Init(conj (fun _ _=>eq_refl)(conj(fun _ _=>eq_refl)Rows)))) _).
- destruct Link as(Dom & L);split;[rewrite(proj2 Ms);now rewrite <-(proj2 M)|exact(eq_trans(f_equal(fun z=>gas_cell z fr 112)Frame)L)].
- intros x fin v0 Earlier Addr Read (Rx & W & Cellx & RowsX).
pose proof(reached_trans _ _ _ _ _ _ To Earlier)as Nested.
assert(O:wrapper_packet_origin start lower pre_getter x msg packet).
{ destruct Origin as(o & ls & ret & V & E & Ex & C & N & Hp & Earlier0);exists o,ls,ret.
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier0 Nested))))))). }
pose proof(reached_return_time _ _ _ _ Nested)as T;rewrite Run,Read in T;cbn[snd]in T.
pose proof(registered_account_read_updates pre_getter (or_intror eq_refl) input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin v0 key D U Pa Nib Sponge Bl Arr Floor O (reached_trans _ _ _ _ _ _ Root Nested) Read ltac:(lia) Room Range Sub Covered Addr Query)as Updates.
destruct(regular_account_read pre_getter input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch x fin v0
(or_intror(or_intror eq_refl)) Qz2e0f.pre_getter_checked D U Pa Nib Sponge Bl O
(reached_trans _ _ _ _ _ _ Root Nested) Read ltac:(lia) Room Before Sub (ex_intro _ key(conj Addr Query)) Updates Rx RowsX)as(RowsF & Rf & Keep).
split;[exact Rf|split;[exact(fun a A=>eq_trans(Keep a A)(W a A))|split;[|exact RowsF]]].
intros a A;transitivity(memory x a);[|exact(Cellx a A)].
pose proof(HighRange a A)as High.
exact(creation_pre_read_high input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en x fin v0 key a (w2n cursor) D U Pa Nib Sponge Bl Arr Floor O Root Nested Order High ltac:(lia) Read ltac:(lia) Room Sub Addr Query Rx).
Qed.
End Qz2e3a.

Module Qz2e3b.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qz318 Qz31e Qz31f Qz321 Qz1da Qz326 Qz1e Qz173 Qz55.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz327 Qz328 Qz8c Qze1 Qz1.
Import Qz329 Qz32a Qz2ea Qzef Qze7 Qze0 Qz55.
Import SourceSemantics Parameters.
Import Qz8af Qz718 Qz3b4 Qz172e Qzde Qz3de Qz1e Qz18 Qz2ac Qzf7 Qz23 Qz32b Qz4a Qz896.
Import extra.
Theorem opened_creation_logs input ctxt s0 k after child rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start process_child_tail after ->opened_child_layout after child ->
FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) ->
fresh_logs_above after child(rec+n2w 103)%w.
Proof.
intros D start At (Record & Active & other & Current & Gap) Cur.
rewrite Cur in Current;injection Current as <-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(recover_sole_parent _ _ _ _ _ (proj2(proj2 preparation_origins)) (proj1 M) At eq_refl)as(x & Open & Call).
pose proof(path_code _ _ (proj1 M) _ _ Open)as Cx.
change(child_run root_open x root_open_cont after)in Call.
unfold root_open in Call;inversion Call;subst.
- exfalso;match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & _ & L & _);
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx open_decl L)as Bad;discriminate Bad end.
- match goal with E:Qz81.entry_call _ _ _ _ _ _,Run:evaluate(_,?en)=(Some(panSem.Return _),?z) |- _=>
set(entry:=en)in *;rename E into Enter;rename Run into Body end.
pose proof Enter as(vs & Args & Lookup & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cx open_decl Lookup)as ->.
assert(Visit:reached Qz1e.entry_call start frame_open_body entry)by(eapply reached_child;[exact Open|unfold root_open;eapply bound_run;exact Enter]).
destruct(installed_frame_words input ctxt s0 k _ _ entry(strlit "ev") D Visit ltac:(cbn;auto))as(parent & Parent).
pose proof(installed_frame_words input ctxt s0 k _ _ entry(strlit "cur_cont") D Visit ltac:(cbn;auto))as Cont.
cbn[extra.OPT_MMAP eval loc]in Args;destruct(FLOOKUP(locals x)(strlit "msg"))as[msg|]eqn:Arg in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Lookup;rewrite Cx,open_decl in Lookup.
destruct(_ && _)%bool eqn:Sh in Lookup;[injection Lookup as L _|discriminate Lookup].
apply andb_true_iff in Sh as(_ & S);apply bool_decide_spec in S;inversion S as[|a a' b b' Shape Rest];subst.
destruct(shaped_one msg(eq_sym Shape))as[m ->].
assert(Kind:has_word entry(strlit "kind")(n2w 0))by(reflexivity).
assert(Msg:has_word entry(strlit "msg")m)by(reflexivity).
destruct(frame_open_places_fresh_log_buffer entry _ parent(n2w 0)m _ (path_mapped _ _ _ _ M Visit) Parent Cont Kind Msg Body)
as(c & r & Ret & Ac & Cr & Bound & Cells & Fresh & Order).
cbn[set_var set_locals globals]in Active,Cur;rewrite Active in Ac;injection Ac as <-;rewrite Cur in Cr;injection Cr as <-.
apply fresh_logs_separate_cell;[exact Fresh|].
intros l data H B;pose proof(Order l data H B);rewrite frame_slot_offset by(pose proof(w2n_lt child);lia);lia.
Qed.
End Qz2e3b.

Module Qz2e3c.
Import Qz10 Qzc.
Import Qz175d Qz2e1d.
Import Qz2e22 Qz3b9.
Import Qzd2a Qz1ae7 Qz165b.
Import Qz2e23.
Import Qz171a.
Import Qzd08 Qz60f.
Import Qz1e6f Qzd52 Qz8f2 Qz2e2c Qz1c70 Qz2e35.
Import Qz2e37 Qz1dc5.
Import Qz8b8 Qz450 Qz36e ProtectedGlobal Qz17c Qz2b5.
Import Qz2e02 Qzdbd Qze48 Qz4e8 Qzf3e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qze1 Qz81 Qz54 Qze3 Qz18 Qz3b4 Qz899 Qz8af Qzf7 Qz1da Qz13b3 Qz1d2a Qz15c3 Qzf0d Qz15bc Qz1394 Qzd65 Qzd62 Qz8b7 Qz1620 Qz159 Qz15b0 Qz15be Qzd4 Qz2ac Qz4a Qzddd Qz140e Qz4f Qz5d5 Qz1dc1 Qz23 Qz3 Qz5 Qz1.
Import Qz6a5 Qzc08 Qzd60 Qze97 Qze99 Qze11 Qz15bf.
Open Scope N_scope.


Import panLang.
Import Qz1dc2 Qz1dc7 Qz2e0c Qz1659 Qze0 Qz3b5 Qz3b7 Qz473 Qz8b1 Qz321 Qz19d2 Qz673 Qzd5b Qz150a Qz55 Qz670 Qz36d Qze45 Qze01 Qz5fa.
Import Qz2e3a Qz1631 Qz31e Qz957 Qz8e9 Qz44f Qzf0d Qz8b7 Qz3d2.
Local Opaque evaluate guest_table guestAst.
Import Qz1e68 Qz2e2f Qzd5d Qz2e3b Qz172f Qz172e.
Import Qz18a2 Qz26ea Qz18a4 Qze93 Qze6f.
Import Qz1277 Qz18ca Qz1759.
Section Child.
Context {F:Type}(entry start:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)(msg fence first packet stop:word 64)
(owns:word 64->N->Prop)(watch:word 64->Prop).
Let bytes:=w2n stop-w2n packet.
Local Abbreviation reg s:=(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition creation_opened_sites:=forall s ls rt fr mid,
caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
reached creation_body entry create_route s ->
Qz81.entry_call s(strlit "process_message")[Var Local(strlit "msg")]process_body ls rt ->
let call:=set_locals ls(dec_clock s)in has_word call(strlit "msg")msg ->
evaluate(process_body,call)=(Some(panSem.Return(ValWord fr)),mid) ->lower<=clock mid ->
reg call ->(forall a,watch a ->memory call a=memory entry a) ->
forall after last hp,table_heap_frame call after hp hp ->
wrapper_packet_origin start lower process_child_tail after msg packet ->reached Qz1e.entry_call start process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord fr)),last) ->lower<=clock last ->
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) ->
has_word after(strlit "child")fr ->has_word after(strlit "msg")msg ->
opened_child_layout after fr ->captured_frame_packet after fr ->gas_cell after fr 112=panSem.Word msg ->
message_warm_handle after fr msg ->reg after ->commit_rows after tx fence ->
gas_cell after msg 24=Word(n2w 0) ->(exists key,gas_cell after msg 32=Word key /\owned_query 20 owns key) ->(forall a,watch a ->memory after a=memory entry a) ->
(forall p u r z,preparation_or_driver_writer after p u fr r ->reached process_child_tail after p u ->
evaluate(p,u)=(r,z) ->lower<=clock z ->p<>depth_prepare ->gas_cell u msg 104=Word(n2w 0) ->
p=driver ->~settled_root_entry u ->~matched_empty_root u ->continuation_log_vector u fr ->gas_cell u fr 16=Word(n2w 0) ->balance_target_owned owns u ->registered_driver_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch u lower).
End Child.

Import Qz2e1a Qz2e28.
Theorem placed_creation_process input ctxt s0 k lower entry bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
wrapper_packet_origin start lower creation_body entry msg packet ->reached Qz1e.entry_call start creation_body entry ->
owns packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->(forall a,watch a ->exists b len,owns b len /\contained_word b len a) ->
digit_workspace_before start pl ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=w2n arr+128 ->w2n pl<=floor ->
(forall a,watch a ->w2n pl<=w2n a) ->
(forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop b len ->owns b len) ->
watch(msg+n2w 24)%w ->watch(msg+n2w 32)%w ->gas_cell entry msg 24=Word(n2w 0) ->
(exists key,gas_cell entry msg 32=Word key /\owned_query 20 owns key) ->
watch(msg+n2w 16)%w ->(exists sender,gas_cell entry msg 16=Word sender /\owned_query 20 owns sender) ->
watch(msg+n2w 48)%w ->empty_creation entry msg fence ->(forall a,environment_word msg fence a ->watch a) ->
(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
creation_journal_bounds bs tx log bo arr floor ->
creation_journal_names entry log ->
(forall s,caller_path(child_binding(strlit "process_message"))create_route s creation_body entry ->
lower<=clock s ->commit_rows s tx fence) ->
creation_replay_sites entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch ->
creation_opened_sites entry start lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch ->
creation_process_site entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch.
Proof.
intros D start U P Origin Root Owned Room Span Before Cover Digit Nib Sponge Bl Arr Floor Low Includes W24 W32 Zero (key & K & Query) W16 (sender & SCell & SQ) W48 Env0 WatchEnv Away Geo Journal Rows Replay Sites s ls rt fr mid Path At Enter call Name Ev Time R Cells.
pose proof(entry_reached creation_body entry create_route s _ _ process_body ls rt At ltac:(split;reflexivity) Enter)as Inside.
assert(OriginCall:wrapper_packet_origin start lower process_body call msg packet).
{ destruct Origin as(site & ls0 & ret & V & E & Ex & C & N & Hp & Earlier);exists site,ls0,ret;
exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Inside))))))). }
set(wide:=add_interval owns packet stop).
assert(Down:forall b len,wide b len ->owns b len)by(intros b len [B|[-> ->]];assumption).
assert(Lift:forall x:state 64 HostMemory.HostMemory,registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) <->
registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet)).
{ intros x;split;intros(G & Cat);split;try exact Cat.
- exact(runtime_table_restriction x bs tx msg fence first owns wide Down G).
- exact(runtime_table_restriction x bs tx msg fence first wide owns (fun b len O=>or_introl O) G). }
assert(Below:forall h,heap_ptr_at call h ->forall a,watch a ->w2n a+8<=w2n h).
{ intros h H a W;pose proof(proj1 R)as(h0 & os & fs & ws0 & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
unfold heap_ptr_at in Ptr,H;rewrite Ptr in H;injection H as <-;pose proof(Fits _ _ Owned);pose proof(Before a W);lia. }
enough(Broad:registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\forall a,watch a ->memory mid a=memory call a)by(exact(conj(proj2(Lift mid)(proj1 Broad))(proj2 Broad))).
refine(registered_process_return_reached input ctxt s0 k lower bo arr pl rows n bs ws D U P call mid fr msg tx log buf dir floor fence first packet stop owns watch OriginCall
(reached_trans _ _ _ _ _ _ Root Inside) Ev Time Name Room Span Below (proj1(Lift call)R) _).
intros after last h OpenPath Frame Names Oa Ra Run Cut Cur Child Msg Layout Cap Link Handle _ _ Init.
assert(Wa:forall a,watch a ->memory after a=memory entry a).
{ intros a A;rewrite(table_older_words _ _ _ _ Frame);[exact(Cells a A)|exact(Below h (table_heap_before _ _ _ _ Frame)a A)]. }
assert(AtCall:commit_rows call tx fence).
{ change(commit_rows s tx fence);apply(Rows s Path).
pose proof(evaluate_clock _ _ _ _ Ev);change(clock mid<=clock s-1)in H;lia. }
assert(AfterRows:commit_rows after tx fence).
{ refine(commit_rows_heap_frame call after bs tx msg fence first owns h h (proj1 R) _ Frame AtCall).
apply Includes;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
pose proof(Sites s ls rt fr mid Path At Enter Name Ev Time R Cells after last h Frame Oa Ra Run Cut Cur Child Msg Layout Cap Link Handle (proj2(Lift after)Init) AfterRows ltac:(unfold gas_cell;rewrite(Wa _ W24);exact Zero) ltac:(exists key;split;[unfold gas_cell;rewrite(Wa _ W32);exact K|exact Query]) Wa)as Writers.
pose proof Cur as(rootRec & RootCur & RootLow & _).
pose proof Layout as(RootRecord & _ & sameRec & RootKey & RootGap).
rewrite RootCur in RootKey;injection RootKey as <-.
set(cursor:=(rootRec+n2w 103)%w).
assert(Address:w2n cursor=w2n rootRec+103)by(unfold cursor;rewrite frame_slot_offset by(pose proof(w2n_lt fr);lia);reflexivity).
set(Seed:=fun st:state 64 HostMemory.HostMemory=>commit_rows st tx fence /\FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rootRec) /\fresh_logs_above st fr cursor /\placed_stack st fr /\gas_cell st fr 16=Word(n2w 0)).
assert(InitialStack:placed_stack after fr /\gas_cell after fr 16=Word(n2w 0)).
{ destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
destruct(initialized_preparation_stack input ctxt s0 k lower after D U1 P1
(reached_trans _ _ _ _ _ _ Ra(child_tail_preparation_site after)) ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))
as(other & rec0 & _ & _ & _ & Named0 & _ & _ & Stack0).
unfold active_child in Named0;rewrite(proj1(proj2 Layout))in Named0;injection Named0 as <-;split;[exact Stack0|].
exact(initialized_preparation_height input ctxt s0 k after fr D (reached_trans _ _ _ _ _ _ Ra(child_tail_preparation_site after)) (proj1(proj2 Layout))). }
assert(InitialSeed:Seed after)by(exact(conj AfterRows(conj RootCur(conj(opened_creation_logs input ctxt s0 k after fr rootRec D Ra Layout RootCur) InitialStack)))).
refine(registered_child_return_with_link True Seed input ctxt s0 k lower bo arr pl rows n bs ws D U P after last fr msg tx log buf dir floor fence first packet stop owns watch Oa Ra Run Cut Cur Child Msg Layout Cap Link Handle Room Span Init InitialSeed _ _ _ _ _ _ _).
- intros x y E Rx;change(Seed(state_frame y));now rewrite E.
- intros x y hp Reg Frame0 (Gl & Cells0) (Qx & NameX & LogsX & StackX & HeightX);split.
+ refine(commit_rows_heap_frame x y bs tx msg fence first owns hp hp (proj1(proj2(Lift x)Reg)) _ Frame0 Qx).
apply Includes;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto.
+ split;[now rewrite Gl|split;[|split;[exact(snapshot_placed_fields x y fr rootRec RootRecord RootGap StackX Gl (Cells0 rootRec NameX))|]]].
2:{ rewrite <-HeightX;apply(Cells0 rootRec NameX).
pose proof(proj2(operand_stack_field_offset fr rootRec _ RootRecord RootGap (ex_intro _ 16 (conj (or_intror(or_introl eq_refl)) eq_refl))))as Above.
intro Same;rewrite Same,frame_slot_offset in Above by(pose proof(w2n_lt fr);lia);lia. }
apply(fresh_log_fields_memory_frame x y fr cursor RootRecord LogsX).
intros a Later;apply(Cells0 rootRec NameX);intro Equal;subst a;rewrite frame_slot_offset in Later by(pose proof(w2n_lt fr);lia);lia.
- intros st (_ & _ & _ & S) _;exact S.
- intros st ptr (_ & NamedRec & Fresh & _) _ H;rewrite NamedRec in H;injection H as <-.
replace(w2n rootRec+104)with(w2n cursor+1)by lia;exact(fresh_scratch_log_vector st fr cursor ltac:(lia) Fresh).
- intros a A;destruct(Cover a A)as(b & len & O & Fit);exists b,len;exact(conj(or_introl O)Fit).
- intros p u r z Kind To Ex Tmath AtWords StartLink StartRows Placed G.
destruct(classic(p=depth_prepare))as[->|Remaining].
+ destruct(empty_environment_frame entry after msg fence (proj1 Env0) (fun a W=>Wa a(WatchEnv a W)))as(_ & _ & Env & Empty).
destruct Kind as[(_ & Eq & raised & v & ->)|([Bad|(Bad & _)] & _)];try discriminate Bad.
pose proof(f_equal fst Eq:memory u=memory after)as Mem;pose proof(f_equal snd Eq:globals u=globals after)as Gl.
assert(Ru:reached Qz1e.entry_call start depth_prepare u)by(exact(reached_trans _ _ _ _ _ _ Ra To)).
assert(Ou:wrapper_packet_origin start lower depth_prepare u msg packet).
{ destruct Oa as(site & ls0 & ret0 & V & E & Ex0 & C & N & Hp & Earlier);exists site,ls0,ret0.
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier To))))))). }
pose proof(path_mapped _ _ _ _ (conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D):mapped start) Ru)as Mu.
destruct Layout as(Record & Active & rec & NameRec & GapRec).
destruct(reached_depth_record_order start u (evaluate_decls_functions _ guestAst s0 D) Ru)as(_ & current & NameCur & fp & sp & Fp & Sp & Bound).
rewrite Gl,NameRec in NameCur;injection NameCur as <-.
rewrite RootCur in NameRec;injection NameRec as <-.
destruct(StartRows(or_introl eq_refl))as(RowsU & NameU & FreshU & StackU & HeightU).
assert(NameZ:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rootRec)).
{ rewrite(full_globals_sound _ _ (@checked_keys_sound _ _) _ (proj2 depth_frame_keys) u z _ (proj1 Mu) Ex);exact NameU. }
assert(Order:scratch_order(w2n cursor)(globals u))by(exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]).
enough(B:registered_heap z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet) /\(forall a,watch a ->memory z a=memory u a) /\gas_cell z fr 112=Word msg /\commit_rows z tx fence /\fresh_logs_above z fr cursor /\forall a,operand_stack_field fr a ->memory z a=memory u a).
{ destruct B as(Rz & W & L & Qz & LogsZ & Fields).
pose proof(depth_stack_from_fields u z fr raised v (proj1 Mu) StackU Ex Fields)as StackZ.
refine(conj(conj(proj1(Lift z)Rz)W)(conj(fun _ _=>L)(conj(fun _=>conj Qz(conj NameZ(conj LogsZ (conj StackZ (eq_trans (Fields _ (ex_intro _ 16 (conj (or_intror(or_introl eq_refl)) eq_refl))) HeightU))))) _)));intros _ Bad;discriminate Bad. }
refine(registered_empty_creation_depth input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u z v key raised fr fence cursor D U P Nib Sponge Bl Arr Floor Ou Ru Ex Tmath Room (fun a W=>conj(Low a W)(Before a W)) Includes Cover Record ltac:(lia) FreshU Order _ _ _ _ _ _ Query (proj2(Lift u)G) RowsU).
* unfold active_child;now rewrite Gl.
* split;[exact(scalar_frame_access u fr 112 Mu Record ltac:(lia) eq_refl)|unfold gas_cell in *;now rewrite Mem].
* unfold gas_cell in *;now rewrite Mem.
* unfold gas_cell in *;now rewrite Mem.
* unfold gas_cell;rewrite Mem,(Wa _ W24);exact Zero.
* unfold gas_cell;rewrite Mem,(Wa _ W32);exact K.
+ assert(Code:gas_cell u msg 104=Word(n2w 0)).
{ unfold gas_cell;pose proof(WatchEnv _ (or_intror(or_intror eq_refl)))as Seen.
rewrite(AtWords _ Seen),(Wa _ Seen);exact(proj2 Env0). }
pose proof(Writers p u r z Kind To Ex Tmath Remaining Code)as SitesAt.
destruct(bool_decide(p=driver))eqn:IsDriver.
* apply bool_decide_spec in IsDriver;subst p.
destruct Kind as[(Wrong & _)|(_ & v & ->)];[contradiction|].
pose proof(path_mapped _ _ _ _ (conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D):mapped start)
(reached_trans _ _ _ _ _ _ Ra To))as Mu.
assert(Restore:restore_steps bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns watch driver u lower).
{ intros q args x body ls0 rt0 out fin Hit.
exact(creation_restore_step entry lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch
(path_mapped _ _ _ _ (conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D):mapped start) Root)
Includes Room Cover Replay q args x body ls0 rt0 out fin
(reached_trans _ _ _ _ _ _ Inside(reached_trans _ _ _ _ _ _ OpenPath(reached_trans _ _ _ _ _ _ To Hit)))). }
destruct(Placed I eq_refl)as(StackHead & LogsHead & Height & ActiveHead & HeadLink).
assert(TargetOwned:balance_target_owned owns u).
{ intros ev0 A;unfold active_child in A,ActiveHead;rewrite ActiveHead in A;injection A as <-.
exists msg,key;split;[|split;[exact HeadLink|split;[|exact Query]]].
- pose proof(proj1(proj2(Lift u)G))as(hp0 & os & fs & warm & Ptr0 & Al0 & Max0 & BL & TL & MF & Fst & Limit & BG & TG & Block & Tx & Warm & Gr & ND & Bounds).
destruct(Bounds _ _ Owned)as(_ & _ & Top);change(w2n hp0<=scratchStart)in Max0;lia.
- unfold gas_cell;rewrite(AtWords _ W32),(Wa _ W32);exact K. }
assert(Effect:registered_heap z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet (w2n stop-w2n packet) /\forall a,watch a ->memory z a=memory u a).
{ destruct(classic(settled_root_entry u))as[Stopped|ActiveRoot].
- exact(finished_root_registered bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns watch u z v Mu Owned Room Stopped Ex (proj2(Lift u)G)).
- destruct(classic(matched_empty_root u))as[Matched|Different].
+ destruct(source_work_total statement_steps driver u)as(cost & Work).
exact(proj2(registered_empty_root u z v cost bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ owns watch
Mu Matched Owned Room Before Ex Work (proj2(Lift u)G))).
+ exact(registered_driver_from_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns watch start u z v lower
(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D):mapped start) (reached_trans _ _ _ _ _ _ Ra To) Mu Owned Room Before Ex Tmath
(fun en fin rv=>initialized_blob_words input ctxt s0 k en fin pl rv D Digit)
(Includes _ _ (or_introl(message_prefix_region bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first)))
Bl Floor Arr Low
(fun en fin val target ev0 rec0 origin Hit=>initialized_getter_observation input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch process_child_tail after
D U P Nib Sponge Bl Arr Floor Oa Ra Room (fun x X=>conj(Low x X)(Before x X)) Includes Cover
en fin val target ev0 rec0 origin (reached_trans _ _ _ _ _ _ To Hit))
TargetOwned ltac:(intros ev0 A;unfold active_child in A,ActiveHead;rewrite ActiveHead in A;injection A as <-;unfold cell_nat;rewrite Height;reflexivity)
StackHead Restore (SitesAt eq_refl ActiveRoot Different LogsHead Height TargetOwned) (proj2(Lift u)G)). }
destruct Effect as(Gr & W).
split;[exact(conj(proj1(Lift z)Gr)W)|split;[intros _ SiteEq;discriminate SiteEq|split;[intros SiteEq;discriminate SiteEq|intros _ SiteEq;discriminate SiteEq]]].
* destruct Kind as[(Wrong & _)|([Wrong|(-> & NQ & Active & Fr & Empty & rec & Cur0 & Low0 & Gap)] & v & ->)].
-- contradiction.
-- subst p;rewrite(proj2(bool_decide_spec _)eq_refl)in IsDriver;discriminate.
-- pose proof(path_mapped _ _ _ _ (conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D):mapped start)
(reached_trans _ _ _ _ _ _ Ra To))as Mu.
assert(Ou:wrapper_packet_origin start lower (function_body guestFn_frame_start) u msg packet).
{ destruct Oa as(site & ls0 & rt0 & V & E & Ex0 & C & N & Hp & Earlier);exists site,ls0,rt0.
exact(conj V(conj E(conj Ex0(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier To))))))). }
assert(J:forall x,reached (function_body guestFn_frame_start) u (function_body guestFn_move_ether) x ->creation_journal_names x log).
{ intros x Visit;refine(creation_journal_reached creation_body entry _ x log (proj1(path_mapped _ _ _ _ (conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D):mapped start) Root)) ltac:(split;reflexivity) _ Journal).
exact(reached_trans _ _ _ _ _ _ Inside(reached_trans _ _ _ _ _ _ OpenPath(reached_trans _ _ _ _ _ _ To Visit))). }
assert(Target:gas_cell u msg 32=Word key)by(unfold gas_cell;rewrite(AtWords _ W32),(Wa _ W32);exact K).
assert(SenderU:Qz1fe2.message_sender_region u bs tx msg fence first).
{ exists sender,owns;split;[unfold gas_cell;rewrite(AtWords _ W16),(Wa _ W16);exact SCell|exact(conj SQ(proj1(proj2(Lift u)G)))]. }
destruct(StartRows(or_intror eq_refl))as(ReadyU & CurU & LogsU & _).
assert(StartLogs:exists ptr,FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord ptr) /\scratchStart<=w2n(ptr+n2w 103)%w /\w2n ptr+104<=w2n fr /\fresh_logs_above u fr(ptr+n2w 103)%w).
{ exists rootRec;split;[exact CurU|split;[change(scratchStart<=w2n cursor);lia|exact(conj RootGap LogsU)]]. }
pose proof(creation_start_from_transfer_inputs input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch u fr D U P Nib Sponge Bl Arr Floor Ou (reached_trans _ _ _ _ _ _ Ra To) Room (fun a W=>conj(Low a W)(Before a W)) Includes Cover (ex_intro _ key(conj Target Query)) Active Fr (StartLink I eq_refl) Away Geo J StartLogs ReadyU SenderU)as Actions.
set(seen:=fun a=>watch a \/startup_observed_field fr a).
assert(ActionsFields:creation_start_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns seen u lower).
{ intros en V Fm T0 R0 q f args x b ls0 sh o t Pick H Hq E Run0 Flow Time0 Rx.
destruct(Actions en V Fm T0 R0 q f args x b ls0 sh o t Pick H Hq E Run0 Flow Time0 Rx)as((Rt & Keep) & Logs).
split;[|exact Logs];split;[exact Rt|intros a [Aw|Field];apply Keep;[exact(or_introl Aw)|right;exact(proj2(startup_field_offset fr rec a Fr Gap Field))]]. }
assert(SeedStart:scratch_log_vector_from u fr (w2n rec+104)).
{ rewrite Cur0 in CurU;injection CurU as Erec;subst rec.
replace(w2n rootRec+104)with(w2n cursor+1)by lia;exact(fresh_scratch_log_vector u fr cursor ltac:(lia) LogsU). }
destruct(registered_start_with_vector bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) owns seen True u z fr rec v lower
Mu Owned Room ltac:(intros a [Old|Field];[exact(or_introl(Before a Old))|exact(or_intror Field)]) Active Fr Empty Cur0 Low0 Gap
(or_intror(conj(or_introl(WatchEnv _ (or_intror(or_intror eq_refl))))(conj Code(conj(StartLink I eq_refl) ActionsFields)))) Ex Tmath (proj2(Lift u)G) (fun _=>SeedStart))as(Gr & W & Vec).
split;[exact(conj(proj1(Lift z)Gr)(fun a A=>W a(or_introl A)))|split;[intros _ SiteEq;discriminate SiteEq|split;[intros SiteEq;discriminate SiteEq|intros _ _;split;[intros a Field;exact(W a(or_intror Field))|intros ptr Found;rewrite Cur0 in Found;injection Found as <-;exact(Vec I)]]]].

- intros depth finish v handler done Dp E Rv Reach Same L Snap (bank & Bank & SavedCell) Kept Ex G.
assert(Md:mapped depth)by(exact(path_mapped _ _ _ _ (conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D):mapped start)(reached_trans _ _ _ _ _ _ Ra Dp))).
destruct(empty_environment_frame entry after msg fence (proj1 Env0) (fun a W=>Wa a(WatchEnv a W)))as(MsgCap & _ & Env & Empty).
pose proof(f_equal fst E:memory depth=memory after)as Mem.
pose proof(f_equal snd E:globals depth=globals after)as Gl.
pose proof(proj1 Layout)as Rec.
assert(Fields:handler_frame_cells fr)by(apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access depth fr _ Md Rec);[lia|reflexivity|lia|reflexivity]).
assert(Match:snapshot_matches handler).
{ apply Snap;rewrite <-Gl;refine(empty_depth_keeps_journal depth finish fr msg fence _ Md _ Rec Fields _ MsgCap _ _ Rv _);
[rewrite Gl;exact(proj1(proj2 Layout))|unfold gas_cell;now rewrite Mem|unfold gas_cell;now rewrite Mem|unfold gas_cell;now rewrite Mem|reflexivity]. }
assert(Active:active_child handler fr).
{ unfold active_child;rewrite(f_equal (@globals _ _) Same:globals handler=globals finish).
rewrite(full_globals_sound _ _ (@checked_keys_sound _ _) _ (proj1 depth_frame_keys) depth finish _ (proj1 Md) Rv),Gl.
exact(proj1(proj2 Layout)). }
assert(Hmsg:has_word handler(strlit "msg")msg)by(unfold has_word;now rewrite L).
pose proof(proj2(Lift handler)G)as LocalReg.
assert(Cell:gas_cell handler msg 48=Word bank).
{ unfold gas_cell in *;rewrite(Kept _ W48);exact SavedCell. }
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
destruct(registered_reservoir_handler start handler done lower fr msg bank (ValWord fr)
bs pl rows n bo arr tx log buf ws dir floor fence first owns packet (w2n stop-w2n packet)
(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D))
(declaration_base _ _ _ D) U1 P1 (reached_trans _ _ _ _ _ _ Ra Reach)
ltac:(pose proof(reached_return_time _ _ _ _ Reach)as Tdone;rewrite Run,Ex in Tdone;cbn[snd]in Tdone;pose proof(evaluate_clock _ _ _ _ Ex);lia)
Rec Active Hmsg Match Bank Cell Ex Owned Room LocalReg)as(Final & Words).
split;[exact(proj1(Lift done)Final)|intros a W;exact(Words a(Before a W))].
Qed.
End Qz2e3c.

Module Qz2e3d.
Import Base.
Import words.
Import panSem.
Import Qzd4 Qz673 Qzf0d.

Import Qz1fe2.
Import Qz1b0b Qz1659.
Lemma sender_and_operand {F}(s:state 64 F)bs tx msg fence first (owns extra:word 64->N->Prop)key:
let current:=fun b len=>owns b len \/extra b len in
runtime_tables_owning s bs tx msg fence first current ->owned_query 20 current key ->
message_sender_region s bs tx msg fence first ->
exists (both:word 64->N->Prop) sender,let wide:=fun b len=>owns b len \/both b len in
runtime_tables_owning s bs tx msg fence first wide /\owned_query 20 wide key /\
gas_cell s msg 16=Word sender /\owned_query 20 wide sender.
Proof.
intros current Tables (Fit & Cover) (sender & region & Cell & (SFit & SCover) & SGroup).
exists(fun b len=>extra b len \/region b len),sender;cbv zeta.
split.
- refine(runtime_table_restriction s bs tx msg fence first _ _ _
(combine_runtime_regions s bs tx msg fence first current region Tables SGroup)).
unfold current;tauto.
- split;[split;[exact Fit|]|split;[exact Cell|split;[exact SFit|]]].
+ intros a W;destruct(Cover a W)as(b & len & R & C);exists b,len;unfold current in R;tauto.
+ intros a W;destruct(SCover a W)as(b & len & R & C);exists b,len;tauto.
Qed.
End Qz2e3d.

Module Qz2e3e.
Import Qz2e04.
Import Qzd2a Qz1ae7 Qz165b.
Import Qz2e02 Qzdbd.
Import Qzf0d Qz673.
Import Qz2e0f Qz2e1a Qz2e11 Qz54 Qz1e6f Qz1e6b Qzd52 Qz2e0b Qz2e0e Qz2e0a.
Import Qz2e1b Qz1e68 Qz1e63 Qz1e5e Qz2022 Qz55.
Import panLang.
Import Qz2e1c Qz2e3c.
Import Qz2e03 Qz4a Qzd4.
Import string.
Import mlstring.
Import Qz1.
Import Qz1e5d Qz2e0d.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Qz2e0c Qz8b8 Qz897 Qz3de Qz450 Qz1e62 Qz1e61 Qz1e6e Qz1d2a Qz15bf Qz3 Qz1e Qz18 Qz81 Qze1 Qz2ac Qz159 Qz1620 Qz670 Qz8b7 Qzd65 Qzd62.
Open Scope N_scope.

Section Updates.
Context {F:Type}(start:state 64 F)(lower:N) (bo arr pl rows n bs ws:word 64).
Definition creation_updates_for msg tx log buf dir floor fence first base (watch:word 64->Prop):=
forall en mid val packet stop,
let child:=function_body guestFn_process_create_message in
let owns:=add_interval base packet stop in
let registered:=fun s=>registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) in
wrapper_packet_origin start lower child en msg packet ->reached Qz1e.entry_call start child en ->
evaluate(child,en)=(Some(panSem.Return val),mid) ->lower<=clock mid ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->(forall a,watch a ->w2n a+8<=w2n packet) ->
has_word en(strlit "msg")msg ->gas_cell en msg 24=Word(n2w 0) ->empty_creation en msg fence ->creation_process_seed en bs tx msg fence first owns ->registered en ->
forall key (extra:word 64->N->Prop),let protected:=fun b len=>owns b len \/extra b len in
gas_cell en msg 32=Word key ->runtime_tables_owning en bs tx msg fence first protected ->
owned_query 20 protected key ->
let seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/environment_word msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w in
creation_publication_with en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen
(creation_opened_sites en start lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen).




End Updates.
Import SourceSemantics.
Import Qz1e14 Qz17ea Qz8d7 Qz5d5 Qz1631 Qz44f Qzf0d Qz957 Qz8e9 Qzcee Qzd14 Qze3 Qz31e Qz477 Qz1 Qz4f Qzd64.
Import panProps.

Import Qz1e60 Qz17e9 Qz23 Qz1659.
Import Qz1fe2 Qz2e01 Qz2e3d.
Definition creation_journal_seed {F}(s:state 64 F)bs tx log msg fence first owns:=
creation_process_seed s bs tx msg fence first owns /\creation_journal_names s log /\empty_creation s msg fence /\gas_cell s msg 24=Word(n2w 0) /\creation_placement s msg /\message_sender_region s bs tx msg fence first.
Lemma creation_journal_seed_frame {F}(s t:state 64 F)bs tx log msg fence first owns:
state_frame t=state_frame s ->creation_journal_seed s bs tx log msg fence first owns ->creation_journal_seed t bs tx log msg fence first owns.
Proof.
intros E (Rows & J & Env & Z & Loc & Sender);split;[exact(creation_process_seed_frame s t bs tx msg fence first owns E Rows)|].
split;[change(creation_journal_names(state_frame t)log);now rewrite E|].
split;[apply(empty_creation_frame s t msg fence Env);intros;now rewrite(f_equal (@memory 64 F)E : memory t=memory s)|].
split;[unfold gas_cell in *;now rewrite(f_equal (@memory 64 F)E : memory t=memory s)|split;[|exact(message_sender_same_frame s t bs tx msg fence first E Sender)]].
apply(creation_placement_keep s t msg);[unfold gas_cell;now rewrite(f_equal (@memory 64 F)E : memory t=memory s)|exact Loc].
Qed.
Import Qz1e15 Qz8f2.
Theorem creation_updates_sound input ctxt s0 k lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
digit_workspace_before start pl ->input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->w2n pl<=w2n bs ->
w2n pl<=w2n arr+128 ->w2n pl<=floor ->(forall a,watch a ->w2n pl<=w2n a) ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
(forall a,watch a ->exists b len,base b len /\contained_word b len a) ->
creation_journal_bounds bs tx log bo arr floor ->(forall a,watch a ->~(w2n log<=w2n a<w2n log+journal_bytes)) ->
w2n(block_key_address bs)+52<=w2n arr+128 ->
(forall a,watch a ->w2n a+8<=w2n(block_key_address bs) \/w2n(block_key_address bs)+52<=w2n a) ->
creation_updates_for start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch ->
creation_child_layouts_between start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch
(fun en packet stop=>creation_deploy_operand en bs tx msg fence first(add_interval base packet stop) /\creation_cold_rows en tx fence /\creation_journal_names en log /\empty_creation en msg fence /\gas_cell en msg 24=Word(n2w 0) /\creation_placement en msg /\message_sender_region en bs tx msg fence first)
(fun st packet stop=>creation_journal_seed st bs tx log msg fence first(add_interval base packet stop)).
Proof.
intros D start U P Digit Nib Sponge Bl Arr Floor Low Included Covered Bounds Away KeyEnd Scratch Sources en mid child val packet stop owns registered [[-> ((KeyRegion & Target) & InitialStorage & InitialNames & Env & Zero & Loc & SenderSeed)]|(-> & Named & Seed & Names & Env & Zero & Loc & SenderSeed)] Origin Root Run Time Room Fit Before Init.
- assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct KeyRegion as(key & previous & Addr & Gr0 & Q0).
destruct(sender_and_operand en bs tx msg fence first owns previous key Gr0 Q0 SenderSeed)
as(extra & sender & Gr & Operand & SenderCell & SenderQuery).
set(wide:=fun b len=>owns b len \/extra b len).
set(seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/environment_word msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w).
pose proof Gr as(h0 & os0 & fs0 & ws0 & Ptr0 & _ & _ & Bt & Tf & Fm & Mf & _).
assert(BoundTarget:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);reflexivity).
assert(BoundRecipient:w2n(msg+n2w 24)%w=w2n msg+24)by(rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);reflexivity).
assert(FieldSpan:forall a,a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/environment_word msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w ->
w2n fence<=w2n a /\w2n a+8<=w2n msg+176).
{ intros a [->|[->|[Field|[->| ->]]]];[lia|lia|exact(environment_word_bounds en msg fence a (proj1 Env) Field)|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a [W|Fields];[exact(Before a W)|pose proof(FieldSpan a Fields);lia]).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a [W|Fields];[exact(Low a W)|pose proof(FieldSpan a Fields);lia]).
assert(Broad:creation_cold_rows mid tx fence /\registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first wide packet(w2n stop-w2n packet) /\
forall a,seen a ->memory mid a=memory en a).
{ refine(deployable_storage_return input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen en mid val D U P Nib Sponge Bl Origin Root Run Time Room BeforeSeen _ (ex_intro _ key(conj Addr Operand)) _ (conj Gr (proj2 Init)) InitialStorage).
{ intros b len [B|B];left;[left;now apply Included|now right]. }
split.
{ apply(deployable_read_setters en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen (path_mapped _ _ _ _ M Root)).
- intros b len [B|B];left;[left;now apply Included|now right].
- intros a [W|Fields].
+ destruct(Covered a W)as(b & len & R & C);exists b,len;split;[left;now left|exact C].
+ exists fence,(w2n first-w2n fence);split;[left;left;apply Included;right;auto|pose proof(FieldSpan a Fields);unfold contained_word;lia].
- exact(ex_intro _ key(conj Addr Operand)). }
intros body x z v Kind At Ev Cut Reg.
pose proof(reached_trans _ _ _ _ _ _ Root At)as To.
destruct(wrapper_path_nibble input ctxt s0 k lower _ en msg packet body x pl D Origin At Nib)as(nib & Bound & Gap).
pose proof(path_code _ _ (proj1 M) _ _ To)as C.
split.
+ exact(account_witness_mode false body input ctxt s0 k x z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet _ nib v wide
Kind ltac:(left;left;apply Included;left;left;right;right;right;right;right;auto) D To Bound ltac:(lia) ltac:(lia) ltac:(lia) U P Reg Ev Cut).
+ destruct(proj1 Reg)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
intros a W;pose proof(LowSeen a W);pose proof(BeforeSeen a W);pose proof(Fits packet (w2n stop-w2n packet)(or_introl(or_intror(conj eq_refl eq_refl)))).
destruct Kind as[->| ->].
* apply(witness_word_kept x z a v C);[|exact Ev].
apply(initialized_witness_word input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
* apply(witness_word_kept_sr x z a v C);[|exact Ev].
apply(initialized_witness_word_sr input ctxt s0 k x z h nib a lower v D To Ptr Max ltac:(lia) Bound);try assumption;lia.
}
destruct Broad as(AfterStorage & (Final & Cat) & Keep);split.
{ intros _;split.
2:{ split;[|split;[apply(empty_creation_frame en mid msg fence Env);intros a W;exact(Keep a(or_intror(or_intror(or_intror(or_introl W)))))|split;[unfold gas_cell;rewrite(Keep _ (or_intror(or_intror(or_introl eq_refl))));exact Zero|split;[exact(creation_placement_keep en mid msg (Keep _ (or_intror(or_introl eq_refl))) Loc)|];exists sender,wide;split;[unfold gas_cell;rewrite(Keep _ (or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))));exact SenderCell|exact(conj SenderQuery Final)]]]]. exact(creation_journal_run (function_body guestFn_account_deployable) en mid _ log (proj1(path_mapped _ _ _ _ M Root)) ltac:(split;reflexivity) Run InitialNames). }
split;[exact AfterStorage|exists key,extra;split;[|exact(conj Final Operand)]].
unfold gas_cell;rewrite(Keep _ (or_intror(or_introl eq_refl)));exact(Target key Addr). }
split;[split;[|exact Cat]|intros a W;exact(Keep a (or_introl W))].
exact(runtime_table_restriction mid bs tx msg fence first wide owns (fun b len R=>or_introl R) Final).
- destruct(proj2 Seed)as(target & previous & TargetCell & Gr0 & Q0).
destruct(sender_and_operand en bs tx msg fence first owns previous target Gr0 Q0 SenderSeed)
as(key_region & sender & TargetTables & TargetQuery & SenderCell & SenderQuery).
set(protected:=fun b len=>owns b len \/key_region b len).
set(seen:=fun a=>watch a \/a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/environment_word msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w).
pose proof(Sources en mid val packet stop Origin Root Run Time Room Fit Before Named Zero Env Seed Init
target key_region TargetCell TargetTables TargetQuery)as Published.
assert(Protect:forall b len,add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->protected b len).
{ intros b len [B|I];left;[left;now apply Included|now right]. }
pose proof TargetTables as(h0 & os0 & fs0 & ws0 & Ptr0 & _ & _ & Bt & Tf & Fm & Mf & _).
assert(BoundTarget:w2n(msg+n2w 32)%w=w2n msg+32)by(rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);reflexivity).
assert(BoundRecipient:w2n(msg+n2w 24)%w=w2n msg+24)by(rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);reflexivity).
assert(FieldSpan:forall a,a=(msg+n2w 32)%w \/a=(msg+n2w 24)%w \/environment_word msg fence a \/a=(msg+n2w 48)%w \/a=(msg+n2w 16)%w ->
w2n fence<=w2n a /\w2n a+8<=w2n msg+176).
{ intros a [->|[->|[Field|[->| ->]]]];[lia|lia|exact(environment_word_bounds en msg fence a (proj1 Env) Field)|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia]. }
assert(BeforeSeen:forall a,seen a ->w2n a+8<=w2n packet)by(intros a [W|Fields];[exact(Before a W)|pose proof(FieldSpan a Fields);lia]).
assert(LowSeen:forall a,seen a ->w2n pl<=w2n a)by(intros a [W|Fields];[exact(Low a W)|pose proof(FieldSpan a Fields);lia]).
assert(AwaySeen:forall a,seen a ->~(w2n log<=w2n a<w2n log+journal_bytes)).
{ intros a [W|Fields];[exact(Away a W)|pose proof(FieldSpan a Fields)as FieldRange;destruct Bounds as(_ & H & BoArr & ArrTx & _);lia]. }
assert(Saved:forall a,seen a ->exists b len,protected b len /\contained_word b len a).
{ intros a [A|Fields].
- destruct(Covered a A)as(b & len & R & C);exists b,len;exact(conj(or_introl(or_introl R))C).
- exists fence,(w2n first-w2n fence);split;[apply Protect;left;right;auto|pose proof(FieldSpan a Fields);unfold contained_word;lia]. }
assert(BroadKey:creation_key_at_route en bs tx msg fence first protected).
{ exists target,(fun _ _=>False);split;[exact TargetCell|split].
- apply(runtime_table_restriction en bs tx msg fence first protected _);[intros b len [O|[]];exact O|exact TargetTables].
- destruct TargetQuery as(FitK & Words);split;[exact FitK|].
intros a W;destruct(Words a W)as(b & len & O & C);exists b,len;exact(conj(or_introl O)C). }
split;[intro Wrong;discriminate Wrong|].
enough(Broad:registered_heap mid bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet) /\forall a,seen a ->memory mid a=memory en a).
{ destruct Broad as((Gr & Cat) & W);split;[split;[|exact Cat]|intros a K;exact(W a(or_introl K))].
exact(runtime_table_restriction mid bs tx msg fence first protected owns (fun b len O=>or_introl O) Gr). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Nonce:creation_nonce_children_post en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen (fun st=>commit_rows st tx fence)).
{ intros nonce fin v key extra wide NAt NEv NEnd Key Query Nr Cold;split.
2:{ intros u z value Visit Arg R C Ev.
pose proof(reached_trans _ _ _ _ _ _ NAt Visit)as Path.
destruct(creation_journal_reached (function_body guestFn_process_create_message) en _ u log (proj1(path_mapped _ _ _ _ M Root)) ltac:(split;reflexivity) Path Names)as(J & Cap).
destruct Bounds as(Lo & End & Hi & Tx & Lim).
pose proof(proj1 R)as(h & os & fs & warmRows & Ptr & _).
assert(Ready:commit_rows u tx fence).
{ split;[exact(proj1 C)|exists h;exact(conj Ptr(account_row_at_heap u bs tx msg fence first wide fence h (proj1 R) Ptr (proj2 C)))]. }
refine(registered_regular_commit u z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen key value
(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Root Path))(Arg key Key) Query _ Room _ AwaySeen
Lo ltac:(lia) ltac:(lia) ltac:(lia) J Cap R Ready Ev).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b & len & Rb & FitB);exists b,len;exact(conj(or_introl Rb)FitB). }
intros getter z value GAt Arg R ColdG Ev.
pose proof(reached_trans _ _ _ _ _ _ NAt GAt)as Path.
pose proof(reached_return_time _ _ _ _ GAt)as T;rewrite NEv,Ev in T;cbn[snd]in T.
refine(nonce_getter_registered input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop wide seen getter z value key
D U P Nib Sponge Bl Arr Floor _ (reached_trans _ _ _ _ _ _ Root Path) Ev ltac:(lia) Room
(fun a W=>conj(LowSeen a W)(BeforeSeen a W)) _ _ (Arg key Key) Query R ColdG).
- destruct Origin as(site & ls & ret & V & E & Ex & C & N & Hp & Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Path))))))).
- intros b len B;left;exact(Protect b len B).
- intros a W;destruct(Saved a W)as(b & len & Rb & C);exists b,len;exact(conj(or_introl Rb)C). }
set(reg:=fun st:state 64 HostMemory.HostMemory=>registered_heap st bs pl rows n bo arr tx log buf ws dir floor msg fence first protected packet(w2n stop-w2n packet)).
assert(Mark:forall s t,mapped s ->memory_globals s=memory_globals en ->memaddrs s=memaddrs en ->be s=be en ->
(forall key,gas_cell en msg 32=Word key ->has_word s(strlit "target")key) ->
evaluate(discard_call(strlit "mark_account_created")[Var Local(strlit "target")],s)=(None,t) ->
reg s ->marked_creation_target t bs tx msg fence first protected /\reg t /\forall a,seen a ->memory t a=memory s a).
{ intros s t Ms Data Dom Byte Target Eval R.
destruct(mark_creation_target_keeps_query en s t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected
Protect Ms R BroadKey Data Dom Byte Target Eval)as(Cold & NamedKey & KeptKey & Rt & Keep).
split;[exact(conj NamedKey(conj KeptKey(Cold(proj1 Seed))))|].
split;[exact Rt|intros a W;destruct(Saved a W)as(b & len & O & C);exact(Keep b len a O C)]. }
assert(Hashed:creation_hashed_sites en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen).
{ refine(registered_code_writers en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen
(path_mapped _ _ _ _ M Root) _ Names Bounds Room BeforeSeen _ AwaySeen _ (fun u V=>wrapper_path_key input ctxt s0 k lower _ en msg packet _ u D Origin V) KeyEnd _ (or_intror(or_introl eq_refl)) (ex_intro _ target(conj TargetCell TargetQuery)) _).
- exact Protect.
- exact Saved.
- intros extra x out key v Cover Visit Arg Query R Ev Cut.
refine(returning_code_account_read input ctxt s0 k lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop extra seen x out v key
D U P Nib Sponge Bl Arr Floor _ (reached_trans _ _ _ _ _ _ Root Visit) Ev Cut Room
(fun a W=>conj(LowSeen a W)(BeforeSeen a W)) _ _ Arg Query R).
+ destruct Origin as(site & ls & ret & V & E & Ex & C & N & Hp & Earlier);exists site,ls,ret;exact(conj V(conj E(conj Ex(conj C(conj N(conj Hp(reached_trans _ _ _ _ _ _ Earlier Visit))))))).
+ intros b len B;apply Cover,Protect;exact B.
+ intros a W;destruct(Saved a W)as(b & len & Rb & C);exists b,len;exact(conj(Cover _ _ Rb)C).
- intros a [W|Fields];[exact(Scratch a W)|right;pose proof(FieldSpan a Fields)as FieldRange;destruct Bounds as(_ & _ & _ & TxEnd & _);lia].
- destruct Published as((Opened & Replay) & Deposit);split;[split;[|exact Replay]|exact Deposit].
exact(placed_creation_process input ctxt s0 k lower en bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop protected seen
D U P Origin Root (Protect _ _ (or_intror(conj eq_refl eq_refl))) Room Fit BeforeSeen Saved Digit Nib Sponge Bl Arr Floor LowSeen Protect (or_intror(or_intror(or_introl eq_refl))) (or_intror(or_introl eq_refl)) Zero (ex_intro _ target(conj TargetCell TargetQuery)) (or_intror(or_intror(or_intror(or_intror(or_intror eq_refl))))) (ex_intro _ sender(conj SenderCell SenderQuery)) (or_intror(or_intror(or_intror(or_intror(or_introl eq_refl))))) Env (fun a W=>or_intror(or_intror(or_intror(or_introl W)))) AwaySeen Bounds Names (fun s Path Cut=>creation_route_nonce_post en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) protected seen s (fun st=>commit_rows st tx fence)
(path_mapped _ _ _ _ M Root) Named (proj1(proj1 Seed)) Path Cut (Protect _ _ (or_intror(conj eq_refl eq_refl))) Room BeforeSeen
ltac:(intros x y E Q;change(commit_rows(state_frame y)tx fence);now rewrite E)
ltac:(intros x y Ms Data Dom Byte Bound Eval Rx;destruct(Mark x y Ms Data Dom Byte Bound Eval Rx)as(K & Ry & _);exact(conj K Ry))
Nonce (conj TargetTables(proj2 Init))) Replay Opened). }
assert(Calls:creation_call_sites en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen).
{ refine(registered_hash_publication en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)protected seen start
M (declaration_base _ _ _ D) Root _ (Protect _ _ (or_intror(conj eq_refl eq_refl))) ltac:(lia) ltac:(lia) ltac:(lia) _ Hashed).
- left;left;apply Included;left;left;right;right;right;right;right;auto.
- intros a W;pose proof(LowSeen a W);pose proof(BeforeSeen a W);lia. }
refine(placed_registered_return en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet
(w2n stop-w2n packet) protected seen mid val (path_mapped _ _ _ _ M Root) Run Time
(Protect _ _ (or_intror(conj eq_refl eq_refl))) Room BeforeSeen _ _ Named (proj1(proj1 Seed)) Mark (forget_nonce_post en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet (w2n stop-w2n packet) protected seen (fun st=>commit_rows st tx fence) Nonce) Calls (conj TargetTables(proj2 Init))).
+ exact(Qz3de.installed_frame_words input ctxt s0 k Qz1e.entry_call _ en _ D Root (or_introl eq_refl)).
+ intros s t fr Visit Exec;pose proof(reached_return_time _ _ _ _ Visit)as T;change(clock(snd(evaluate(function_body guestFn_process_create_message,en)))<=clock(snd(evaluate(Qz1da.process_body,s))))in T;rewrite Run,Exec in T;cbn[snd]in T.
refine(Qz897.wrapper_frame_record start s t _ fr lower M (Qz450.declaration_base _ _ _ D)
_ _ (or_introl eq_refl) (reached_trans _ _ _ _ _ _ Root Visit) Exec ltac:(lia)).
* intros a x f args b ls sh Ok At Here Enter Cut Arena;exact(U a x f args b ls sh Ok At Here Enter ltac:(lia) Arena).
* intros tag x scratch frame At Cut S A;exact(P tag x scratch frame At ltac:(lia) S A).

Qed.
End Qz2e3e.

Module Qz2e3f.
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
Import Qz318 Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qz2ac Qzfe6 Qzfe7 Qz600 Qz5bf Qz333 Qz5be Qz3ae Qz3ac Qz3ab Qz631.
Import Qz31f Qz327 Qzfe8.
Import Qzfea Qz895 Qz382 Qz173.
Import Qzfda Qz8c Qz9e Qz17c Qz3b3 Qz5fa.
Import Qze6.
Import Qz68 Qzfed Qz1644 Qz615.
Import Qz2a85 Qz1114 Qz628 Qz630 Qzfe4.
Import Qz3b8 Qz4f9 Qz40 Qz174 Qz5fb.
Example settled_output_route:unique_route[binding_tail](decl_name "used_before_refund")invoke_message message_continuation.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem reached_settlement_floor {F}(start s:state 64 F) lower bo:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start(lower+1) ->
saved_pair_words Qz1e.entry_call start(lower+1) ->reached Qz1e.entry_call start message_continuation s ->
lower<=clock s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
exists out,has_word s(strlit "out")out /\w2n bo+88<=w2n out /\w2n out+96<=dimword 64 /\pointer_property(above_floor(w2n out+96))s.
Proof.
intros M B Prior Saved Site Time Name.
destruct(recover_route _ _ _ _ _ _ settled_output_route (proj1 M) Site)as(c & At & q & u & [= <-] & Edge & _ & <-).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(installed_binding_edge _ _ _ _ _ _ _ _ c u settled_output_route C Edge)as(pc & ls & rt & val & z & Entry & Returned & ->).
pose proof Entry as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "process_message_call")=Some([(strlit "msg",One)],(message_wrapper,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(en:=set_locals ls(dec_clock c))in *.
assert(W:reached Qz1e.entry_call start message_wrapper en)by(eapply reached_child;[exact At|eapply bound_run;exact Entry]).
destruct(message_buffer_allocated en z val C Returned)as(out & -> & Heap & Room).
destruct(returned_message_after_block_record start en z lower out M B Prior Saved W Time Returned)as(b & Hb & Gap & Fit).
change(FLOOKUP(globals z)(strlit "bo")=Some(ValWord bo))in Name;rewrite Name in Hb;injection Hb as <-.
pose proof(message_wrapper_consumes_clock _ _ _ Returned)as Earlier.
destruct(block_record_before_message start en (lower+1) M B Prior Saved W ltac:(change(lower<=clock z)in Time;lia))as(b & h & _ & Hp & _ & Top).
rewrite Heap in Hp;injection Hp as <-.
exists out;split;[apply bind_same|split;[exact Gap|split;[exact Fit|exact(returned_message_heap_floor en z out C Heap Top Returned)]]].
Qed.
End Qz2e3f.

Module Qz2e40.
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
Import Qz318 Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qz2ac Qz173 Qzfe6 Qzfe7 Qz600 Qz5bf Qz333 Qz5be Qz3ae Qz3ac Qz3ab Qz631.
Import Qz31f Qz327.
Import Qzfea Qz1d0.
Import Qzfeb Qzfec Qzfda Qz876 Qz32a Qz44a Qz64 Qz4f9 Qz31b.
Import Qz1058 Qz2e3f Qzfed Qzfe8 Qz1d7a.
Theorem reached_stable_destination {F}(s u:state 64 F) (out:word 64):
mapped s ->pointer_property(above_floor(w2n out+96))s ->
reached receipt_prefix s stable_element_store u ->
exists dst,eval u(log_index_address(strlit "stable_lp"))=Some(ValWord dst) /\w2n out+96<=w2n dst.
Proof.
intros M Floor At.
destruct stable_element_paths as(Closed & Root & Bad & Shapes & Ex).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Root Bad At)as(p & x & Read & Seen & Path).
pose proof(reached_selected _ _ _ _ _ (proj1 M) Seen Read)as Member.
pose proof(in_map read_signature _ _ Member)as Shape;rewrite Shapes in Shape.
assert(Eq:read_signature p=stable_signature)by(destruct Shape as[<-|[<-|[]]];reflexivity).
destruct(stable_read_spine _ Eq)as(rest & -> & Off).
destruct(reach_first _ _ _ _ Path)as[(E & _)|(q & y & E & Next)];[discriminate E|];inversion E;subst.
match goal with V:eval x stable_ptr_read=Some ?val |- _=>
destruct(stable_buffer_read s x out _ val M Floor Seen V)as(data & -> & Older & Hi) end.
destruct(reach_first _ _ _ _ Next)as[(E0 & _)|(q & z & E0 & R0)];[discriminate E0|];inversion E0;subst.
{ pose proof(excluded_reach _ _ Ex zero_log_index (set_var(strlit "stable_lp")(ValWord data)x) _ _ ltac:(exact(path_code _ _ (proj1 M) _ _ Seen)) eq_refl R0)as X;discriminate X. }
match goal with Zero:evaluate(zero_log_index,_)=(None,?z) |- _ =>
destruct(assignment_state _ _ _ _ Zero)as(v & [= <-] & ->) end.
destruct(reach_first _ _ _ _ R0)as[(E1 & _)|(q & w & E1 & R1)];[discriminate E1|];inversion E1;subst.
- lazymatch type of R1 with reached stable_copy_loop ?st _ _=>assert(Init:stable_cursor st data)end.
{ exists 0;split;[apply bind_other;[discriminate|apply bind_same]|split;[apply bind_same|pose proof(w2n_lt data);lia]]. }
lazymatch type of Init with stable_cursor ?st _=>destruct(reachable_stable_cursor st _ data _ (path_mapped _ _ _ _ M Seen) Init R1)as(i & D & I & Fit) end.
exists(data+n2w(i*8))%w;split;[exact(log_index_value u _ data i D I)|rewrite frame_slot_offset by lia;lia].
- exfalso;lazymatch type of R1 with reached ?tail ?st _ _ =>
pose proof(excluded_reach _ _ Ex tail st stable_element_store u
ltac:(eapply child_code;[|exact E1];exact(path_code _ _ (proj1 M) _ _ Seen)) Off R1)as X;discriminate X end.
Qed.
End Qz2e40.

Module Qz2e41.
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
Import Qz318 Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qz2ac Qzfe6 Qzfe7 Qz600 Qz5bf Qz333 Qz5be Qz3ae Qz3ac Qz3ab Qz631.
Import Qz31f Qz327 Qzfe8.
Import Qz895 Qz382 Qz173.
Import Qzfda Qz8c Qz9e Qz17c Qz3b3 Qz5fa.
Import Qze6.
Import Qz68 Qzfed Qz1644 Qz615.
Import Qz2e40 Qzfec Qzfea Qz1058 Qz1d7a Qz2e3f.
Lemma receipt_list_before_output {F}(s:state 64 F) (out:word 64) frame p args:
(forall a,cells frame a ->w2n a+8<=w2n out) ->
mapped s -> pointer_property(above_floor(w2n out+96))s ->
calls_here p (strlit "lst_new") args ->
preserves_invocation receipt_prefix s (fun st=>holds frame(memory st)) p (strlit "lst_new") args.
Proof.
intros Low M Floor Here.
intros u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP guest_table(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(function_body guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(path_code _ _ (proj1 M) _ _ At)as Cu;pose proof Enter as(vs & A & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
set(en:=set_locals ls(dec_clock u))in *.
assert(Re:reached receipt_prefix s (function_body guestFn_lst_new)en).
{ eapply reached_child;[exact At|];destruct p;cbn [calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct(observed_output_floor _ _ _ _ _ _ factory_excludes_heap_primitives (proj1 M) receipt_heap_track Floor Re eq_refl)as(hp & Heap & Old & Limit).
apply(holds_local frame (memory en)(memory v));[|exact Live].
intros a Owned;exact(fresh_list_keeps_cell en v hp r a (path_mapped _ _ _ _ M Re) Heap Limit
ltac:(pose proof(Low a Owned);lia) E).
Qed.

Theorem settlement_existing_writers {F}(s:state 64 F) (out:word 64) frame:
mapped s ->pointer_property(above_floor(w2n out+96))s ->
(forall a,cells frame a ->w2n a+8<=w2n out) ->noncounter_receipt_sites s frame ->
(forall p,List.In p(invariant_sites receipt_leaf receipt_prefix) ->receipt_store p=true ->receipt_block_store p=false ->
preserves_phrase receipt_prefix s (fun st=>holds frame(memory st))p) /\
(forall p f args,List.In p(invariant_sites receipt_leaf receipt_prefix) ->receipt_mutator f=true ->calls_here p f args ->
preserves_invocation receipt_prefix s (fun st=>holds frame(memory st))p f args).
Proof.
intros M Floor Older (Writes & Calls);split.
- intros p In Store Counter;destruct(classical_dec(p=stable_length_write))as[->|Other].
+ intros u r v At Live Run Flow;destruct(stable_binding_pointer s u out M Floor At)as(hp & Ptr & Bound & Cap).
apply(holds_local frame (memory u));[|exact Live]. intros a Own;pose proof(Older a Own)as Earlier.
refine(proj2(proj2(mapped_store_effect_before u v _ _ _ a r (path_mapped _ _ _ _ M At)
(increment_eval _ _ _ (n2w 8) Ptr) _ Run))).
rewrite frame_slot_offset by(change(w2n hp<=2952790016)in Cap;change(dimword 64)with 18446744073709551616;lia);lia.
+ destruct(classical_dec(p=stable_element_store))as[->|NotCopy];[|exact(Writes p In Store Other NotCopy Counter)].
intros u r v At Live Run Flow;destruct(reached_stable_destination s u out M Floor At)as(dst & Addr & Bound).
apply(holds_local frame (memory u));[|exact Live]. intros a Own;pose proof(Older a Own)as Earlier.
exact(proj2(proj2(mapped_store_effect_before u v _ _ dst a r (path_mapped _ _ _ _ M At) Addr ltac:(lia) Run))).
- intros p f args In Writer Here;destruct(classical_dec(f=strlit "lst_new"))as[->|Other];[exact(receipt_list_before_output s out frame p args Older M Floor Here)|exact(Calls p f args In Writer Other Here)].
Qed.
End Qz2e41.

Module Qz2e42.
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
Import Qz318 Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qz2ac Qz173 Qzfe6 Qzfe7 Qz600 Qz5bf Qz333 Qz5be Qz3ae Qz3ac Qz3ab Qz631.
Import Qz31f Qz327 Qzfe8.
Import Qzfea Qz1d0.
Import Qz1057 Qz1058 Qzef.
Import Qz1059 Qz105d Qz105a Qz876 Qz32a Qz4a6 Qz2a9 Qz4f9 Qz15ea.
Import Qz8c Qzd4 Qz1c5 Qz4a.
Local Opaque gas_load.
Lemma receipt_field_value {F} high (s:state 64 F) j dst:
has_word s(strlit "index")(n2w j) ->eval s(receipt_field_address high)=Some(ValWord dst) ->
exists bo arr,FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\gas_cell s bo 32=panSem.Word arr /\
dst=(arr+n2w(16*j+(if high then 8 else 0)))%w.
Proof.
intros Id V;destruct high;cbn [receipt_field_address List.app eval extra.OPT_MMAP] in V;rewrite Id in V;
destruct(eval s(gas_load(strlit "bo")32))as[[[a]|xs|nm xs]|]eqn:A;try discriminate V.
all:destruct(output_read_pointer _ _ _ A)as(bo & Bo & Cell);exists bo,a;split;[exact Bo|split;[exact Cell|]].
- change(Some(ValWord(a+((n2w j*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord dst))in V.
rewrite (proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w in V;injection V as <-;replace(16*j)with(j*16)by lia;reflexivity.
- change(Some(ValWord(a+((n2w j*n2w 16)+n2w 0))%w)=Some(ValWord dst))in V.
rewrite (proj1 WORD_ADD_0),word_mul_n2w in V;injection V as <-;replace(16*j+0)with(j*16)by lia;reflexivity.
Qed.
End Qz2e42.

Module Qz2e43.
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


Import Qz8c Qzfed Qzc5a.
Example receipt_keeps_block_name:keeps_key(strlit "bo")outside_block_callers receipt_prefix=true.
Proof. vm_compute;reflexivity. Qed.
End Qz2e43.

Module Qz2e44.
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
Example field_store_sites:guest_sites field_store_mark receipt_prefix=
[panLang.Store(receipt_field_address false)(receipt_field_source false);panLang.Store(receipt_field_address true)(receipt_field_source true);
panLang.Store(receipt_field_address false)(receipt_field_source false);panLang.Store(receipt_field_address true)(receipt_field_source true)].
Proof. vm_compute;reflexivity. Qed.
Lemma field_site_shape {F}(s w:state 64 F) a e:code s=guest_table ->reached receipt_prefix s (panLang.Store a e) w ->
field_store_mark(panLang.Store a e)=true ->exists high,a=receipt_field_address high /\e=receipt_field_source high.
Proof.
intros C At Mark;pose proof(reached_selected field_store_mark receipt_prefix s w _ C At Mark)as I.
rewrite field_store_sites in I;destruct I as[E|[E|[E|[E|[]]]]];injection E as <- <-;
[exists false|exists true|exists false|exists true];auto.
Qed.
(* Field destinations: both field stores read the caller's index j<n, and the published array
   lies above the block record and below the message output. *)
Lemma field_destinations_from_room {F}(caller:state 64 F)(bo arr out:word 64)(j n:N):
code caller=guest_table ->FLOOKUP(globals caller)(strlit "bo")=Some(ValWord bo) ->has_word caller(strlit "index")(n2w j) ->j<n ->
w2n bo+88<=w2n arr ->w2n arr+16*n+16<=w2n out ->field_destinations caller bo arr.
Proof.
intros C Bo Id Count Above Room a e w dst At Mark Fw D.
destruct(field_site_shape caller w a e C At Mark)as(high & -> & ->).
assert(Iw:has_word w(strlit "index")(n2w j))by(unfold has_word;rewrite(reached_receipt_index high caller w C At);exact Id).
destruct(receipt_field_value high w j dst Iw D)as(b & p & B & Cell & ->).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ C receipt_keeps_block_name At)),Bo in B.
injection B as <-;unfold gas_cell in Cell;unfold field_word in Fw;rewrite Fw in Cell;injection Cell as <-.
intro E;apply(f_equal w2n)in E;pose proof(w2n_lt out)as Top.
destruct high;rewrite !frame_slot_offset in E by lia;lia.
Qed.






(* The receipt array addresses of the matched transaction, with the published array word carried
   from after_receipt_array through the factories, first_system_site (window A), the message
   wrapper (window B) and the receipt prefix (window C, with field_destinations discharged). *)
End Qz2e44.

Module Qz2e45.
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
Import Qz318 Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qz2ac Qzfe6 Qzfe7 Qz600 Qz5bf Qz333 Qz5be Qz3ae Qz3ac Qz3ab Qz631.
Import Qz31f Qz327 Qzfe8.
Import Qz895 Qz382 Qz173.
Import Qzfda Qz8c Qz9e Qz17c Qz3b3 Qz5fa.
Import Qze6.
Import Qz68 Qzfed Qz1644 Qz615.
Import Qz2e40 Qzfec Qzfea Qz1058 Qz1d7a Qz2e3f.
Import Qz2e43 Qzfeb Qz2e42 Qz105a Qz105d Qz105c Qz2e44 Qz160b Qz1059 Qz15eb.
Definition receipt_fields_separate {F}(s:state 64 F) frame:=forall high u dst,
reached receipt_prefix s (Store(receipt_field_address high)(receipt_field_source high))u ->
eval u (receipt_field_address high)=Some(ValWord dst) ->forall a,cells frame a ->a<>dst.
Theorem receipt_log_and_array_stores {F}(s:state 64 F) frame:
code s=guest_table ->receipt_fields_separate s frame ->receipt_vector_slots s frame ->
forall p,List.In p(invariant_sites receipt_leaf receipt_prefix) ->receipt_store p=true ->p<>stable_length_write ->
p<>stable_element_store ->receipt_block_store p=false ->preserves_phrase receipt_prefix s(fun st=>holds frame(memory st))p.
Proof.
intros C Fields Slots p In Store Length Element Counter.
assert(L:stable_write_mark p=false)by(destruct(stable_write_mark p)eqn:Test;[apply stable_store_syntax in Test;contradiction|reflexivity]).
assert(El:stable_element_mark p=false).
{ destruct(stable_element_mark p)eqn:Test;[|reflexivity].
assert(J:List.In p(filter stable_element_mark(invariant_sites receipt_leaf receipt_prefix)))by(apply filter_In;auto).
rewrite(proj2 remaining_stores_checked)in J;destruct J as[<-|[]];contradiction. }
assert(J:List.In p(filter direct_receipt_store(invariant_sites receipt_leaf receipt_prefix))).
{ apply filter_In;split;[exact In|unfold direct_receipt_store;now rewrite Store,Counter,L,El]. }
rewrite(proj1 remaining_stores_checked)in J;apply in_map_iff in J as([a e] & <- & Member).
intros u r v At Live Run Flow;cbn [fst snd]in *.
apply(holds_local frame (memory u)(memory v));[|exact Live];intros addr Own.
rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run.
destruct(eval u a)as[[[dst]| |]|]eqn:A;try solve[injection Run as _ <-;reflexivity].
destruct(eval u e)as[value|]eqn:V;[|injection Run as _ <-;reflexivity].
destruct(remaining_receipt_store_shape s u a e value C At Member V)as[w ->].
cbn [ValWord flatten mem_stores]in Run;unfold mem_store in Run.
destruct(classical_dec (pred_set.IN dst (memaddrs u)));injection Run as _ <-;[|reflexivity].
cbn [set_memory memory];rewrite combin.APPLY_UPDATE_THM.
destruct(decide _)as[Eq|Ne];[|reflexivity].
assert(Ne:addr<>dst).
{ destruct Member as[H|[H|[H|[H|[]]]]];injection H as <- <-.
- exact(Fields false _ _ At A addr Own).
- exact(Fields true _ _ At A addr Own).
- exact(pushed_destination_separate false s u frame dst C Slots At A addr Own).
- exact(pushed_destination_separate true s u frame dst C Slots At A addr Own). }
congruence.
Qed.
End Qz2e45.

Module Qz2e46.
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
(* The receipt array word bo+32 from the message return to either receipt field store. *)
Import Qz160b Qz160c Qz2e45 Qz105c.
Lemma receipt_encoder_window {F}(s:state 64 F) (out:word 64) frame p args:
mapped s ->pointer_property(above_floor(w2n out+96))s ->receipt_sponge s out ->
frame_window frame (w2n sponge_frontier)(w2n out) ->calls_here p (strlit "encode_receipt") args ->
preserves_invocation receipt_prefix s (fun st=>holds frame(memory st))p (strlit "encode_receipt") args.
Proof.
intros M Floor Sponge Window Here u b ls rt r v At Live Enter E Done.
assert(Fn:FLOOKUP guest_table(strlit "encode_receipt")=Some([(strlit "tx_type",One);(strlit "succeeded",One);(strlit "cumulative_gas",One);(strlit "logs",One)],(function_body guestFn_encode_receipt,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_code _ _ (proj1 M) _ _ At)as Cu;pose proof Enter as(vs & A & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
assert(Re:reached receipt_prefix s (function_body guestFn_encode_receipt)(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|];destruct p;cbn [calls_here]in Here;try contradiction;destruct Here as[-> ->];
first[eapply called_run;exact Enter|eapply bound_run;exact Enter]. }
destruct r as [[| | | |rv|tag err|ev]|];try contradiction.
- destruct(encoder_entry_heap s out M Floor _ Re)as(hp & H & Low & Hi).
pose proof(encoder_entry_layout s M _ Re (proj2 Sponge))as Actual.
apply(holds_local frame (memory(set_locals ls(dec_clock u))));[|exact Live].
intros a Owned;destruct(Window a Owned)as(Bottom & Top).
exact(encoded_receipt_frame _ v hp _ _ _ rv (path_mapped _ _ _ _ M Re) H Hi Actual E a Bottom ltac:(lia)).
- change(tag=strlit "EvmErr")in Done;subst tag.
exfalso;exact(encoder_no_error u args ls rt err v Cu Enter E).
Qed.
Theorem receipt_mutations_and_fields {F}(s:state 64 F) (out:word 64) frame:
mapped s ->pointer_property(above_floor(w2n out+96))s ->receipt_sponge s out ->
frame_window frame (w2n sponge_frontier)(w2n out) ->receipt_fields_separate s frame ->receipt_vector_slots s frame ->
(forall p f args,List.In p(invariant_sites receipt_leaf receipt_prefix) ->(f=strlit "create_ether" \/f=strlit "clear_account_preserving_balance") ->
calls_here p f args ->preserves_invocation receipt_prefix s(fun st=>holds frame(memory st))p f args) ->
noncounter_receipt_sites s frame.
Proof.
intros M Floor Sponge Window Fields Slots Mutators;split;[exact(receipt_log_and_array_stores s frame (proj1 M) Fields Slots)|].
intros p f args In Writer Other Here;unfold receipt_mutator,receipt_writers in Writer.
apply existsb_exists in Writer as(k & K & Eq);apply bool_decide_spec in Eq;subst f.
change(List.In k [strlit "create_ether";strlit "lst_new";strlit "encode_receipt";strlit "lst_push";strlit "clear_account_preserving_balance"])in K.
destruct K as[<-|[<-|[<-|[<-|[<-|[]]]]]].
- exact(Mutators _ _ _ In (or_introl eq_refl) Here).
- contradiction.
- exact(receipt_encoder_window s out frame p args M Floor Sponge Window Here).
- exact(receipt_push_invocation s frame p args (proj1 M) Slots In Here).
- exact(Mutators _ _ _ In (or_intror eq_refl) Here).
Qed.
End Qz2e46.

Module Qz2e47.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz18 Qz378 Qz81 Qze1 Qz5 Qzfed Qz2e41 Qz1d7a Qz1644 Qz67 Qz4a Qz17c Qzfda Qzfe6 Qz615 Qz479 Qz333 Qz5be Qz31e Qz8c Qz2ac Qz3ac Qze6 Qz600 Qz54 Qz2e46 Qz106c Qz160c Qz105c Qz44f Qz2e45 Qz105d Qz1609.
Open Scope N_scope.
Local Opaque evaluate.




Definition older_receipt_field_accounts {F}(s:state 64 F) frame :=
receipt_fields_separate s frame /\
forall p f args,List.In p(invariant_sites receipt_leaf receipt_prefix) ->
(f=strlit "create_ether" \/f=strlit "clear_account_preserving_balance") ->
calls_here p f args ->preserves_invocation receipt_prefix s(fun st=>holds frame(memory st))p f args.
End Qz2e47.

Module Qz2e48.
Import Qz378.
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

Import Qz1643 Qz1128 Qz1044 Qz1043 Qz710 ProtectedGlobal Qz2b5 Qz17c Qz51 Qz50.
Local Abbreviation body:=(function_body guestFn_lst_push).
Import Qz1650.
Definition receipt_read_set {F}(s:state 64 F)(hp:word 64) bs pl rows n bo arr cell(read:word 64->Prop):Prop:=
(forall a,read a ->w2n a+8<=w2n hp) /\ read(bo+n2w 64)%w /\
forall(t:state 64 F)top,heap_ptr_at t top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,read a ->memory t a=memory s a) ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
prior_withdrawal_catalog t bo arr pl rows n bs cell.




Definition separated_receipt_vector {F}(s:state 64 F)l bs pl rows n bo arr cells:=
exists hp data count cap,heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\16*cap<dimword 64 /\count<=cap /\
vector_words s l data count cap /\forall c,cells c ->exists read,
receipt_read_set s hp bs pl rows n bo arr c read /\
(forall off,List.In off [0;8;16] ->~read(l+n2w off)%w) /\
(count<cap ->~read(data+n2w count*n2w 8)%w).
End Qz2e48.

Module Qz2e49.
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

Import Qz104d Qz32b Qz31f Qz318 Qz1c3 Qzfdf Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz4a.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz193b Qz193c Qz105c Qz105e Qz1043 Qz1044 Qz1058 Qz710 Qzfeb.

Import Qz193d Qz104c Qzfe9.
Import Qz1947 Qz1946 Qz1128 Qz184 Qz1af.
Import Qz1948 Qz40 Qz2d2 Qz69f.
Import Qz1c Qz1c5 Qz64.
Import Qz1949 Qz1371.
Import Qz2e48 Qz1393 Qz194a ProtectedGlobal Qz2b5 Qz17c Qz51 Qz378.
Example raw_row_catalog_globals:forallb(fun k=>call_global_check k(preserves_key k 5)raw_log_row)decoder_catalog_globals=true.
Proof. vm_compute;reflexivity. Qed.

Lemma receipt_read_set_transport {F}(s t:state 64 F)hp top bs pl rows n bo arr cell read:
receipt_read_set s hp bs pl rows n bo arr cell read ->w2n hp<=w2n top ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,read a ->memory t a=memory s a) ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
receipt_read_set t top bs pl rows n bo arr cell read.
Proof.
intros(Below & Count & Frame) Grow D B W K;split;[intros a R;specialize(Below a R);lia|split;[exact Count|]].
intros u stop H Range Du Bu Wu Ku;apply(Frame u stop H ltac:(lia)(eq_trans Du D)(eq_trans Bu B)).
- intros a R;exact(eq_trans(Wu a R)(W a R)).
- intros k In;exact(eq_trans(Ku k In)(K k In)).
Qed.

Definition raw_catalog_storage {F}(s:state 64 F)bo arr pl rows n bs cell l (read:footprint):=
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) /\leaf_table_slot s bo 40 l /\
read(bo+n2w 40)%w /\vector_storage_frame s l read /\
exists hp,heap_ptr_at s hp /\receipt_read_set s hp bs pl rows n bo arr cell read.

Lemma raw_row_heap_growth {F}(s t:state 64 F)bo l read hp:
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->leaf_table_slot s bo 40 l ->
vector_storage_frame s l read ->heap_ptr_at s hp ->evaluate(raw_log_row,s)=(None,t) ->
exists top,heap_ptr_at t top /\w2n hp<=w2n top.
Proof.
intros M Bo (Dom & Ptr) (old & data & count & cap & H & Words & Pos & Size & Head & (End & Limit) & _) Hp Run.
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
destruct(normal_bind _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & rv & z & u & Args & Look & Call & Tail & ->).
assert(Enter:Qz81.entry_call s(strlit "lst_push")(receipt_list_args false)pc ls rt).
{ exists vs;split;[exact Args|split;[exact Look|exact(normal_bind_clock _ _ _ _ _ _ _ Run)]]. }
destruct(seq_done _ _ _ _ Tail)as(mid & Store & Step).
destruct(receipt_push_entry false s pc ls rt (proj1 M) Enter)as(actual & Operand & -> & Eq).
pose proof(read_stored_scalar s _ _ _ (gas_address_eval s _ _ _ Bo) Dom Ptr)as Read.
change(eval s(gas_load(strlit "bo")(list_slot_offset false))=Some(ValWord l))in Read;rewrite Operand in Read;injection Read as ->.
rewrite Eq in Call;destruct Words as(Base & Len & K).
assert(Fit:16*cap<dimword 64)by(change(w2n heap_limit)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(pushed_list_frontier (log_push_entry s l) z l hp count cap 8 rv M Hp Limit ltac:(lia) Size ltac:(lia)
eq_refl eq_refl Len K Call)as(Frontier & Gain).
destruct(assignment_state _ _ _ _ Step)as(value & _ & ->).
set(stop:=if count<?cap then hp else heap_next hp(n2w(8*cap*2)))in *.
exists stop;split;[unfold heap_ptr_at;change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord stop));rewrite(proj2(store_keeps_bindings _ _ _ _ Store));exact Frontier|lia].
Qed.

Theorem raw_row_catalog_storage {F}(s t:state 64 F)bo arr pl rows n bs cell l read:
mapped s ->raw_catalog_storage s bo arr pl rows n bs cell l read ->
evaluate(raw_log_row,s)=(None,t) ->raw_catalog_storage t bo arr pl rows n bs cell l read.
Proof.
intros M (Bo & Slot & R & Live & hp & H & Reads) Run.
destruct(raw_row_heap_growth s t bo l read hp M Bo Slot Live H Run)as(top & T & Grow).
destruct(raw_log_row_separated s t bo l read M Bo Slot Live Run)as(New & Keep).
assert(Keys:forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof raw_row_catalog_globals as All;rewrite forallb_forall in All.
exact(full_globals_sound k _ (preserves_key_sound k 5) raw_log_row (All k In)s t _ (proj1 M) Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[rewrite Keys by(unfold decoder_catalog_globals;cbn;tauto);exact Bo|split].
- destruct Slot as(Dom & V);split;[now rewrite D|unfold gas_cell;rewrite Keep by exact R;exact V].
- split;[exact R|split;[exact New|exists top;split;[exact T|exact(receipt_read_set_transport s t hp top bs pl rows n bo arr cell read Reads Grow D B Keep Keys)]]].
Qed.
End Qz2e49.

Module Qz2e4a.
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

Import Qz104d Qz32b Qz31f Qz318 Qz1c3 Qzfdf Qz50 Qz8c Qzd4 Qz44f Qz330 Qz44a Qzfda Qz4a.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz41a Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz600 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qzfec Qzfea Qz64e.
Import Qz1453 Qz9e Qz18de Qz18df Qze0 Qz54.
Import Qz1454 Qz1938 Qz1939 Qz193a Qzbb3 Qzbb4 Qz1906 Qz18d5 Qz18d7 Qzb5b.
Import Qz144e Qz18b6 Qz770 Qzded Qz74 Qz150.

Import Qz193b Qz193c Qz105c Qz105e Qz1043 Qz1044 Qz1058 Qz710 Qzfeb.

Import Qz193d Qz104c Qzfe9.
Import Qz1947 Qz1946 Qz1128 Qz184 Qz1af.
Import Qz1948 Qz40 Qz2d2 Qz69f.
Import Qz1c Qz1c5 Qz64.
Import Qz1949 Qz1371.
Import Qz2e48 Qz1393 Qz194a ProtectedGlobal Qz2b5 Qz17c Qz51 Qz378.
Import Qz2e49 Qz194b Qz194c Qz5f3.
Definition receipt_catalog_pair {F}(s:state 64 F)bo arr pl rows n bs c raw stable read:=
raw_catalog_storage s bo arr pl rows n bs c raw read /\leaf_table_slot s bo 72 stable /\
vector_storage_frame s raw(receipt_vector_cells bo stable) /\vector_storage_frame s stable read.

Lemma raw_row_catalog_pair {F}(s t:state 64 F)bo arr pl rows n bs c raw stable read:
mapped s ->receipt_catalog_pair s bo arr pl rows n bs c raw stable read ->
evaluate(raw_log_row,s)=(None,t) ->receipt_catalog_pair t bo arr pl rows n bs c raw stable read.
Proof.
intros M (Raw & Slot & Peer & Stable) Run.
pose proof(raw_row_catalog_storage s t bo arr pl rows n bs c raw read M Raw Run)as New.
destruct Raw as(Bo & RawSlot & _ & Vec & hp & H & _).
destruct(raw_row_heap_growth s t bo raw read hp M Bo RawSlot Vec H Run)as(top & Top & Grow).
destruct(raw_log_row_separated s t bo raw _ M Bo RawSlot Peer Run)as(Next & Keep).
assert(Credit:allocated_through(w2n hp)(globals t)).
{ destruct Next as(last & data & count & cap & L & _ & _ & _ & _ & (_ & Limit) & _).
unfold heap_ptr_at in L,Top;rewrite Top in L;injection L as <-;exists top;auto. }
split;[exact New|split;[split|split]].
- rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact(proj1 Slot).
- unfold gas_cell;rewrite Keep by(right;left;reflexivity);exact(proj2 Slot).
- exact Next.
- apply(transport_vector_frame s t stable read hp Stable H Credit).
intros off In;apply Keep;right;right;exists off;auto.
Qed.

Theorem raw_loop_catalog_pair {F}(s t:state 64 F)bo arr pl rows n bs c raw stable read:
mapped s ->receipt_catalog_pair s bo arr pl rows n bs c raw stable read ->
evaluate(raw_log_loop,s)=(None,t) ->receipt_catalog_pair t bo arr pl rows n bs c raw stable read.
Proof.
intros M Live Run.
set(I:=fun u:state 64 F=>mapped u /\receipt_catalog_pair u bo arr pl rows n bs c raw stable read).
enough(Final:I t)by exact(proj2 Final).
refine(normal_while_invariant I _ raw_log_row eq_refl _ _ s t (conj M Live) Run).
- intros u Inv;exact Inv.
- intros u z (Mu & Pair) E;exact(conj(mapped_preserved _ _ _ _ E Mu)(raw_row_catalog_pair u z _ _ _ _ _ _ _ _ _ _ Mu Pair E)).
Qed.
End Qz2e4a.

Module Qz2e4b.
Import Qz8c Qz1393.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz1644 Qz29c Qz175 Qz17c ProtectedGlobal Qz17b Qz1617 Qz1615 Qz8de Qz67.
Import extra.
Import Qz109c Qz1645 Qz55 Qz18 Qz31e Qz4f5 Qz56 Qz1e Qzfed Qz615 Qz477 Qz1059.

Import Qz1646 Qzfe7 Qz319 Qz2db Qz5be Qz7c1 Qz3ab Qz473 Qz4a.
Import Qz1647 Qz1608 Qz41a Qz44f Qz160b Qz1609 Qz1069.

Import Qz164b Qz164c Qz105a Qz106c Qzfe6 Qz479 Qzfea Qzfec.
Import Qze6 Qz60c Qz44e.
Local Abbreviation encoder:=(function_body guestFn_encode_receipt).
Import Qz164d Qz161b Qz1197 Qzfc Qz1059 Qz164b Qz1058.
Import Qz164e Qz1068 Qz105d Qz105b Qzfe7 Qz1069 Qz105c.
Import Qz1044 Qz164f.
Import Qz1650 Qz16d Qz8c Qz1643 Qz105a.

Import Qz60c.
Definition push_unit stable tail:=DecCall(list_slot_name stable) One(strlit "lst_push")(receipt_list_args stable)(Seq(pushed_store stable)tail).
Definition vector_tail stable:=match filter push_command(invariant_sites receipt_leaf(receipt_part stable))with
|[DecCall _ _ _ _ (Seq _ q)]=>q|_=>Skip end.






Definition residual_field_stores:=List.firstn 2 Qz164d.residual_stores.
End Qz2e4b.

Module Qz2e4c.
Import Qz2e48.
Import Qz8c Qz1393.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz1644 Qz29c Qz175 Qz17c ProtectedGlobal Qz17b Qz1617 Qz1615 Qz8de Qz67.
Import extra.
Import Qz109c Qz1645 Qz55 Qz18 Qz31e Qz4f5 Qz56 Qz1e Qzfed Qz615 Qz477 Qz1059.

Import Qz1646 Qzfe7 Qz319 Qz2db Qz5be Qz7c1 Qz3ab Qz473 Qz4a.
Import Qz1647 Qz1608 Qz41a Qz44f Qz160b Qz1609 Qz1069.

Import Qz164b Qz164c Qz105a Qz106c Qzfe6 Qz479 Qzfea Qzfec.
Import Qze6 Qz60c Qz44e.
Local Abbreviation encoder:=(function_body guestFn_encode_receipt).
Import Qz164d Qz161b Qz1197 Qzfc Qz1059 Qz164b Qz1058.
Import Qz164e Qz1068 Qz105d Qz105b Qzfe7 Qz1069 Qz105c.
Import Qz1044 Qz164f.
Import Qz1650 Qz16d Qz8c Qz1643 Qz105a.
Import Qz2e4b Qz164a Qz1648 Qz1645 Qz18 Qz60c Qz479.
Section Walk.
Context {F:Type}(stable:bool)(caller x:state 64 F)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation root:=(receipt_part stable).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).
Hypothesis Mc:mapped caller.
Hypothesis Cells:exists c,cells c.
Hypothesis Piece:if stable then reached receipt_prefix caller stable_push x else x=caller.
Hypothesis Pl:w2n sponge_frontier<=w2n pl.
Hypothesis Order:w2n pl+64<=w2n bo.
Hypothesis Scratch:keccak_scratch_layout x sponge_state_address sponge_pad_address sponge_frontier.
Hypothesis Fields:forall q,List.In q residual_field_stores ->preserves_phrase root x inv q.
Hypothesis Accounts:forall p f args,
(f=strlit "create_ether" \/ f=strlit "clear_account_preserving_balance") ->
calls_here p f args ->forall s pc ls rt rv z,reached root x p s ->inv s ->
Qz81.entry_call s f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->inv z.
Hypothesis Geo:forall s l,reached root x (push_unit stable(vector_tail stable))s ->inv s ->
eval s(gas_load(strlit "bo")(list_slot_offset stable))=Some(ValWord l) ->separated_receipt_vector s l bs pl rows n bo arr cells.




End Walk.
End Qz2e4c.

Module Qz2e4d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2e48.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz1644 Qz29c Qz175 Qz17c ProtectedGlobal Qz17b Qz1617 Qz1615 Qz8de Qz67.
Import extra.
Import Qzfe6 Qz109c Qz1645 Qz55 Qz18 Qz31e Qz4f5 Qz56 Qz1e Qzfed Qz615 Qz479 Qz477.

Import Qz1646 Qzfe7 Qz319 Qz2db Qz5be Qz7c1 Qz3ab Qz473 Qz4a.
Import Qz1647 Qz1608 Qz41a Qz44f Qz160b Qz1609 Qz1069.
Import Qz164a Qz164c Qz1626 Qzf7 Qz106c Qz3b3 Qz382 Qz175 Qz5ff Qz1c6.
Import Qz164d.
Import Qz164e.
Import Qz2e4c Qz2e4b Qz1650 Qz2de9 Qz1652 Qz1dc1 Qz161b Qz105d Qz105a Qz164b Qz8c Qz1059 Qz105c Qzd68.
Section Settlement.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop)(first:state 64 F).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).










End Settlement.
End Qz2e4d.

Module Qz2e4e.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz81 Qze0 Qz4f9 Qz32b Qz318 Qz5 Qz3 Qz36f Qz44a.

Local Opaque evaluate guest_table guestAst.
Section Enclosing.
Variables owner mark:prog 64->bool.
Variable allowed:funname->bool.
Fixpoint enclosing_on_spine(p:prog 64):option(prog 64):=
if owner p then Some p else if mark p then None else match p with
|Dec _ _ _ b=>enclosing_on_spine b
|Seq a b=>if excludes_site mark allowed a then enclosing_on_spine b else None
|DecCall _ _ f _ b=>if allowed f then enclosing_on_spine b else None
|_=>None end.
Hypothesis closed:forallb(excluded_entry mark allowed)(functions guestAst)=true.
Theorem enclosing_on_spine_sound {F} p outer:enclosing_on_spine p=Some outer ->
forall(s u:state 64 F)q,code s=guest_table ->reached p s q u ->mark q=true ->
exists v,caller_path owner outer v p s /\reached outer v q u.
Proof.
revert outer;induction p;intros outer Check st last goal Code Path Hit;cbn[enclosing_on_spine]in Check;
destruct(owner _)eqn:Own in Check;try solve[injection Check as <-;exists st;split;[now apply at_mark|exact Path]];
destruct(mark _)eqn:Miss in Check;try discriminate Check;
destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(body & t & Edge & Within)];try solve[rewrite Miss in Hit;discriminate];
pose proof(child_code _ _ _ _ Code Edge)as Ct.
- inversion Edge;subst;destruct(IHp outer Check _ _ _ Ct Within Hit)as(v & Before & Inside).
exists v;split;[eapply after_dec;[exact Own|eassumption|reflexivity|exact Before]|exact Inside].
- destruct(excludes_site mark allowed p1)eqn:Safe in Check;[|discriminate Check].
inversion Edge;subst.
+ pose proof(excluded_reach mark allowed closed _ _ _ _ Ct Safe Within);congruence.
+ destruct(IHp2 outer Check _ _ _ Ct Within Hit)as(v & Before & Inside).
exists v;split;[eapply after_seq;[exact Own|eassumption|exact Before]|exact Inside].
- destruct(allowed _)eqn:Safe in Check;[|discriminate Check].
inversion Edge;subst.
+ match goal with E:Qz81.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allowed closed _ _ _ _ _ _ Code E Safe)as Bad end.
pose proof(excluded_reach mark allowed closed _ _ _ _ Ct Bad Within);congruence.
+ destruct(IHp outer Check _ _ _ Ct Within Hit)as(v & Before & Inside).
exists v;split;[eapply after_bind;[exact Own|eassumption|eassumption|reflexivity|reflexivity|exact Before]|exact Inside].
Qed.
End Enclosing.
End Qz2e4e.

Module Qz2e4f.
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

Import Qz193b Qz193c Qz105c Qz105e Qz1043 Qz1044 Qz1058 Qz710 Qzfeb.

Import Qz193d Qz104c Qzfe9.
Import Qz1947 Qz1946 Qz1128 Qz184 Qz1af.
Import Qz1948 Qz40 Qz2d2 Qz69f.
Import Qz1c Qz64.
Import Qz1949 Qz5f3 Qz1c5 Qz318.
Import Qz4f9.
Import Qz194d Qz2e49 Qz2e48 Qz1371 Qz378.
Local Lemma at_raw_binding {F}(s u:state 64 F)q:
code s=guest_table ->reached raw_log_row s q u ->raw_push_mark q=true ->u=s.
Proof.
intros C At Mark;destruct(reach_first _ _ _ _ At)as[(_ & Eq)|(child & v & E & Next)];[congruence|].
exfalso;enough(Off:excludes_site raw_push_mark outside_transaction child=true).
{ pose proof(excluded_reach _ _ (proj1 raw_push_closed) child v q u (child_code _ _ _ _ C E) Off Next);congruence. }
unfold raw_log_row in E;inversion E;subst;[eapply excluded_body;[exact(proj1 raw_push_closed)|exact C|eassumption|reflexivity]|reflexivity].
Qed.
Theorem reached_raw_catalog_storage {F}(s u:state 64 F)q bo arr pl rows n bs c l read:
mapped s ->raw_catalog_storage s bo arr pl rows n bs c l read ->
reached raw_log_loop s q u ->raw_push_mark q=true ->raw_catalog_storage u bo arr pl rows n bs c l read.
Proof.
intros M Live At Mark;remember(clock s)as fuel;revert s M Live At Heqfuel.
induction fuel as[n0 IH]using(well_founded_induction N.lt_wf_0);intros s M Live At ->.
destruct(reach_first _ _ _ _ At)as[(Eq & _)|(child & v & E & Next)];[subst q;discriminate Mark|].
unfold raw_log_loop in E;inversion E;subst.
- rewrite(at_raw_binding(dec_clock s)u q(proj1 M)Next Mark);exact Live.
- match goal with H:?r=None \/?r=Some panSem.Continue |- _=>destruct H as[->| ->]end.
+ match goal with Run:evaluate(raw_log_row,dec_clock s)=(None,?z) |- _=>
pose proof(evaluate_clock _ _ _ _ Run)as Drop;change(clock z<=clock s-1)in Drop;
exact(IH(clock z) ltac:(lia) z (mapped_preserved _ _ _ _ Run M)
(raw_row_catalog_storage(dec_clock s) z bo arr pl rows n bs c l read M Live Run) Next eq_refl)end.
+ exfalso;match goal with H:evaluate(raw_log_row,_)=(Some panSem.Continue,_) |- _=>exact(byte_flow_sound raw_log_row eq_refl _ _ _ H)end.
Qed.
Local Opaque raw_log_tail.
End Qz2e4f.

Module Qz2e50.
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

Import Qz193b Qz193c Qz105c Qz105e Qz1043 Qz1044 Qz1058 Qz710 Qzfeb.

Import Qz193d Qz104c Qzfe9.
Import Qz1947 Qz1946 Qz1128 Qz184 Qz1af.
Import Qz1948 Qz40 Qz2d2 Qz69f.
Import Qz1c Qz64.
Import Qz1949 Qz5f3 Qz1c5 Qz318.
Import Qz4f9.
Import Qz194d Qz2e49 Qz2e48 Qz1371 Qz378.
Import Qz2e4b Qz164d Qz2e4e Qz2e4f Qz1623.
Definition raw_loop_parent(p:prog 64):=match p with Seq(While _ row) _=>raw_push_mark row|_=>false end.
Definition enclosing_raw_site:=enclosing_on_spine raw_loop_parent raw_push_mark outside_transaction(receipt_part false).
Definition after_raw_loop:=match enclosing_raw_site with Some(Seq _ tail)=>tail|_=>Skip end.
End Qz2e50.

Module Qz2e51.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz81 Qze0 Qz4f9 Qz32b Qz318 Qz5 Qz3 Qz36f Qz44a.

Local Opaque evaluate guest_table guestAst.
Section Replace.
Variable mark:prog 64->bool.
Variable replacement:prog 64.
Definition rebuild_unmarked(build:prog 64->prog 64)(rest:option(prog 64)):=
match rest with Some q=>if mark(build q)then None else Some(build q)|None=>None end.
Fixpoint replace_spine(p:prog 64):option(prog 64):=
if mark p then Some replacement else match p with
|Dec k sh e b=>rebuild_unmarked(Dec k sh e)(replace_spine b)
|Seq a b=>rebuild_unmarked(Seq a)(replace_spine b)
|DecCall k sh f args b=>rebuild_unmarked(DecCall k sh f args)(replace_spine b)
|_=>None end.

Theorem replaced_caller_path {F} target(u s:state 64 F)p:
caller_path mark target u p s ->mark replacement=true ->
forall new,replace_spine p=Some new ->caller_path mark replacement u new s.
Proof.
intros Path Hit;induction Path;intros new Check;cbn[replace_spine]in Check;try rewrite H in Check.
- destruct target;cbn[replace_spine]in Check;rewrite H in Check;injection Check as <-;apply at_mark;exact Hit.
- destruct(replace_spine b)as[next|]eqn:R;cbn[rebuild_unmarked]in Check;[|discriminate Check].
destruct(mark(Dec k sh e next))eqn:Off in Check;[discriminate Check|injection Check as <-].
eapply after_dec;[exact Off|eassumption|assumption|apply IHPath;reflexivity].
- destruct(replace_spine b)as[next|]eqn:R;cbn[rebuild_unmarked]in Check;[|discriminate Check].
destruct(mark(Seq a next))eqn:Off in Check;[discriminate Check|injection Check as <-].
eapply after_seq;[exact Off|eassumption|apply IHPath;reflexivity].
- destruct(replace_spine q)as[next|]eqn:R;cbn[rebuild_unmarked]in Check;[|discriminate Check].
destruct(mark(DecCall k sh f args next))eqn:Off in Check;[discriminate Check|injection Check as <-].
eapply after_bind;[exact Off|eassumption|eassumption|assumption|assumption|apply IHPath;reflexivity].
Qed.
End Replace.
End Qz2e51.

Module Qz2e52.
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

Import Qz193b Qz193c Qz105c Qz105e Qz1043 Qz1044 Qz1058 Qz710 Qzfeb.

Import Qz193d Qz104c Qzfe9.
Import Qz1947 Qz1946 Qz1128 Qz184 Qz1af.
Import Qz1948 Qz40 Qz2d2 Qz69f.
Import Qz1c Qz64.
Import Qz1949 Qz5f3 Qz1c5 Qz318.
Import Qz4f9.
Import Qz194d Qz2e49 Qz2e48 Qz1371 Qz378.
Import Qz2e4b Qz164d Qz2e4e Qz2e4f Qz1623.
Import Qz2e50 Qz194f Qz2e51 Qz2e4a Qz164b Qzfe6 Qzfc ProtectedGlobal Qz2b5 Qz382 Qz194e Qz194c Qze50 Qz1393.
Definition stable_loop_owner:=enclosing_on_spine raw_loop_parent stable_push_mark outside_transaction receipt_prefix.
Definition after_receipt_rows:=match stable_loop_owner with Some(Seq _ tail)=>tail|_=>Skip end.
Example stable_loop_routes:
stable_loop_owner=Some(Seq raw_log_loop after_receipt_rows) /\
replace_spine raw_loop_parent(Seq raw_log_loop after_raw_loop)receipt_prefix=Some(receipt_part false) /\
enclosing_on_spine stable_push_mark stable_push_mark outside_transaction after_receipt_rows=Some stable_push /\
replace_spine stable_push_mark stable_site after_receipt_rows=Some raw_log_tail /\
excludes_site stable_push_mark outside_transaction raw_log_loop=true /\
excludes_site stable_push_mark outside_transaction(Seq(pushed_store true)(vector_tail true))=true /\
stable_push=push_unit true(vector_tail true).
Proof. vm_compute;repeat split;reflexivity. Qed.

Example stable_copy_keys:
forallb(fun k=>globals_check k(preserves_key k 5)(before_mark stable_push_mark after_receipt_rows))decoder_catalog_globals=true.
Proof. vm_compute;reflexivity. Qed.

Lemma stable_root_only {F}(s t:state 64 F)q:code s=guest_table ->
reached stable_push s q t ->stable_push_mark q=true ->t=s.
Proof.
intros C At Mark;destruct(reach_first _ _ _ _ At)as[(_ & Eq)|(child & v & E & Next)];[congruence|].
destruct stable_loop_routes as(_ & _ & _ & _ & _ & Safe & Shape).
exfalso;enough(Off:excludes_site stable_push_mark outside_transaction child=true).
{ pose proof(excluded_reach _ _ (proj1 ProofBatch0077.Qz194f.exclude_stable_push) child v q t (child_code _ _ _ _ C E) Off Next);congruence. }
rewrite Shape in E;unfold push_unit in E;inversion E;subst;
[eapply excluded_body;[exact(proj1 ProofBatch0077.Qz194f.exclude_stable_push)|exact C|eassumption|reflexivity]|exact Safe].
Qed.
End Qz2e52.

Module Qz2e53.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2e48.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz1644 Qz29c Qz175 Qz17c ProtectedGlobal Qz17b Qz1617 Qz1615 Qz8de Qz67.
Import extra.
Import Qzfe6 Qz109c Qz1645 Qz55 Qz18 Qz31e Qz4f5 Qz56 Qz1e Qzfed Qz615 Qz479 Qz477.

Import Qz1646 Qzfe7 Qz319 Qz2db Qz5be Qz7c1 Qz3ab Qz473 Qz4a.
Import Qz1647 Qz1608 Qz41a Qz44f Qz160b Qz1609 Qz1069.
Import Qz164a Qz164c Qz1626 Qzf7 Qz106c Qz3b3 Qz382 Qz175 Qz5ff Qz1c6.
Import Qz164d.
Import Qz164e.
Import Qz2e4c Qz2e4b Qz1650 Qz2de9 Qz1652 Qz1dc1 Qz161b Qz105d Qz105a Qz164b Qz8c Qz1059 Qz105c Qzd68.
Import Qz2e52 Qz2e4a Qz194f Qz2e4d Qz2e50 Qz2e49 Qz194d Qz1949 Qze0.
Section Sites.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64)(first:state 64 F).
Local Abbreviation cells:=(fun c:word 64=>c=ws).




End Sites.
End Qz2e53.

Module Qz2e54.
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
Import Qzc0b Qz8f2.
Import Qz1424 Qzabc.
Import Qz1400 Qz1425 Qzcc3 Qzcc1 Qz54.
Import Qz321.
Definition system_launch_operand {F}(sys:state 64 F):=forall target,has_word sys(strlit "target")target ->forall launch,
reached(function_body guestFn_process_unchecked_system_transaction)sys process_launch_tail launch ->
memory launch target=memory sys target ->installed_index_miss launch target.
Definition prior_system_operand {F}(start sys:state 64 F):=forall b first target,
reached Qz1e.entry_call start beacon_call_site b ->reached beacon_call_site b (function_body guestFn_process_unchecked_system_transaction)first ->
state_frame first=state_frame b ->after_system_return beacon_args b after_beacon first sys ->
has_word sys(strlit "target")target ->memory sys target=memory first target.
Theorem initialized_system_launch_operand input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock sys ->prior_system_operand start sys ->system_launch_operand sys.
Proof.
intros D start Sys U P T Prior target Name launch R E.
destruct(system_beacon_operand input ctxt s0 k sys lower target D Sys Name T U P)as(b & B & From & Miss).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(direct_system_entry beacon_args after_beacon b sys (path_mapped _ _ _ _ M B) From)as(first & First & Frame & Cases).
apply(Miss process_launch_tail launch (reached_trans _ _ _ _ _ _ Sys R));rewrite E.
destruct Cases as[<-|Later];[|rewrite(Prior b first target B First Frame Later Name)].
all:exact(f_equal(fun st:state 64 _=>memory st target)Frame).
Qed.
End Qz2e54.

Module Qz2e55.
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
Import Qz318 Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qz2ac Qzfe6 Qzfe7 Qz600 Qz5bf Qz333 Qz5be Qz3ae Qz3ac Qz3ab Qz631.
Import Qz31f Qz327 Qzfe8.
Import Qzfea Qz895 Qz382 Qz173.
Import Qzfda Qz8c Qz9e Qz17c Qz3b3 Qz5fa.
Import Qze6.
Import Qz68 Qzfed Qz1644 Qz615.
Lemma receipt_counter_other_word {F}(s t:state 64 F) bo off n name r:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->off<dimword 64 ->n<dimword 64 ->off<>n ->
evaluate(accumulate n name,s)=(r,t) ->memory t(bo+n2w off)%w=memory s(bo+n2w off)%w.
Proof.
intros Bo Fit Bound Apart W;unfold accumulate in W.
set(e:=Op asm.Add [gas_load(strlit "bo")n;Var Local name]:exp 64)in *.
pose proof(gas_address_eval s (strlit "bo") bo n Bo) as A.
destruct(eval s e)as[v|]eqn:V.
2:{ rewrite evaluate_eqn in W;cbn [evaluate_body]in W;rewrite A,V in W;injection W as _ <-;reflexivity. }
destruct(op_returns_word s _ _ _ V)as[w ->].
destruct r as [res|].
- rewrite evaluate_eqn in W;cbn [evaluate_body]in W;rewrite A,V in W;cbn [ValWord]in W.
destruct(mem_stores _ _ _ _)in W;[discriminate W|injection W as _ <-;reflexivity].
- destruct(stored_word _ _ _ _ _ _ A V W)as(_ & _ & Keep);apply Keep.
intro Eq;apply Apart;exact(proj1(offset_equal bo off n Fit Bound) Eq).
Qed.
End Qz2e55.

Module Qz2e56.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=prior_withdrawal_catalog.
Local Abbreviation heap_bound s:=(forall hp,heap_ptr_at s hp ->w2n hp<=w2n heap_limit).

Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.
Import Qz13a3 Qz1615 Qzd68 Qzd64 Qz8b7 Qz118b Qze0 Qz175 Qzf7 Qz679 Qz67 Qz174 Qze7 Qz382 Qz1c6 Qz8b8 Qz5ff.
Import Qz1626 Qzd7f Qz2e9 Qzfc.
Import Qz164a Qz1656.
Import Qz1d27.
Import Qz2dea Qz1dc1 Qz2e55 Qz2e41 Qz2e3f Qz378 Qz628 Qz6fe Qzfda Qz17c Qz4a Qz5fa Qz3b3.



Section Pointer.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation layout s:=(transaction_request_invariant bo arr pl rows n bs cells s /\block_receipt_rows s bs bo arr).






End Pointer.
End Qz2e56.

Module Qz2e57.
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
Lemma stable_storage_after_rows {F}(s u:state 64 F) bo arr pl rows n bs c raw stable read ptr:
mapped s ->receipt_catalog_pair s bo arr pl rows n bs c raw stable read ->
caller_path stable_push_mark stable_push u after_receipt_rows s ->
eval u(gas_load(strlit "bo")(list_slot_offset true))=Some(ValWord ptr) ->
vector_storage_frame u ptr read.
Proof.
intros M ((Bo & _ & _ & _ & hp & H & Foot) & Slot & Peer & Stable) Path Operand.
destruct stable_loop_routes as(_ & _ & _ & Replace & _).
pose proof(replaced_caller_path stable_push_mark stable_site _ _ _ _ Path eq_refl _ Replace)as Full.
pose proof(cut_path_reaches _ _ _ _ _ Full)as At.
pose proof Stable as(old & data & count & cap & Ho & Words & Pos & Size & Head & (End & Limit) & Sep).
unfold heap_ptr_at in Ho;rewrite H in Ho;injection Ho as <-.
destruct(stable_push_after_copy s u stable_site hp M H Limit At eq_refl)as(Credit & Keep).
assert(Keys:forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k In;pose proof stable_copy_keys as K;rewrite forallb_forall in K.
exact(prefix_global_binding k _ (preserves_key_sound k 5) _ _ _ _ _ Path (proj1 M)(K k In)). }
assert(D:memaddrs u=memaddrs s)by(rewrite(proj2(path_mapped _ _ _ _ M At));exact(eq_sym(proj2 M))).
destruct Credit as(top & T & Gain & TopLimit).
pose proof Peer as(h & pdata & pn & pc & Hpeer & _ & _ & _ & _ & _ & Psep).
unfold heap_ptr_at in Hpeer;rewrite H in Hpeer;injection Hpeer as <-.
assert(CU:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo))by(rewrite Keys by(unfold decoder_catalog_globals;cbn;tauto);exact Bo).
assert(SU:gas_cell u bo 72=Word stable).
{ unfold gas_cell;rewrite Keep by(apply(proj1(Psep _ (or_intror(or_introl eq_refl)))));exact(proj2 Slot). }
pose proof(read_stored_scalar u _ _ _ (gas_address_eval u _ _ _ CU) ltac:(rewrite D;exact(proj1 Slot)) SU)as E.
change(eval u(gas_load(strlit "bo")(list_slot_offset true))=Some(ValWord stable))in E;rewrite E in Operand;injection Operand as <-.
exists top,data,count,cap;split;[exact T|split].
- destruct Words as(W & X & Y);unfold vector_words,gas_cell;split;[|split];rewrite Keep;
try assumption;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Pos|split;[exact Size|split;[exact Head|split;[lia|]]]].
intros x R;destruct(Sep x R)as(Old & Hdr & Buf);split;[exact(N.le_trans _ _ _ Old Gain)|exact(conj Hdr Buf)].
Qed.

Lemma separated_storage_slot {F}(s:state 64 F)l P:
mapped s ->vector_storage_frame s l P ->returning_log_slot s l P.
Proof.
intros M (hp & data & n & cap & Heap & Words & Pos & Size & Header & (End & Limit) & Sep).
assert(Fit:16*cap<dimword 64)by(change(w2n heap_limit)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct Words as(B & Len & K).
apply(log_slot_from_layout s l data hp n cap P M Heap Limit Fit Size B Len K).
- intros Spare a A[Eq|Eq];destruct(Sep a A)as(_ & Head & Buffer);apply(f_equal w2n)in Eq.
+ rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
+ rewrite word_mul_n2w,frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros Full Span a A[(off & In & Eq)|(Over & _)];destruct(Sep a A)as(Old & Head & _);[|lia].
destruct In as[<-|[<-|[<-|[]]]];apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
Qed.

Example raw_loop_receipt_path:
enclosing_on_spine raw_loop_parent raw_push_mark outside_transaction receipt_prefix=Some(Seq raw_log_loop after_receipt_rows) /\
excludes_site raw_push_mark outside_transaction after_receipt_rows=true.
Proof. vm_compute;split;reflexivity. Qed.
End Qz2e57.

Module Qz2e58.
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

Import Qz104d Qz32b Qz31f Qz1c3 Qzfdf Qz51 Qz50 Qz8c Qzd4 Qz330 Qz44a Qzfda Qz17c Qz4a.
Import Qz18d4 Qz1c2 Qz173 Qzc5a.
Import Qz18e1 Qz18e2 Qz323 Qz2ac Qz18e3 Qz38a.
Import Qz64f Qz1443 Qzfe7 Qz18dd Qz18d9 Qz1934 Qz3ad Qz3ac Qz3ab Qz64e.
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
Import Qz2e57 Qz2e55 Qz105a Qz1059 Qz1609 Qz160b Qz1608 Qz1069 Qz105f Qzfed Qzfec Qzfea Qz105d Qz5bf Qz41a Qz44f Qz5be Qz333 Qz600 Qzfe8 Qz615 Qz479.



Section Receipt.
Context {F:Type}(s:state 64 F)(bo arr pl rows n bs c out:word 64).
Local Abbreviation word:=(bo+n2w 24)%w.
Local Abbreviation frame:=(word_points_to word(memory s word)).










End Receipt.
End Qz2e58.

Module Qz2e59.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qz173 Qzcc3 Qz1c2 Qzd1d Qzd1b Qz8c7 Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Local Abbreviation catalog:=prior_withdrawal_catalog.
Local Abbreviation heap_bound s:=(forall hp,heap_ptr_at s hp ->w2n hp<=w2n heap_limit).

Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.
Import Qz13a3 Qz1615 Qzd68 Qzd64 Qz8b7 Qz118b Qze0 Qz175 Qzf7 Qz679 Qz67 Qz174 Qze7 Qz382 Qz1c6 Qz8b8 Qz5ff.
Import Qz1626 Qzd7f Qz2e9 Qzfc.
Import Qz164a Qz1656.
Import Qz1d27.
Import Qz2dea Qz1dc1 Qz2e55 Qz2e41 Qz2e3f Qz378 Qz628 Qz6fe Qzfda Qz17c Qz4a Qz5fa Qz3b3.
Import Qz2e56 Qz2e58 Qz106c Qz44f Qz23 Qz29c Qzfe4.
Section Pointer.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation layout s:=(transaction_request_invariant bo arr pl rows n bs cells s /\block_receipt_rows s bs bo arr).










End Pointer.
End Qz2e59.

Module Qz2e5a.
Import Base.
Import words.
Import panLang.
Import panSem.
Import Qz2e4d Qz2e59 Qz2e58 Qz2e53 Qz2e50 Qz164d Qze0 Qz2e4a Qz1949 Qz2e57 Qz105c Qz378 Qz18.
Open Scope N_scope.

Section SharedLoop.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs ws:word 64)(first:state 64 F).
Local Abbreviation cells:=(fun c:word 64=>c=ws).













End SharedLoop.
End Qz2e5a.

Module Qz2e5b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz1d2a Qzd65 Qzd66 Qz118e Qz13ac Qz382 Qz175 Qz5fa Qz4a2 Qzfda Qz1c3 Qz10aa Qz11e5 Qz32a Qz876 Qz1e Qz81 Qz18 Qz450 Qze3 Qz23 Qz31b Qz5d5 Qz1 Qz63 Qz4f Qz54 Qzd4 Qz1615 Qz1656 Qzd4f Qz8b7 Qz4a Qz2ac Qzdf7 Qzd52 Qzf7 Qz8f2 Qz1051 Qz5 Qz3 Qze1 Qz1393 Qz1620 Qz10e3 Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition ordinary_wrapper_fields {F}(site:state 64 F) bo arr pl rows n bs ws msg ptr tx log buf dir floor fence first:=
has_word site(strlit "m")msg /\gas_cell site msg 24=Word ptr /\(ptr=n2w 0 \/sourceBase<=w2n ptr) /\
FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals site)builder_key=Some(ValWord buf) /\
w2n buf+64<=w2n tx /\w2n arr+128<=floor /\
message_tables_owning site bs tx msg fence first(fun b len=>
message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/ (b=bo /\len=receipt_region_size bo arr)) /\
withdrawal_catalog_before site bs pl rows n bo arr tx log buf ws dir floor(w2n fence).




Theorem initialized_wrapper_entry_fields input ctxt s0 k lower bo arr pl rows n bs ws site ls ret val msg ptr tx log buf dir floor fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start invoke_message site ->
Qz81.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]message_wrapper ls One ->
let s:=set_locals ls(dec_clock site)in evaluate(message_wrapper,s)=(Some(panSem.Return val),ret) ->
lower<=clock ret ->transaction_request_invariant bo arr pl rows n bs (fun c=>c=ws)site ->
ordinary_wrapper_fields site bo arr pl rows n bs ws msg ptr tx log buf dir floor fence first ->
wrapper_entry_layout bo arr pl rows n bs ws s msg ptr tx log buf dir floor fence first.
Proof.
intros D start U P At Enter s Run Cut Inv (Named & Target & Low & Journal & Buffer & Top & Floor & Tables & Cat).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(Here:reached Qz1e.entry_call start message_wrapper s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
destruct(block_output_dominates_messages)as(Closed & Root & Bad & Only & _).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Root Bad Here)as(q & out & Mark & Out & Path).
pose proof(reached_selected _ _ _ _ _ (proj1 M) Out Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
pose proof Tables as(hp & old & fresh & warm & Hp & _ & _ & _ & _ & _ & MsgEnd & FirstEnd & Bs & _).
destruct(output_storage_key_binding input ctxt s0 k out _ s D Out Path)as(owner & Owner & Key).
change(FLOOKUP(globals site)(strlit "bs")=Some(ValWord owner))in Owner;rewrite Bs in Owner;injection Owner as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ s bs _ D Out Path Bs Key)as Base.
pose proof(proj2 Inv ws eq_refl)as(_ & _ & Ix & hp0 & d & parts & records & zones & keybuf & fl & _ & _ & _ & _ & _ & KeyEnd & _).
destruct Ix as(hi & journal & kb & items & row & _ & _ & Buf0 & Align & Order & _).
change(FLOOKUP(globals site)builder_key=Some(ValWord kb))in Buf0;rewrite Buffer in Buf0;injection Buf0 as <-.
destruct(message_entry_arenas start s lower M (declaration_base _ _ _ D) U P Here ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))
as(h & fp & sp & A & O).
assert(Eq:h=hp)by(pose proof(proj1 A)as H;pose proof(eq_trans(eq_sym H)Hp)as E;now injection E).
subst h.
assert(SName:has_word s(strlit "msg")msg).
{ destruct Enter as(vs & Args & Look & _);cbn[extra.OPT_MMAP eval]in Args;rewrite Named in Args;injection Args as <-.
rewrite(path_code _ _ (proj1 M) _ _ At)in Look.
assert(Fn:FLOOKUP guest_table(strlit "process_message_call")=Some([(strlit "msg",One)],(message_wrapper,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite Fn in Look.
destruct(_ && _)%bool in Look;[|discriminate Look].
pose proof(f_equal (fun v=>option_map (fun data=>fst(snd data)) v) Look)as Ls.
cbn[option_map fst snd]in Ls.
change(FLOOKUP ls(strlit "msg")=Some(ValWord msg)).
injection Ls as Ls;rewrite <-Ls.
reflexivity. }
split;[exact SName|split].
- exists hp,fp,sp;exact(conj A(conj O (ltac:(lia):w2n msg+176<=w2n hp))).
- split;[exact Target|split;[exact Low|split]].
+ constructor;try assumption;[split;lia].
+ split;[exact Key|split;[exact Journal|split]].
* exact Tables.
* exact(withdrawal_catalog_before_same_frame site s bs pl rows n bo arr tx log buf ws dir floor(w2n fence) eq_refl Cat).
Qed.
End Qz2e5b.

Module Qz2e5c.
Import Qz2e04.
Import Qzd2a Qz1ae7 Qz165b.
Import Qzddd Qz1fe2 Qz2e01.
Import Qz2e02 Qzdbd.
Import Qz164a Qzd62 Qz1e5d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qz1d2a Qzd65 Qzd66 Qz118e Qz13ac Qz382 Qz175 Qz5fa Qz4a2 Qzfda Qz1c3 Qz10aa Qz11e5 Qz32a Qz876 Qz1e Qz81 Qz18 Qz450 Qze3 Qz23 Qz31b Qz5d5 Qz1 Qz63 Qz4f Qz54 Qzd4 Qz1615 Qz1656 Qzd4f Qz8b7 Qz4a Qz2ac Qzdf7 Qzd52 Qzf7 Qz8f2 Qz1051 Qz5 Qz3 Qze1 Qz1393 Qz1620 Qz10e3 Qz159.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz2e5b Qz2df9 Qz2df7 Qz2dea Qz1fe3 Qz2d96 Qz19d1 Qzf0d Qz1659 Qz3b3 Qz8b8 Qz1778 Qz1e08 Qz2d95 Qz1776 Qz17c.

Import Qz6ad Qzc08 Qz670 Qzd54.

Lemma message_interval_shrink {F}(s:state 64 F)bs tx msg fence first regular lo base arr:
w2n lo<=w2n base ->w2n base<=w2n arr ->
message_tables_owning s bs tx msg fence first(with_receipt_region regular lo arr) ->
message_tables_owning s bs tx msg fence first(with_receipt_region regular base arr).
Proof.
intros Low Hi (hp & old & fresh & warm & Ptr & A & Cap & Bs & Tx & Fence & Msg & End & B & T & Bl & Tr & W & Group & ND & Bounds).
exists hp,old,fresh,warm;split;[exact Ptr|split;[exact A|split;[exact Cap|split;[exact Bs|split;[exact Tx|split;[exact Fence|split;[exact Msg|split;[exact End|]]]]]]]].
split;[exact B|split;[exact T|split;[exact Bl|split;[exact Tr|split;[exact W|split;[|split;[exact ND|]]]]]]].
- split;[|exact(proj2 Group)];intros item I;destruct(proj1 Group item I)as(R & Apart);split;[exact R|].
intros b len d size [Reg|(-> & ->)] Seg;[exact(Apart b len d size (or_introl Reg) Seg)|].
pose proof(Apart lo (receipt_region_size lo arr)d size (or_intror(conj eq_refl eq_refl)) Seg).
unfold segment_apart,receipt_region_size in *;lia.
- intros b len [Reg|(-> & ->)];[exact(Bounds b len (or_introl Reg))|].
pose proof(Bounds lo (receipt_region_size lo arr)(or_intror(conj eq_refl eq_refl))).
unfold receipt_region_size in *;lia.
Qed.

Definition beneficiary_watch {F}(s:state 64 F)(a:word 64):=
exists env,FLOOKUP(globals s)(strlit "be")=Some(ValWord env) /\a=(env+n2w 32)%w.

Import Qz1e6f Qz1e60 Qz2e03 Qz19d2 Qz44f Qz1631 Qzd5d Qz2e3e Qz1e0b Qz1e0a Qz1e6e Qz1d30 Qz3de.
End Qz2e5c.

Module Qz2e5d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz118b Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz159 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz4a Qzd4 Qz184 Qz54 Qz1 Qz4f Qz2ac Qz8d7 Qz378.
Import panLang.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50 Qz662 Qz3.
Import Qz31b Qz15e6 Qz55.
Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz13a3 Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz173 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1615 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e Qzfc.
Import Qz1de5 Qz2dce Qz2dcd Qz1768 Qz1656 Qz8c7 Qz174a Qz1c2 Qz383 Qzc57 Qz1393 Qzd68.
Import Qz2d90 Qz1de1 Qzfda Qz17c Qzd54 Qz6ad Qzce0 Qz2dc0 Qz2dbd.
Import Qz1dc1.
Import Qz2dcf.
Import words.
Import Qz1768 Qz383 Qz1769 Qz1767 Qz1766 Qz1393 Qz13a3 Qz2ac Qze3 Qz5d5 Qz173 Qzc57 Qz1c2 Qz1614 Qz1615.
Import Qz176a Qzcc1 Qzd59 Qzcb8 Qz1656 Qzc0b Qz1620 Qzf7 Qz1402.
Import Qz176b Qz1050 Qz176c Qzd68 Qzce0 Qz8c7 Qz1613 Qzd1b Qz1617 Qz4fa Qz3b8 Qz1400 Qz890 Qz164a Qzfc Qz31b Qz8f Qz679 Qz8f5.
Import Qz139f Qz118b Qz118e Qzd65 Qzd66 Qzc08 Qz8c3 Qz8d5 Qzd60 Qzd5e Qzd5d Qzc0c Qz6a5 Qz6aa Qz8f2 Qzd4 Qz1 Qz54 Qz184 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz159 Qz662 Qz670.
Import Qz13b7 Qz8d7 Qzcdb Qz1c6 Qz6a8 Qz8c2 Qz6a6 Qzd70 Qz10e4 Qzd5f Qzd6f Qzd71 Qz8c5 Qz378 Qz13a0 Qz118f Qzd64 Qzd5b Qzc06 Qzc09 Qz4f Qz4a.
Import Qz8b7.
Import panSem.
Import Qzd64 Qzd5d Qzd5e Qzd60 Qzc08 Qze97 Qz8c5 Qzc0c Qz6aa Qz159 Qze96 Qzc06 Qz670 Qzd5b Qz873 Qz874 Qzd4f Qzd57 Qzefe Qz18 Qzd4 Qz6a5 Qz23 Qz2ac Qzf7 Qz8c Qz4f.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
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
Import Qzc0b.
Import Qzd59 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzd5c.
Import Qzd5d Qzc0c Qzc08 Qz8f2 Qze97 Qz672 Qzc07 Qz670 Qz662 Qz4f.
Import alignment.
Import Qz15c7 Qz1d81 Qz874 Qze97 Qzd64.
Import Qz2dd0 Qz176f Qz2df4 Qz1769 Qz1656 Qz1767.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c3.
Import Qz1df5 Qz784.
Import Qz1df6 Qz1099.
Import Qz1df9 Qzfda Qz876 Qz32a Qz1197 Qz1652.
Import Qz2d7a Qz2d8e Qz2d90 Qz1de1 Qz17c Qzd54 Qz6ad Qz161d Qz1de4.
Import Qz2d86 Qz2316 Qz1631 Qzd2a Qz11e5 Qzcca Qz2325.
Import Qzb04.
Import Qz1 Qz450 Qz23 Qz44a Qzc14 Qz31b Qzcc3 Qz1c2 Qzd1d Qzd1b Qz1611 Qz1613 Qzd50 Qzd4 Qz4f Qz8f5 Qz318.
Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.
Import Qz1615 Qzd68 Qze0 Qz175 Qzf7 Qzd7f Qz679 Qz67 Qz174 Qze7 Qz382 Qz5ff.
Import Qz13a2 Qz118b Qzd64 Qz8b7 Qz1e Qz5 Qz3 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz8b8 Qz64 Qz159.

Import Qz2d91 Qz1626.
Import Qz173 Qz13a3 Qz1393 Qz8c7 Qz1c6 Qz8f Qz890 Qz5d5.
Import Qz2dd0 Qz1dc1.
Import Qz2df5 Qz2de5 Qz2d9b Qz2d9a.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation mark:=(binding_name "sender").
Local Abbreviation price := (binding_name "price").

(* guarded_price_gap_layout without the current transaction's return. *)
Theorem guarded_price_gap_layout_reach input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall init,reached Qz1e.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v r,reached Qz1e.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return r),v) ->
lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached Qz1e.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz1e.entry_call start tx_body en ->has_word en(strlit "tx")decoded ->

evaluate(Qz8c7.fresh_tx_call,en)=(None,m) ->
caller_path price admission_binding p(transaction_after_fresh false)m ->lower<=clock p ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->
w2n sponge_frontier<=w2n bs ->w2n bs+80<=w2n bo ->w2n bs<=w2n arr ->
block_environment_rows en bs bo ->88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n bo ->w2n bo<=w2n arr ->
exists key ts log buf dir floor,
let regions:=sender_regions(fun b len=>receipt_decoded_regions bs pl rows n bo arr ts log buf decoded b len \/environment_gap bs bo b len)key in
has_word p(strlit "sender")key /\w2n bs+80<=w2n key /\query_owned regions key /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\w2n buf+64<=w2n ts /\
ordinary_mark_layout bs pl rows n bo arr ts log buf regions p /\withdrawal_scan_catalog p bs pl rows n bo arr ts log buf ws dir floor /\
FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo) /\FLOOKUP(globals p)(strlit "journal")=Some(ValWord log) /\
query_owned(sender_regions(high_account_regions bs pl rows n bo arr ts log buf)key)key /\
ordinary_mark_layout bs pl rows n bo arr ts log buf (sender_regions(high_account_regions bs pl rows n bo arr ts log buf)key)p /\
heap_ptr_at en ts /\(forall a,w2n bs<=w2n a ->(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->w2n a+8<=w2n ts ->memory p a=memory en a) /\
exists storage,w2n ts+72<=w2n storage /\storage_root_cells ts storage p.
Proof.
intros D start guard U P Seed Body Input At Name Fresh Path Time Mf Output Low Sponge Bo Arr EnvRows KeyLo KeyBo BoArr.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
assert(Tm:lower<=clock m)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
assert(Te:lower<=clock en)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(raised_transaction_cut _ _ _ U P)as(Up & Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(fresh_call_strict_clock _ _ Fresh);lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached Qz1e.entry_call start tx_iteration iter ->iteration_input_bounded iter)
by(intros iter T R;exact(Input iter ltac:(lia) R)).
destruct(guarded_transaction_entry start first (lower+1) bo arr pl rows n bs ws en M B Up Spair Seed Body At Earlier)
as(_ & Inv & Word & Rows).
set(cells:=fun c:word 64=>c=ws).
destruct(ordinary_fresh_invariant_reach start lower bo arr pl rows n bs cells en m M B U P At Fresh Tm
ltac:(exists ws;reflexivity) ltac:(intros c ->;exact Low) Inv)as(Im & Tabs).
assert(Seen:reached tx_body en(transaction_after_fresh false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Mid.
assert(Site:reached Qz1e.entry_call start Qz8c7.fresh_tx_call en)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(ordinary_fresh_receipt_guards start en m lower bs pl rows n bo arr ws M B U P Te Site Fresh (proj2 Inv ws eq_refl) Rows)as(Old & Gap).
destruct(fresh_transaction_catalog_with_journal start en m false lower bo arr pl rows n bs ws
M B U P At Fresh Tm (proj2 Inv ws eq_refl) Low)as(ts & log & buf & dir & floor & J & _ & _ & Fl & Buf & Al & Size & G & Cat & _).
pose proof(guarded_fresh_decoded start first (lower+1) bo arr pl rows n bs ws M B Up Spair Seed Body en m decoded ts log buf Ip At Earlier Name Fresh G)as Region.
destruct(ordinary_admission_route_layout input ctxt s0 k m p lower D U P Mid Time Path)as(alloc & key & Head & Heap & Sender & Lift).
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells ts log buf ws dir floor
M B U P Mid Head ltac:(pose proof Tm;lia) Mf Output Im Fl Buf Size G Cat Bo(eq_trans Old Word) Gap)as(Ga & Ca & Words & La).
destruct(Lift bs pl rows n bo arr ts log buf ws dir floor _ Sponge ltac:(lia)
(La _ (layout_add_gap m bs pl rows n bo arr ts log buf _
(include_receipt_layout m bs pl rows n bo arr ts log buf _ (decoded_account_layout m bs pl rows n bo arr ts log buf decoded Region) ltac:(pose proof(proj1 Im)as(_ & _ & _ & _ & _ & _ & _ & Span & _);lia) (Gap ts log buf G))
(fresh_tables_avoid_gap start en m lower bs pl rows n bo arr ws M B U P Te Site Fresh (proj2 Inv ws eq_refl) EnvRows ltac:(lia) BoArr ts log buf G)
KeyLo KeyBo)) Ca)as(Fit & Q & L & C & RecoverWords).
destruct(ordinary_admission_storage input ctxt s0 k first en m p lower bs pl rows n bo arr cells ts log buf ws dir floor
D U P Mid Time Path Mf Output Im Fl Buf Size G Cat Sponge Bo (eq_trans Old Word) Gap Site Fresh)
as(other & storage & Sender2 & _ & Qsmall & Lsmall & _ & Sl & Rt & Order).
unfold has_word in Sender,Sender2;rewrite Sender in Sender2;injection Sender2 as <-.
pose proof(cut_path_reaches _ _ _ _ _ Path)as R;pose proof(reached_trans _ _ _ _ _ _ Seen R)as FromPre.
pose proof(path_code _ _ (proj1 M) _ _ At)as Code.
destruct(guarded_decoder_origin start first (lower+1) bo arr pl rows n bs ws M B Up Spair Seed Body en At Earlier Ip)
as(obj & recip & Dlo & (Obj & _) & _).
unfold has_word in Name,Obj;rewrite Name in Obj;injection Obj as <-.
destruct(fresh_call_block_frame start en m lower M B Site U P Te Fresh)as(top & Htop & Tsm & _ & _ & _ & FreshWords).
pose proof G as(h & _ & _ & H & _ & _ & _ & Th & _ & Gt & _);rewrite Tsm in Gt;injection Gt as ->.
pose proof Ga as(ah & _ & _ & Ha & _ & _ & _ & AF & _).
unfold heap_ptr_at in Heap,Ha;rewrite Heap in Ha;injection Ha as <-.
destruct Inv as((oh & sk & block & ref & _ & _ & _ & _ & (Ob & _) & _) & _).
exists key,ts,log,buf,dir,floor;do 8(split;[assumption|]).
split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ Code
(eq_refl:keeps_key(strlit "bo")outside_block_callers tx_body=true) FromPre));exact Ob|].
split;[rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ Code
(eq_refl:keeps_key(strlit "journal")after_init_name tx_body=true) FromPre));exact J|].
split;[exact Qsmall|split;[exact Lsmall|split;[exact Htop|split]]].
- intros a Lo Side Hi;rewrite(RecoverWords a Lo ltac:(lia)),(Words h a H Side ltac:(lia)).
apply FreshWords;unfold sourceBase;change(2701132496<=w2n bs)in Sponge;lia.
- exists storage;exact(conj Order(conj Sl Rt)).
Qed.
End Qz2e5d.

Module Qz2e5e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1768 Qz2df3 Qz2df5 Qz2df6 Qz2de4 Qz1776 Qz232b Qz176f Qz1655 Qzf7 Qz2324 Qz15e6 Qz2dd0 Qz2dc0 Qz2dd5 Qz1dde Qz1769 Qz8c7 Qz2d7a Qz81 Qze1 Qz1e Qz1 Qz5 Qz3 Qz1dc1 Qz18 Qz2ac Qze3 Qz23 Qz450 Qz784 Qz161d Qze0 Qz1623 Qzfda Qz8f2 Qzdef Qz670 Qz11e5 Qz783 Qzfdf Qz2327 Qz31e Qz4f Qz159 Qz13a3 Qz173 Qz5d5 Qz44f Qz8b1 Qz1c2 Qz2323 Qz2df2 Qzcca Qzd52 Qzd64.
Import Qz31b Qz174a Qz232a Qz327 Qz876 Qz1c3 Qz32a Qz1de5.
Import Qz2d96 Qz1620 Qzc08 Qz15c7 Qz10e4 Qz1767.
Import List.
Import words alignment.
Import lemmas.
Import Qz15c7 Qz1182 Qz117f Qz1180 Qz111f Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qz23.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz450 Qz15e4 Qz15e5 Qzddb Qze50.
Import Qz15e6 Qz55.
Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz161d Qze0 Qz38a Qz63 Qz107e Qz1194 Qz67 ProtectedGlobal Qz2b5 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1626 Qz1655 Qzd1f Qzd50.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qzb04 Qz2e9 Qz16e.
Import Qz1de5 Qz2dce Qz2dcd Qz174a.
Import Qz2d90 Qz1de1 Qzfda Qz17c Qzd54 Qz6ad Qz2dc0 Qz2dbd.
Import Qz1dc1.
Import Qz2dcf.
Import Qz1768 Qz383 Qz1769 Qz1767 Qz1766 Qz1393 Qz13a3 Qz2ac Qze3 Qz5d5 Qz173 Qzc57 Qz1c2 Qz1614 Qz1615.
Import Qz176a Qzcc1 Qzd59 Qzcb8 Qz1656 Qzc0b Qz1620 Qzf7 Qz1402.
Import Qz176b Qz1050 Qz176c Qzd68 Qzce0 Qz8c7 Qz1613 Qzd1b Qz1617 Qz4fa Qz3b8 Qz1400 Qz890 Qz164a Qzfc Qz31b Qz8f Qz679 Qz8f5.
Import Qz139f Qz118b Qz118e Qzd65 Qzd66 Qzc08 Qz8c3 Qz8d5 Qzd60 Qzd5e Qzd5d Qzc0c Qz6a5 Qz6aa Qz8f2 Qzd4 Qz1 Qz54 Qz184 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e Qz159 Qz662 Qz670.
Import Qz13b7 Qz8d7 Qzcdb Qz1c6 Qz6a8 Qz8c2 Qz6a6 Qzd70 Qz10e4 Qzd5f Qzd6f Qzd71 Qz8c5 Qz378 Qz13a0 Qz118f Qzd64 Qzd5b Qzc06 Qzc09 Qz4f Qz4a.
Import Qz8b7.
Import panSem.
Import Qzd64 Qzd5d Qzd5e Qzd60 Qzc08 Qze97 Qz8c5 Qzc0c Qz6aa Qz159 Qze96 Qzc06 Qz670 Qzd5b Qz873 Qz874 Qzd4f Qzd57 Qzefe Qz18 Qzd4 Qz6a5 Qz23 Qz2ac Qzf7 Qz8c Qz4f.
Import Qz8b8.
Import Qz957.
Import Qz5d5 Qzaff Qz4a Qzb00 Qzaea.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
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
Import Qzc0b.
Import Qzd59 Qzcca Qzcb7 Qzd5a Qzd4f Qzd52.
Import Qzd5c.
Import Qzd5d Qzc0c Qzc08 Qz8f2 Qze97 Qz672 Qzc07 Qz670 Qz662 Qz4f.
Import alignment.
Import Qz15c7 Qz1d81 Qz874 Qze97 Qzd64.
Import Qz2dd0 Qz176f Qz2df4 Qz1769 Qz1656 Qz1767.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef Qzd7f Qz8b8.
Import extra.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef Qz1c3.
Import Qz1df5 Qz784.
Import Qz1df6 Qz1099.
Import Qz1df9 Qzfda Qz876 Qz32a Qz1197 Qz1652.
Import Qz2d7a Qz2d8e Qz2d90 Qz1de1 Qz17c Qzd54 Qz6ad Qz161d Qz1de4.
Import Qz2d86 Qz2316 Qz1631 Qzd2a Qz11e5 Qzcca Qz2325.
Import Qzb04.
Import Qz1 Qz450 Qz23 Qz44a Qzc14 Qz31b Qzcc3 Qz1c2 Qzd1d Qzd1b Qz1611 Qz1613 Qzd50 Qzd4 Qz4f Qz8f5 Qz318.
Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.
Import Qz1615 Qzd68 Qze0 Qz175 Qzf7 Qzd7f Qz679 Qz67 Qz174 Qze7 Qz382 Qz5ff.
Import Qz13a2 Qz118b Qzd64 Qz8b7 Qz1e Qz5 Qz3 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz8b8 Qz64 Qz159.

Import Qz2d91 Qz1626.
Import Qz173 Qz13a3 Qz1393 Qz8c7 Qz1c6 Qz8f Qz890 Qz5d5.
Import Qz2dd0 Qz1dc1.
Import Qz2df5 Qz2d9b Qz2d9a.
Import Qz2df7 Qz2de5 Qz2e5d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Example price_before_environment: first_before(binding_name "price")environment_mark(transaction_after_fresh false)=Some admission_binding.
Proof. vm_compute;reflexivity. Qed.

(* Guarded beneficiary environment and allocation without the current transaction's return. *)
Theorem guarded_beneficiary_environment_reach input ctxt s0 k first en m e lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(forall init,reached Qz1e.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall x z r,reached Qz1e.entry_call start tx_body x ->evaluate(tx_body,x)=(Some(panSem.Return r),z) ->
lower+1<=clock z ->guard x ->guard z) ->
(forall iter,lower<=clock iter ->reached Qz1e.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz1e.entry_call start tx_body en ->
evaluate(Qz8c7.fresh_tx_call,en)=(None,m) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
lower<=clock e ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->w2n sponge_frontier<=w2n bs ->
88<=w2n bs ->w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo<=w2n arr ->
block_environment_rows en bs bo ->block_environment_rows e bs bo /\environment_table_interval e bs arr /\
exists be he,let a:=(be+n2w 32)%w in
memory e a=memory en a /\
w2n sponge_frontier<=w2n a /\w2n a+8<=w2n he /\heap_ptr_at e he /\w2n he<=w2n heap_limit /\
forall q t,reached tx_body en q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\beneficiary_position t bs bo.
Proof.
intros D start guard U P Init Prior Input At Fresh Path Time Mf Seed Low Sponge BaseBs KeyLo KeyHi Arr Rows.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
assert(Te:lower<=clock en)by(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(raised_transaction_cut _ _ _ U P)as(Up & Spair).
assert(Earlier:lower+1<=clock en)by(pose proof(fresh_call_strict_clock _ _ Fresh);pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia).
assert(Ip:forall iter,lower+1<=clock iter ->reached Qz1e.entry_call start tx_iteration iter ->iteration_input_bounded iter)
by(intros iter T R;exact(Input iter ltac:(lia) R)).
destruct(guarded_decoder_origin start first (lower+1) bo arr pl rows n bs ws M B Up Spair Init Prior en At Earlier Ip)
as(decoded & recipient & Dec & (Named & Rc & Rng & RF & hp & fp & sp & Ap & _ & Room) & Al & KR).
destruct(split_caller_path (binding_name "price") environment_mark _ _ _ _ _ Path price_before_environment)as(p & Head & Tail).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct(guarded_price_gap_layout_reach input ctxt s0 k first en m p lower bs pl rows n bo arr ws decoded
D U P Init Prior Input At Named Fresh Head ltac:(lia) Mf Seed Low Sponge ltac:(lia) ltac:(lia) Rows ltac:(lia) ltac:(lia) Arr)
as(key & ts & log & buf & dir & floor & Sender & Fit & Q & Fl & Buf & Size & L & C & BoP & J & Qs & Ls & Hts & PriceWords & storage & Above & Empty).
assert(ToM:reached tx_body en(transaction_after_fresh false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ ToM(cut_path_reaches _ _ _ _ _ Head))as ToP.
pose proof(reached_trans _ _ _ _ _ _ ToP(cut_path_reaches _ _ _ _ _ Tail))as ToE.
pose proof(reached_trans _ _ _ _ _ _ At ToP)as Rp.
destruct ProofBatch0117.Qz2d7a.admission_after_output as(Closed & Allowed & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Allowed Bad Rp)as(cmd & out & Marked & Ro & Site).
pose proof(reached_selected alloc_output_mark _ _ _ _ (proj1 M) Ro Marked)as I;destruct block_output_dominates_messages as(_ & _ & _ & Only & _).
rewrite Only in I;destruct I as[<-|[]].
destruct(entry_beneficiary_geometry input ctxt s0 k lower en D U P At Te)
as(be & actual & ben & Word0 & BenLo & BenHi & BeEnd & Loc).
set(a:=(be+n2w 32)%w)in *.
destruct(Loc _ _ ToP)as(BeP & Bo0 & Lbs & Lsk & Lj).
rewrite BoP in Bo0;injection Bo0 as <-.
pose proof (proj1 L)as(h & old & fresh & Ptr & Align & Cap & BsTop & TxTop & BsName & TsName & _).
destruct(output_storage_key_binding input ctxt s0 k out admission_binding p D Ro Site)as(owner & Owner & Sk).
rewrite BsName in Owner;injection Owner as <-.
pose proof(Lbs bs BsName)as BsA;pose proof(Lsk _ Sk)as KeyA;pose proof(Lj _ J)as LogA.
set(reg:=sender_regions(fun b len=>receipt_decoded_regions bs pl rows n bo arr ts log buf decoded b len \/environment_gap bs bo b len)key).
assert(High:forall b len,reg b len ->w2n bs<=w2n b).
{ intros b len [[[[[_ H]|[-> _]]|[-> _]]|[-> _]]|[-> _]];lia. }
assert(Own:w2n bs<=w2n(block_key_address bs) ->reg(block_key_address bs)64).
{ intro H;left;left;left;left;split;[apply Qzdef.active_key_region|exact H]. }
destruct(price_environment_gap_regions input ctxt s0 k out p e lower bs pl rows n bo arr ts log buf ws dir floor key storage reg
D U P Ro Site Tail ltac:(lia) BoP J Sponge ltac:(lia) Arr ltac:(lia) Fl ltac:(lia) Low Size Fit Sender High Own Q L Qs Ls C Above Empty)
as(Le & Frame).
assert(Covers:reg(block_key_address bs)(w2n bo-w2n(block_key_address bs)))by(left;right;split;reflexivity).
assert(Inside:contained_word(block_key_address bs)(w2n bo-w2n(block_key_address bs))a)by(unfold contained_word;lia).
pose proof(Frame _ _ a Covers Inside ltac:(lia) (or_intror LogA) ltac:(lia))as Ke.
assert(BeforeOutput:w2n a<w2n bo+88)by lia.
pose proof(PriceWords a ltac:(lia) (or_introl BeforeOutput) ltac:(lia))as Kp.
pose proof(proj1 Le)as(he & _ & _ & He & _ & HeCap & _ & TsEnd & _).
split.
- intros h0 xs Bind Ready r In b0 len c size Owned Seg.
exact(mark_block_rows e bs pl rows n bo arr ts log buf reg Le h0 xs Bind Ready r In b0 len c size (or_introl(or_intror Owned)) Seg).
- split.
{ refine(layout_environment_interval e bs pl rows n bo arr ts log buf reg Le Covers _ ltac:(lia) Arr).
left;left;right;split;reflexivity. }
exists be,he;fold a.
repeat first [split;[assumption|]|split;[lia|]|split;[exact(eq_trans Ke Kp)|]].
intros q t R;destruct(Loc q t R)as(X & Y & _ & _ & Journal).
split;[exact X|split;[exact Y|]];intros env Name;rewrite X in Name;injection Name as <-.
exact(conj BeEnd(conj KeyA Journal)).
Qed.
End Qz2e5e.

Module Qz2e5f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1402 Qz1393 Qzd57 Qzd41 Qz1e Qzcc1 Qzcb8 Qzf7 Qzcc3 Qz13a9 Qz8bc Qz8be Qzce6 Qzcca Qzccc Qz6ad Qz17c Qz18 Qz23 Qze1 Qz81 Qz5 Qz3 Qz2ac Qze3 Qz1 Qz450 Qz5d5 Qz44f Qz8f2 Qzd52 Qzd4.
Import Qz1400 Qz140b Qz140a Qze2f.
Import Qz54.
Import Qzfc.
Import Qze0.
Import lemmas.
Import extra.
Import asm.
Import panLang.
Import Parameters SourceSemantics.
Import Qz4ff Qz176b Qz2326 Qz1940 Qz4fa Qz17c Qzc5c Qz1050 Qz1c2 Qz3b8 Qz1e Qz18 Qz5 Qz3 Qz81 Qz31b Qz5d5 Qz2ac Qzfda Qze3 Qz55 Qzf7.
Import alignment.
Import Qzcc1 Qzcc3 Qzcc2 Qz1941 Qz56.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz1c6 Qzc75 Qz3b8 Qzc72.
Import Qzcaf Qzcb8 Qz8f5.
Import words alignment.
Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qz44f Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz184 Qz8d7 Qz378.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz15e4 Qz15e5 Qzddb Qze50 Qz662.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz38a Qz107e Qz1194 ProtectedGlobal Qz2b5 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz1621 Qz1620 Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1655 Qzd1f.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qz16e.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef.
Import Qz1df5 Qz784.
Import Qz1df6 Qz1099.
Import Qz1df9 Qz1197.
Import Qz2d7a Qz2d8e Qz2d90 Qz1de1 Qzd54 Qz6ad Qz161d Qz1de4.
Import Qz2d91 Qz2d92 Qz11e5 Qzcca.
Import Qz2d93 Qz164a Qz1750 Qz1638 Qzd59 Qzcb8 Qz1656.
Import Qz1e07 Qz19d2 Qz1dd6 Qz1dd7 Qz1744.
Import Qz1dfa Qz1def Qz15e6 Qzb04 Qz2d94.
Import Qz1e06.
Import Qz2dd5 Qz1768 Qz2dc0 Qz2dcc Qz174a Qz231e Qz2dd2.
Import Qz176e Qz2de7 Qz2de9 Qz2de8 Qz1652.
Import Qz1dc1 Qz1d27 Qz2dea.
Import Qz2df9 Qz176b Qz1400 Qz1050.
Import Qz1fe3.
Import Qz2df0 Qz2df2.
Import Qzc70 Qz10 Qzc Qz55 Qzfda Qz63 Qz5f7 Qz3ad Qz1c3 Qz4a Qz876.
Import Qz1770 Qzc5c Qzc56 Qz71f Qzf Qz17c.
Import Qzc57 Qzc59 Qz3b8 Qz32b.
Import Qzfc Qz32a Qz281c Qz15eb Qz15ea Qz2e9 Qz31e.
Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qz44a Qze1 Qz5d5 Qzc14 Qz31b Qzcc3 Qz1c2 Qzd1d Qzd1b Qz1393 Qz1611 Qz1613 Qzd50 Qzd4 Qz159 Qz4f Qz8f5 Qz318.
Import Qz383 Qz54 Qz1392 Qz1614 Qz109c.
Import Qz1615 Qzd68 Qzd64 Qz8b7 Qz118b Qz175 Qzd7f Qz679 Qz67 Qz174 Qze7 Qz382 Qz1c6 Qz8b8 Qz5ff.
Import Qz1626 Qz13a3 Qz8c7 Qzf7 Qze0 Qz4a6 Qz173.

Import Qzc5c Qz176b.
Import Qz2dfc Qz2dfd Qzcc1 Qz281d.


Open Scope N_scope.

(* timed_beacon_system_at_invoke also exporting that the system entry state shares globals and memory with b. *)
Theorem timed_beacon_system_at_invoke2 input ctxt s0 k(sc:state 64 HostMemory.HostMemory)lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start invoke_message sc ->lower<=clock sc ->
exists b sys bo arr pl rows n bs cell,reached Qz1e.entry_call start beacon_call_site b /\lower<=clock b /\
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)sys /\lower<=clock sys /\
globals sys=globals b /\memory sys=memory b /\
FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) /\has_word b(strlit "pl")pl /\
w2n sponge_frontier<=w2n cell /\w2n cell+8<=w2n bs /\prior_withdrawal_catalog b bo arr pl rows n bs cell.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as B.
destruct(invoke_site_origin start sc M Site)as(en & mid & Ren & Fresh & Path).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Te.
destruct(reached_transaction_history_path start en M Ren)as(init & head & ordinal & ls0 & val & last & Seen & ToEn & _).
pose proof(path_clock_bound _ _ _ _ ToEn)as Ti.
destruct(before_loop_system_returns input ctxt s0 k init lower(n2w 0)0 D M B U P Seen ltac:(lia) ltac:(lia))
as(b & bret & h & hret & Rb & _ & Beacon & _ & _ & Ch & Hist & Ci & _).
pose proof(evaluate_clock _ _ _ _ Hist)as Th.
destruct beacon_call_shape as(S & A).
pose proof Beacon as Run;rewrite A in Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid0 & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(function_body guestFn_process_unchecked_system_transaction,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mb) Fn Look)as Eq;subst pc.
assert(Rsys:reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)(set_locals ls(dec_clock b))).
{ assert(CallAt:reached beacon_call_site b beacon_call b)by(rewrite S;eapply reached_child;[apply reached_root|apply seq_left_run]).
eapply reached_child;[exact CallAt|];rewrite A;apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Run)]]. }
pose proof(evaluate_clock _ _ _ _ Body)as Tb.
assert(Cb:clock(set_locals(locals b)mid0)=clock mid0)by reflexivity.
pose proof(path_clock_bound _ _ _ _ Rsys)as Tsb.
destruct(timed_beacon_witness_catalog input ctxt s0 k b _ lower D Rb Rsys ltac:(lia) U P)as(bo & arr & pl & rows & n & bs & cell & Ws & Pl & Sp & Lo & Cat).
exists b,(set_locals ls(dec_clock b)),bo,arr,pl,rows,n,bs,cell;split;[exact Rb|split;[lia|split;[exact Rsys|split;[lia|split;[reflexivity|split;[reflexivity|]]]]]].
exact(conj Ws(conj Pl(conj Sp(conj Lo Cat)))).
Qed.
End Qz2e5f.

Module Qz2e60.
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
Import alignment.
Import Base.
Import finite_map alist.
Import words alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Parameters SourceSemantics.
Import alist.
Import option.

Import panSem.
Import panProps.
Import list.
Import Qz1c6 Qz232b Qz2329 Qzfda Qz17c Qz4ff Qz450 Qz232d Qz1776 Qz230e Qz44f Qz23 Qz31b Qz6ad Qzd52 Qz2328 Qz18 Qz2ac Qz5d5 Qz81 Qz1050 Qze3 Qz1e Qz6ac Qz159 Qz173.
Import Qz5.
Import Qzc5c Qz176e.
Import Qz2df3 Qz1c2.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

(* The beneficiary word across the system prefix, at the actual beacon and loop entry, replacing the global system_environment_word. *)
Definition kloop_word {F}(start:state 64 F)lower:=forall b initial be,
reached Qz1e.entry_call start first_system_site b ->reached Qz1e.entry_call start(Seq tx_loop tx_loop_tail)initial ->
lower<=clock initial ->FLOOKUP(globals b)(strlit "be")=Some(ValWord be) ->memory initial(be+n2w 32)%w=memory b(be+n2w 32)%w.

Theorem entry_beneficiary_geometry_k input ctxt s0 k lower en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start tx_body en ->lower<=clock en ->
exists be bo key,(returning_environment_word start lower ->kloop_word start lower ->memory en(be+n2w 32)%w=Word key) /\w2n sponge_frontier<=w2n key /\w2n key+27<=w2n bo /\
w2n(be+n2w 32)%w+8<=w2n bo /\forall q t,reached tx_body en q t ->
FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\
(forall bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n(be+n2w 32)%w) /\
(forall sk,FLOOKUP(globals t)sk_key=Some(ValWord sk) ->w2n sk+64<=w2n(be+n2w 32)%w) /\
(forall log,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n(be+n2w 32)%w).
Proof.
intros D start U Pv En Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
destruct(reached_transaction_history_path start en M En)as(initial & head & ordinal & ls & rv & last & Init & ToEn & _).
pose proof(path_clock_bound _ _ _ _ ToEn)as Te.
destruct(systems_loop_word input ctxt s0 k initial lower D M Base U Pv Init ltac:(lia))as(b & Rb & Route & Loop).
pose proof(route_reaches _ _ _ _ _ Route)as ToInit;pose proof(path_clock_bound _ _ _ _ ToInit)as Ti.
destruct(block_entry_word start b lower M Base U Pv Rb ltac:(lia))as(before & Rbefore & ToB & BeB & Entry).
pose proof(path_clock_bound _ _ _ _ ToB)as Tb.
destruct(environment_locations_cut input ctxt s0 k lower D U Pv before Rbefore ltac:(lia))as(be & hp & Be & Hp & Room & Digit & Loc).
pose proof(proj1 Loc)as Sponge.
destruct location_keys_checked as(CSk & CJ & CBs & CNib & CWs).
assert(KeepAt:forall key allowed q t,forallb(Qz17c.entry_ok key allowed)(functions guestAst)=true ->
keeps_key key allowed exec_call=true ->reached first_system_site b q t ->FLOOKUP(globals t)key=FLOOKUP(globals before)key).
{ intros key allowed q t Cl K R;exact(proj2(reached_keeps_key _ _ Cl _ _ _ _ (proj1(path_mapped _ _ _ _ M Rbefore)) K (reached_trans _ _ _ _ _ _ ToB R))). }
pose proof(path_mapped _ _ _ _ M Rbefore)as Mb;pose proof(path_mapped _ _ _ _ M Rb)as Mfs.
assert(KeepBe:forall q t,reached first_system_site b q t ->FLOOKUP(globals t)(strlit "be")=Some(ValWord be)).
{ intros q t R;rewrite(proj2(reached_keeps_key _ _ environment_name_checked _ _ _ _ (proj1 Mfs) (eq_refl:keeps_key(strlit "be")outside_block_callers first_system_site=true) R)),BeB;exact Be. }
destruct(Entry(be+n2w 32)%w hp Hp Room)as(Mfirst & BoB).
assert(KeepBo:forall q t,reached first_system_site b q t ->FLOOKUP(globals t)(strlit "bo")=Some(ValWord hp)).
{ intros q t R;rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) _ _ _ _ (proj1 Mfs) (eq_refl:keeps_key(strlit "bo")outside_block_callers first_system_site=true) R));exact BoB. }
assert(ToEnF:reached first_system_site b tx_body en)by exact(reached_trans _ _ _ _ _ _ ToInit ToEn).

destruct(execute_block_beneficiary_range_cut input ctxt s0 k before lower D U Pv ltac:(lia) Rbefore)
as(st & raw & env & hdr & _ & _ & _ & _ & EnvName & RawKey & Floor & KeyEnd & cap & Top & Limit & _).
rewrite Be in EnvName;injection EnvName as <-. unfold heap_ptr_at in Hp;rewrite Hp in Top;injection Top as <-.
exists be,hp,(raw+n2w 32)%w;split.
{ intros Ret KW.
destruct(reached_entry_word input ctxt s0 k en lower D M Base U Pv Ret En Cut)as(earlier & Init2 & _ & _ & Words).
assert(earlier=initial)by(exact(unique_transaction_loop_entry start earlier initial M Init2 Init));subst earlier.
(* the word, from the allocation back to the execute_block call *)
assert(Kloop:memory initial(be+n2w 32)%w=memory b(be+n2w 32)%w)
by exact(KW b initial be Rb Init ltac:(lia)(KeepBe _ _(reached_root _ _))).
assert(Kentry:memory en(be+n2w 32)%w=memory initial(be+n2w 32)%w).
{ apply(Words hp be(KeepBo _ _ ToInit)(KeepBe _ _ ToInit) Room). }

now rewrite Kentry,Kloop,Mfirst. }
split;[exact Floor|split;[lia|split;[exact Room|]]].
intros q t Rt;pose proof(reached_trans _ _ _ _ _ _ ToEnF Rt)as R.
split;[exact(KeepBe _ _ R)|split;[exact(KeepBo _ _ R)|]].
destruct Loc as(_ & _ & _ & Skey & Jr & Bslot).
split;[intros bs N|split;[intros sk N|intros log N]].
- rewrite(KeepAt _ _ _ _ CBs (eq_refl:keeps_key(strlit "bs")after_init_name exec_call=true) R)in N;exact(Bslot bs N).
- rewrite(KeepAt _ _ _ _ CSk (eq_refl:keeps_key sk_key after_init_name exec_call=true) R)in N;exact(Skey sk N).
- rewrite(KeepAt _ _ _ _ CJ (eq_refl:keeps_key(strlit "journal")after_init_name exec_call=true) R)in N;exact(Jr log N).
Qed.

Theorem entry_beneficiary_word_k input ctxt s0 k lower en:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
returning_environment_word start lower ->kloop_word start lower ->
reached Qz1e.entry_call start tx_body en ->lower<=clock en ->
exists be bo key,memory en(be+n2w 32)%w=Word key /\w2n sponge_frontier<=w2n key /\w2n key+27<=w2n bo /\
w2n(be+n2w 32)%w+8<=w2n bo /\forall q t,reached tx_body en q t ->
FLOOKUP(globals t)(strlit "be")=Some(ValWord be) /\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\
(forall bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->w2n bs+72<=w2n(be+n2w 32)%w) /\
(forall sk,FLOOKUP(globals t)sk_key=Some(ValWord sk) ->w2n sk+64<=w2n(be+n2w 32)%w) /\
(forall log,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) ->w2n log+journal_bytes<=w2n(be+n2w 32)%w).
Proof.
intros D start U P Ret KW At Cut.
destruct(entry_beneficiary_geometry_k input ctxt s0 k lower en D U P At Cut)as(be & bo & key & W & H).
exists be,bo,key;exact(conj(W Ret KW)H).
Qed.
End Qz2e60.

Module Qz2e61.
Import Qzd4.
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
Import Qze5c Qz1870 Qz2e5 Qz3de Qz450 Qz326 Qz1da Qz1b4 Qz1b3.
Import Qz1881 Qz1874 Qzf Qzf46 Qz740.
Import Qz1898 Qz18a2 Qz171a Qz18a4 Qz1597 Qze93 Qz5f7 Qz63 Qz1880 Qz6b4 Qz189a Qz771 Qz36e Qz328 Qze6f Qz3d2 Qze34 Qz32b Qz51.
Import Qz18a5 Qzc Qz10 Qz8b4 Qze63 Qz3df Qz55 Qzd78 Qz8f Qz49f.
Import Qz60d Qz60c Qz477 Qz4f5 Qz56 Qz31b Qz479 Qz165f.
Import Qz1f53.
Import Qz1.
Import Qz1b61 Qz2c5 Qze86 Qz50 Qz4a Qz473 Qz2c2 Qz8b1 Qz1010 Qz186f Qze3 Qz718 Qze76 Qzf2.
Import Qz1b62 Qz1971 Qz1240 Qz616 Qz17c Qz3e4 Qz17a Qz1218.
Import Qz18ac Qz329 Qz173 Qz1b60 Qz1ec8.
Import Qz3c9.
Import Qzf56.
Import Qzd4 Qz3 Qz2ec Qzde Qz8c Qz197a Qz5d5 Qz3dc Qz1b5f Qz1ecd Qze1 Qz81 Qz54 Qz321 Qz3e2 Qz5 Qz1e Qz1732 Qz1872 Qz60e Qz1ece.
Import Qz18b1 Qz18b0 Qz60b Qz618 Qz36d Qz4e8 Qz172e Qz172f Qzd0e Qz18b3 Qzf1b Qz621 Qz18 Qz23 Qz2ac Qz31e Qz1ba3.
Import Qz8b3 Qze5f Qz1bea.
Import Qz18bd Qz60f.
Import Base.
Import SourceSemantics.
Import Qz1c4e Qz3 Qz1eb6 Qz1 Qz44f Qz23 Qz1eb9 Qz1ebb Qz1ebf Qzd52 Qz18 Qz186f Qzdf7 Qze89 Qz2ac Qz5d5 Qz123e Qz12a5 Qze1 Qz31e Qz81 Qz479 Qze3 Qz5 Qz12ab Qz1e Qz8f2 Qz6ac Qz173 Qz1ec3.
Import Qz185e Qz1ec7 Qzd4 Qzde Qz3d2 Qz8b1 Qz3dc Qz1ec8 Qz18bd Qz1af Qz150a Qz60f Qz1ec9 Qz8d7 Qz55.
Import Parameters.
Import extra.
Import Qz14f9 Qz12a1 Qze50.
Import Qz1ecd Qz18b3 Qz1ba3.
Import Qz1bd8 Qz1ecf Qzd04 Qzcf9 Qzcf8 Qz150a Qz17a Qzab0 Qzaaf Qzcf7 Qzaae Qz68 Qz450.

Import Qz1ed0.
Import Qz1fe6 Qz1872 Qz1871.
Import Qz123e Qz1b5e Qz18c0 Qz18bc Qz124a Qz2ec Qz60e Qz1232 Qze89 Qzfcf Qze78 Qz318 Qz1732 Qz18bf Qz5d5 Qz6f8 Qz321 Qz3e2 Qz60f Qz60b.
Import Qz54 Qz186f.
Import Qz172e Qz1010.
Import Qz195d Qz1b60 Qz1b5b Qz60d Qz172f Qz4a Qz18bd Qz8b1 Qz18.
Import Qz18ac Qz3c9 Qz2c2 Qzc14 Qz50 Qz8b8 Qzc.
Import Qz60c Qz479 Qz55 Qz3dc Qz4ac Qz1e Qz81 Qze1 Qz5 Qz3 Qz31e Qze3 Qz473 Qz477 Qz616 Qz1971 Qz197a Qzde Qz17c Qz3e4.
Import Qz8c Qze5f Qzd4 Qz1be9.
Import Qz1fe8 Qz1fef.
Import Qz1240.
Import list.
Import Qz195f Qz616 Qz1212 Qz122c Qz122d Qz1960 Qz1961 Qz1962 Qz1963 Qz1965 Qz196a Qz1970 Qz124a Qz1232 Qz1210 Qz1024 Qz1218 Qzfcf SiteEm.
Import Qz1971 Qz1fe8 Qz1fe9 Qz1fea Qz1feb Qz1fec Qz1fed.
Import Qz197a.
Import Qz1b5f Qz1b61 Qz1ff0 Qz1fee Qz18bd Qz1ed0 Qz1732 Qz172f.
Import Qz18a5.
Import Qz3e3 Qz195d Qz12c1 Qze5c Qz12d3.

Import Qz8af Qz8b2 Qz321 Qz895 Qz703 Qz1c6 Qz8f.

Import Qz472 Qz46f Qz40 Qzf03.
Import Qzf3b Qzf3d Qzf21 Qzf26 Qzf39 Qzf42 Qzf2e Qze97.
Import Qzf45.
Import Qz12d4 Qz12d2 Qze70.
Import Qz12d5 Qz12d7.
Import Qz12d9.
Import Qz12da.

Import Qz18ae Qz186f Qz1874.
Import Qz1bb1 Qz1bb2.
Import Qz1bb7.
Import Qz3 Qz5 Qz1 Qz2c8 Qz2b5 Qz17b Qz2c Qz899 Qz8b0 Qz378 Qzde Qz8b1 Qz8b5 Qz1da Qz1b3 Qz81 Qz54.
Import Qz8b6 Qzd65 Qzd66 Qzddd Qz18 Qz17c ProtectedGlobal Qz17a Qz159 Qz4f Qze3.
Import Qzdde Qz3c8.
Import Qz8c Qz190 Qz4c6 Qze66 Qz4c0 Qz4b7 Qzd4 Qz4a.
Import Qze67 Qze6a Qze68 Qz173 Qz479 Qz31e Qze50 Qzdf7 Qz473 Qz2ac Qz120 Qzdb.
Import Qze6b Qze6c Qz2ee Qz2c2 Qz1a9 Qze65 Qz10 Qzc Qz477 Qz55.
Import Qze72 Qze73 Qze6f Qze71.
Import Qze92.
Import Qzf07 Qzf02.
Import Qzf0a Qzf44 Qzf43.
Import Qz1596 Qz50 Qz3c9 Qz3e4 Qz8b4 Qze93 Qz704 Qz4e8 Qz3d2.
Import Qz1597 Qz159a Qz1b9 Qz1b0 Qz68.
Import Qz1883 Qz1885 Qz1881.
Import Qz188f Qz188b Qz188a Qz1889 Qz3b9 Qz1374 Qze63 Qz2ec Qz1890 Qz1892.
Import Qz1893 Qz1898 Qz1899 Qz189a Qzf46 Qz1e Qze1 Qz450 Qzf Qz23 Qz2e5 Qz63.
Import Qz157c Qz157e.
Import Qz86b Qz86d Qz1958 Qz466 Qz740 Qz1b4 Qz60b Qz1959 Qz1ba3 Qz1b9b Qz5f7 Qz3d1 Qz1bd Qz759 Qz749 Qz741 Qz89d Qz6f6 Qz3d0 Qz1af Qz3c3 Qz2e2 Qz8ad Qz6f8 Qz74a.
Import Qz1ba4 Qz3be Qz4b6 Qz1957 Qz3ca.
Import Qz1ba5 Qz1ba6 Qz1af9 Qz3de Qz1ba7 Qz1ba9 Qz1baa Qz1af0 Qz1bab Qz1bae.
Import Qz1b72 Qz1aea Qz1582 Qz189e.
Import Qz1bb0 Qz1b07 Qz127b.
Import Qzf47 Qz31b.
Import Qz1fc4 Qz15aa Qz1ff1 Qz1fce Qz1bb4.
Import Qz15a3.
Import Qz1ff2.
Import Qz1ff3 Qz1fd9 Qz1fda Qz1f3e Qz1ff4.
Import Qz18b3 Qz5d5 Qz18ad Qz1bb3 Qz1b73.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import Qz1fc3 Qz1fbc Qz1882 Qz1881 Qz6f8 Qz1874 Qz89d Qz1ed0 Qz1ecd Qz1ecf Qz1fcf Qz1fd0 Qz60b Qz1fd1 Qz1fcd Qz1898 Qz1959 Qz1fcc Qz1f7 Qz1f0 Qz1f1 Qz208 Qz19fb Qz19fe Qz1454 Qzcb8 Qz8ad.
Import Qz1ff5.
Import Qz1fe6 Qz1ff6 Qz1fe5.

Import Qz1bd8 Qz8af Qz18b1 Qz18ae Qzd04 Qz150a Qz18b3 Qz1e Qz18 Qz3 Qz5 Qz81 Qz4a Qz450 Qz23 Qz1 Qzd4 Qze3 Qz54 Qz3dc Qz618 Qz621 Qzaae Qzcf7 Qzab1 Qzab0 Qzaac Qz1bd7 Qz1bd3 Qzaa5 Qz870 Qzaa4 Qz31e Qzaa6 Qz610 Qz18ad Qz1bb4 Qz1ba3 Qz1bb7 Qz5d5 Qz36d Qz17a Qze1 Qzaaf Qzcf8 Qzcf9 Qz17c Qz3e4 Qz1bb3 Qz1b73.
Import Qz8b1 Qz55 Qz1fc5 Qz15aa Qz15ac Qz8c Qz1b3 Qz1b0 Qz1bd Qz1a9 Qz1b9 Qz189e Qz1893 Qz188a Qz1da Qzc Qz10 Qzde Qz2ec Qz63 Qz2c.
Import Qz1fc7 Qz1fc6 Qz1f3e.

Import Relations.
Import Qzfb4 Qz1b13 Qzf46 Qz1fc6 Qz5d5 Qz6f8 Qz31b Qz189a Qzf47 Qz1b4 Qz1b3 Qz1 Qz8b1 Qz4a Qz6f5 Qz2e2 Qz1bd Qz3b9 Qze3 Qz2ac Qz1fce Qzd4 Qzf Qz2e5 Qz3de Qz1fc7 Qz3cf Qz2eb Qz1da.
Import Qz1ff3.
Import Qz1957 Qz1958 Qz60b Qz1874 Qz1882 Qz71b Qz86b Qz3d1.
Import panSem.
Import Qz6ed Qz6f5 Qz86b Qz71b Qz1374 Qz63 Qz6b4 Qz60f Qze6f Qz1597 Qzde Qz4a Qzd4 Qz3b9 Qz50 Qz54.
Import Qz1890 Qze93.
Import lemmas.
Import Qz3 Qz5 Qz1 Qza Qz1a Qz18 Qz2e Qz2f Qz1c Qz7 Qz9 Qz4 Qz19.
Import asm.
Import Qz77 Qz28 Qz20 Qz21 Qz27 Qz38 Qz37 Qz76.
Import Qz83 Qz7f Qzcf Qzc8 Qzc7 Qzc Qz10 Qz80.
Import Qz4d Qz67 Qz5c Qz8c Qz50.
Import Qz51 Qz68.
Import Qzd1.
Import Qzd2.

Import Qzd3.
Import Qzd4 Qz4a Qz4e Qz63 Qz9f Qzdd Qz42 Qz73.
Import alignment.


Import Qz148 Qz3e4.
Import Qz462 Qz467 Qz2dc Qz17a Qz16f.
Import Qz325.

Import Qz487 Qz1310 Qze6f Qz1303 Qz12fe Qz8b1 Qzdde.
Import Qz1311 Qz130c Qze92 Qz130b Qz1312 Qzf3d Qz46c Qz2e2 Qz1b3 Qz1b9.
Import Qz2b4 Qz46d Qze6a Qzf0 Qze68 Qze6b Qz477 Qz40 Qz150 Qz1305 Qz478.
Import Qz1314.
Import Qz713 Qz492 Qz494 Qz48c Qz1316 Qz2dd.
Import Qz496 Qz17b Qz2b2 Qz1317.
Import Qz1339 Qz1331 Qz1332 Qz1333 Qz1327 Qz131b Qz1338 Qz1337 Qz1336 Qz489 Qz48e.
Import Qz12c1 Qz133b.
Import Qz133e Qz1347 Qz1348 Qze67 Qz133f.

Import Qz48a.
Import Qz12d2 Qz5d5.
Import Qzc Qz10 Qz3 Qz5 Qz4bf Qz4c4 Qz8c Qz7.
Import Qz1 Qz18 Qzd4 Qzd3 Qz149 Qzde Qz3b9 Qz6ff Qz4ef.
Import Qz415 Qz16d Qz51 Qz50 Qz68 Qz1c Qz42.
Import Qz712 Qz1ca Qz1d2 Qz4d Qz8f Qz5c Qz1cb.
Import Qz86c Qz1d1 Qz2e9 Qz56 Qz4ee Qz2c0 Qz3d2 Qzf7 Qz1c7 Qz67 Qz175 Qz3b5 Qz320 Qze4b Qz173.
Import Qze4c.
Import Qze4d Qzd81 Qzd80 Qze1 Qz2ac Qze3 Qz63 Qz6f5 Qzd7b Qz14a Qz23 Qz4a Qz2c4 Qz49e Qz2c2 Qze4a Qz1e Qz3de Qz81.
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
Import Qz1958 Qz127b.
Import Qz1f4d Qz1bb4 Qzf46.
Import Qz189e.
Import Qz1959 Qz1957 Qz188f.
Import finite_map alist.
Import Qz5 Qz3 Qz81 Qze1 Qz1.
Import Qz2da.
Import Qz42.
Import Qz2db.
Import Qz2dd Qz197.
Import Qz2de Qz2f2.
Import Qz2f3 Qz1e.
Import Qz313 Qz314 Qz315.
Import Qz316 Qz31e Qz2dc.
Import Qz323 Qzef Qz35 Qz40 Qzd4.
Import Qzd0 Qzde Qz3e5 Qz173.
Import Qz3e6 Qz2c5 Qz55 Qz3de.
Import Qz18 Qz3e7 Qz461 Qz2c2.
Import Qz325.
Import Qz148 Qzf2 Qz17b Qz17a Qz16f.
Import Qz463 Qz465.
Import Qz466 Qz468 Qz467 Qz462.
Import Qz326 Qz44a Qze3 Qz1b4 Qz1b3 Qz3e1.
Import Qz469 Qz2ac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Qz208 Qz1e Qz63 Qz218 Qz278 Qz281 Qz285 Qz283.
Import Qz287 Qz286 Qz1c2 Qz288 Qz289 Qz27b Qz27d.
Import Qz28a Qz28b Qz28c Qz28d.
Import Qz28e Qz293.
Import Qz2a3 Qz2a2 Qz2a4 Qz29f Qz29c.
Import Qz2a5 Qz2a6.
Import Qz29d Qz1b7 Qz106 Qz290 Qz173.
Import Qzc7 Qz1db Qz1a5 Qz1d7 Qz1ee.
Import Qz1b4 Qz1b3 Qz2c9 Qz2c7 Qzd4 Qz80 Qzf Qz73.
Import Qz2ca.
Import Qz2e2 Qz3b9.
Import Qz2ea Qz3c2 Qz3cf Qz3cb.
Import Qz3d1 Qzcb Qz107 Qz147 Qzb5.
Import Qz60a Qz469 Qz3e0.
Import Qz60b Qz1893.
Import Qz1bb3.
Import Qz1f4e.
Import Qz31e Qze1 Qz319 Qz458 Qz456 Qzd09 Qz61c Qz36d Qz2df ProtectedGlobal Qz31c Qz60f Qz45c Qz45f Qz3e3 Qz318.
Import Qz17b Qze3 Qz31b Qzd0a Qz332 Qz459 Qze78 Qze81.
Import Qz4f Qz67 Qz5 Qz1.
Import Qz87 Qz4d Qz4e Qz2ef Qz334 Qz76 Qz18.
Import Qz3.
Import Qz335 Qz40 Qz88 Qz11c Qz7b.
Import Qz336 Qz337 Qz81 Qz369 Qz7e Qz2d7 Qz2b0 Qz7c Qz2b1 Qz207 Qzc Qz7f.
Import Qz365 Qz8f Qz175.
Import Qzd0 Qzdf Qz393.
Import alist.
Import panProps.
Import Qz35d Qz364 Qz65 Qz2.
Import Qz394.
Import Qz395 Qz396.
Import Qz7b Qz26 Qz38b Qz30a.

Import Qzc3 Qz399 Qz79 Qz398.
Import Qz39a Qz39c Qz39b Qz39d Qz39e.
Import Qz39f.
Import Qz3a1 Qz3a2.
Import Qz3a3.
Import Qz3a4 Qz3a5 Qz35c.
Import Qz3a6 Qz3a9 Qz93.
Import Qz3e9 Qz3e8 Qz3ea Qz3eb Qz30f Qz309.
Import Qz3ec Qz443 Qz446 Qz447.
Import Qz448 Qz449 Qz411 Qz440.
Import Qz44e Qz44d Qz44b.
Import Qz2f0 Qz2f1.

Import Qz313 Qz2f4 Qz2dc Qz2e0.
Import Qz45b Qz45f Qz454.
Import Qz1b4.
Import Qz5d7 Qz32d.
Import Qz5d8 Qz5f6 Qz460.



Import Qzd1 Qzf4 Qz5c Qzf5.
Import Qzf6 Qz122.
Import MessageFields Qz4e.
Import Qz1cf Qz1d0.
Import Qz2b7.


Import Qz2e1.


Import Qz13d0.
Import Qz13d1.
Import Qz13d2.
Import Qz36d.
Import Qz13d3 Qz327.
Import Qz9c Qz40 Qz50 Qz51.
Import Qz185 Qz191 Qz1a7 Qz18f.
Import Qz167 Qz18d Qz11.
Import Qz12f2 Qz142d.
Import Qz1ae.
Import Qz1af.
Import Qz1b0 Qz1b2.
Import Qz469.



Import Qz1f4e Qz1ff7 Qz46f.
Import Qz12d5.
Import Qz1959 Qz1ae9.
Import Qz1b70 Qz1afc Qz1af5 Qz1af8 Qz1afa.
Import Qz1b0f Qz1b07 Qz127b.
Import Qz1b16.
Import Qz1b13 Qzfb0.
Import Qz189b Qz1591 Qz491 Qz48e Qz1593.
Import Qz1ff8 Qz1aea Qz1b72 Qz1bb4 Qz1bb3.

Import Qz1ff9 Qz472 Qz1af9.
Import Qz1578 Qz157b.
Import Qz1580 Qz1585.
Import Qze70 Qz157d Qz1595 Qz159f Qz15a0.

Import Qz15af Qz1981 Qz15b0.
Import Qz1afd Qz1982 Qz189f Qz1893 Qz1376 Qz1375 Qz1374 Qz188c Qz1899 Qz188a Qz1377.
Import Qzf02.
Import Qzf04 Qz4f4 Qz4f0 Qz755 Qz4f2 Qzf05 Qz4f6.
Import Qz74d Qz74e Qz757.
Import Qzf08 Qzf09.
Import Qz1afe Qzf0a Qzf2e Qz189e.
Import Qz1bb2 Qz1b73 Qz5f7 Qz189a.
Import Qz1ffb Qz1ffc Qz1582.
Import BBJump Qz1ffe Qz1594.
Import BBSwap Qz2000.
Import Qz2001 Qz2002 Qz1fc6 Qz15ac.
Import Qz2003 Qz2004.
Import Qz2005 BBPc.
Import Qz2006 Qz2007 Qz1ac2.
Import Qz2008 Qz2009 Qz200a Qz200b Qz1be3 Qz1bb6 Qz1bb7 Qz1b1b Qz1b24.
Import BBCopy Qz2065.
Import Qz1454 Qz64f Qz1238.

Import Qzea0 Qz16f2 Qz60c.
Import Qz1715.
Import Qz167d Qz16f1 Qz16f4 Qz16f5 Qz1681 Qz1576 Qz1ba.
Import Qz1714 Qz1721 Qz1720 Qz16b5 Qz14a Qzd87 Qzdb0 Qz1717 Qz1722 Qz1723.
Import Qz1b39 Qz1218.
Import Qz1b3c Qz1b3a Qz1b3b Qz1263.



Import Qz46e Qz46d Qzf42 Qzf3d Qz46c Qz1bc Qz1c Qz464 Qz46b Qz2e4 Qzf43.
Import Qz15c0 Qzf44.
Import Qz320 Qz325 Qz470 Qz105.
Import Qz15bf Qz15c3 Qzf0d.
Import Qz171e Qz201a Qz1713 Qz150a Qz15c4 Qz1712 Qz1710 Qz170f Qz171a.
Import Qz1719 Qz18c4 Qz2026 Qz2027 Qz1718 Qz1336 Qz123e.
Import Qz18c5 Qz18c9.
Import Qz1716 Qz188f Qz16f3 Qz1483.
Import Qz1231 Qz188b.

Import Qz2029 Qz1ea0 Qz2028 Qz1711 Qz314 Qz1b3d.


Import Qz1e9e Qz1ea1 Qz1bcd Qz1bcc Qz148 Qz467 Qz48c Qz494 Qz2b2 Qz492 Qz131b Qzd2 Qze93 Qz2dd Qz1c5 Qz12c1.
Import Qz89 Qz56 Qz76.
Import Qz1e9f Qz2017 Qz1b6b.
Import Qz1024 Qz102a Qz3ae Qz332 Qz318 Qz7c1 Qzc54 Qz3ab Qz11ed Qz382 Qz17a.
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

Import Qzdca Qz11fd.

Import Qz41a Qz41b.
Import Qz1386.
Import Qz1381 Qz1380 Qz6aa.
Import Qz152d Qz1528 Qz1387 Qzf0c Qz382 Qz1384 Qzdf7 Qz6ac Qzd52.
Import Qz152e Qz1343 Qzf20 Qz152f Qz1530 Qz1385 Qzf83 Qzf13 Qz137b Qzf18.
Import Qz1531 Qz138a Qz1389 Qz1388 Qz126e Qz8b7 Qzdf2.
Import Qz1567 Qz1537 Qz1536 Qz1560 Qz5f3 Qz155a Qz1558 Qz155c Qz11ab Qz1540 Qz1524.
Import Qz1382.
Import Qzd65 Qzd62 Qzd5e Qzd5d Qze99.
Import Qzf0d Qzed2.
Import Qz156a.
Import Qz145e Qz679 Qz6a3 Qze97.
Import Qzdd3 Qz1468 Qz1469 Qz146c Qzd54 Qz6ad Qz1431 Qz146b Qz143c Qz1465.
Import Qz156d.
Import Qzf7b Qzf7d Qz10bf Qzf79.
Import Qz156f Qz154a.
Import Qz1663.
Import Qzc0c Qzeed Qzef0.
Import Qz1665.
Import Qz156e Qz1378 Qz153e Qzed5.


Import Qz1669 Qz1667 Qzd60.
Import Qz166a.
Import Qz166b Qz1664 Qz1550.
Import Qz1532 Qz1522 Qz155d.
Import Qz1671 Qz1672.
Import Qz1570 Qz1666 Qz66e.
Import Qz1674 Qzdcd Qz11b8.
Import Qz1675 Qz1677 Qz1533 Qzdcb.
Import Qz1668 Qze9f Qzeb3.
Import Qz1678 Qz1673 Qz166d Qz166c Qz1466.
Import Qz6a6 Qz6a5 Qz676 Qz8c5 Qz6a7.
Import Qz167a Qz156b Qz156c Qz1569 Qz1321.
Import Qz1679 Qz1566 Qz1551 Qz1556 Qz167b Qz11fb Qz1568 Qz1ba.
Import Qz167d Qz16f1 Qz1680 Qz167f Qz16f4.
Import Qze68 Qzea0.
Import Qzddd.
Import Qze67 Qz4c0.
Import Qz100c.
Import Qze66 Qz16f5.



Import Qz1d0.
Import Qz11 Qz131c Qz712 Qz2b.
Import Qz131d Qz18f Qz1325 Qz18d.
Import Qz5d9.

Import Qz1bca.
Import Qz1326 Qz1bcf Qz202c Qz165e.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qzfd6 PlacedSites Qze8f HandlerFam3 Qze8e Qzfd7 Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz4f9 Qzfb5 Qzfb4 Qzea Qzfab Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qze77 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz101d Qzfbf Qz1017 Qz17d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz1c6 Qz100d Qz97d Qz101f Qz1020 Qz1021 Qzc14 Qze79 Qz1022 Qz1024 Qz1211 Qz11f1 Qz120d Qz1212.
Import Qz122d Qz122e Qz1216 Qz1220 Qz1221 Qz1222 LinDom LinRel Qz1225 Qz389 Qzc8d Qz122f.
Import Qz202b Qz1230.
Import Qz1714 Qz2013.


Import Qz202f Qz2030 Qz2031 Qz2032.
Import Qz2018 Qz2033 Qz2034 Qz1b3d.
Import Qz2035 Qz2036 Qz48b.
Import Qz2ef Qz2037 Qz2039 Qz135a.
Import Qz203a Qz202a.
Import Qz31f Qz32a.
Import Qzf47.
Import Qzf48.
Import Qzf4b Qzef5.

Import Qz64f Qz64e Qz629.

Import Qz45a.



Import Qz203b Qz1884 Qze50 Qz1e84.
Import Qz1e85 Qz1e87 Qz1e89 Qz1ecb Qz1e26 Qz203c.
Import Qz203f.
Import Qz2040 Qz2042 Qz2017.
Import Qz187e Qzf49 Qz187f.
Import Qz3cb Qz86a.


Import Qzf3c.
Import Qz64 Qz46f Qz1b9 Qz472 Qz489.

Import Qz471 Qz1bc Qz46e.
Import Qz48d Qz49.
Import Qz48e.
Import Qz48f Qz491 Qz499.
Import Qz715.
Import Qz2043 Qz1e83 Qz716 Qz1a.
Import Qz1218 Qz1383 Qz2044 Qz6ff Qz1262 Qz7.
Import Qz2046.
Import Qz8b8.

Import Qz458 Qz45c Qze82 Qze78 Qz44f Qz740.
Import Qz60c Qz1068 Qz477 Qz150a.
Import Qz1875 Qze76 Qz46c.
Import Qz1876 Qzf4d Qzf4c Qz1238.
Import Qz46b Qz46a.
Import Qzf51.


Import Qz4eb Qz4e9 Qz4b7.
Import Qz4c4 Qz4be Qz4b9 Qze6d Qze6e Qz4bf Qz4bd Qz4bc.
Import Qz39 Qz3a.

Import Qz1e9e Qz1b6b Qz1e9f Qz1ea0 Qz1010 Qz1bcd Qz1011 Qz1bcc Qz101e Qz148 Qz467 Qz2b4 Qz48c Qz494 Qz2b2 Qz492 Qz131b Qzd2 Qze6b Qz2dd Qz1c5 Qz12c1.
Import Qzef6 Qz1336 Qz131a Qzf4e Qz1338 Qz486 Qzebc Qzc08 Qze9a.
Import Qz10ff Qzf34.
Import Qz1349 Qz127b.
Import Qz12a6 Qz2f2 Qz332 Qz318 Qz44d Qz454 Qz453 Qz44a.
Import Qz1ea2 Qz1ea1 Qz2014 Qz2066.
Import Qz204a Qz2067.
Import Qz8ad.
Import Qz5d5 Qz1873 Qz89d Qz1874 Qz6f8 Qze3 Qzf46 Qzf4a Qzf4f Qz46d Qzf50 Qzf42 Qzf3d Qz3b7 Qz4ff Qz330 Qz316 Qz3b8 Qz31b Qz463 Qz8b1 Qz3e7.
Import Qz6e0 Qz2e0 Qz1877 Qz187d Qz630 Qz1880 Qze5c Qz1870 Qz323 Qz6f9 Qz1732 Qz8b4.
Import Qz1b6d Qz1959.
Import Qze6f.
Import Qz2c3 Qz2c0 Qz1bf Qz2b7.
Import Qz2c4.

Import Qz6b3 Qz6b4.

Import Qz6bd.
Import Qz2bd Qz6af Qz6b0.
Import Qz2be Qz1274 Qzd7a Qz76 Qz6b2 Qz6ae.


Import Qz2e3 Qz2c8 Qz2c7.
Import Qzec Qzeb Qz1b0 Qz2c.
Import Qz3bd Qz2eb Qz1b3 Qz1bd Qz2ea.
Import Qz2c9 Qz149.
Import Qz3bf.
Import Qz3c0.
Import Qz2ed Qz3c1 Qz3c2 Qz2ca Qz2e2.
Import Qz2b5 ProtectedGlobal Qz1af Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9.
Import Qz3d1 Qz3cd.
Import Qz3d3 Qz3dd Qz3db Qz3dc Qz2ee Qz1a9 Qz55.
Import Qz3df Qz3e1.
Import Qz1da Qz321 Qz326 Qz1c7 Qze1 Qz1e.
Import Qz23.
Import Qz17c Qz3e4 Qz17b Qz17a Qz479 Qz31e Qz473.
Import Qz60b Qz60d Qz3e2 Qz327 Qz60a Qz469.
Import Qz60e Qz717 Qz611.
Import Qzd3 Qz4e8 Qz2c2 Qz3de Qz706.
Import Qz6c4 Qz2bf Qz2b6.
Import Qz1276 Qz63.
Import Qz1275 Qz1278 Qz1279 Qz1273 Qz1277 Qz6f5.
Import Qz127a Qz136b Qz1352 Qz718 Qz6b1 Qz1369 Qz1350 Qz134e Qz378 Qz1044.
Import Qz136c Qz136e Qz136f.

Import Qzf21 Qzf22 Qzf25.
Import Qzf64 Qzf26.
Import Qz1596 Qz1598 Qz1599.
Import Qz1887 Qz1888 Qz1886 Qz1882 Qz1885.
Import Qz1889 Qz3ca Qz3be Qz4b6 Qz2ec.
Import Qz704 Qz1b4.
Import Qz1375 Qz1893 Qz188b.
Import Qz202d Qz60f Qz86b Qz71b.
Import Qz324 Qzef Qz173.
Import Qz325.
Import Qz464.
Import Qz2049 Qz202e Qz2045 Qz465 Qz189a Qz2e5 Qzd7b.
Import Qz1881 Qz3d2.
Import Qz1f4d Qz195a Qz1b6e Qz1958 Qz188f Qz3b9 Qz466 Qz1374 Qz1597 Qze93 Qz188a.
Import Qz2068 Qz2006 Qz450 Qz2028.
Import Qz2069.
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



Import Qz4bd.
Import Qz1576 Qze6c.

Import Qzf64.
Import Qzfb1 Qz1886 Qz1882.
Import Qz1887 Qze66 Qze6e Qzf23 Qze6d Qz4c4 Qz4c0 Qzf24.
Import Qz190 Qz4c6.


Import Qz1784.
Import Qz1321.
Import Qz1982.

Import Qz1b28.
Import Qz75.
Import Qz1b34 Qz1b2b Qz1577 Qz2ef Qz19d2 Qz1b33 Qz1b2a Qz18b4 Qzfbb Qz123d Qz1b16 Qz49.
Import Qz4b5 Qz1b1d.
Import Qz1b38 Qz15b0.
Import Qz1b43 Qz1b48.

Import Qze68 Qz1b47 Qz1ca Qz1984.


Import Qz1b27 Qzfcc Qz1a8 Qz1197 Qz1abc Qze6a Qz17d Qz165e Qzf98.
Import Qz1b4b.
Import Qz1b4e.


Import Qz1b4f Qze01 Qz1b50.

Import Qz1af7.
Import Qz1b54.
Import Qz1ae8 Qz1582 Qzf33.

Import Qzf27.
Import Qz12d3 Qze70.
Import Qz12d4.
Import Qz470 Qz899.
Import Qz1d11.
Import Qz206a Qz206b Qz2008 Qz2069.
Import Qz1ac0.
Import Qze89.
Import Qz1011 Qz978 Qz1b58 Qz370.

Import Qz4bc Qzd1 Qzdd Qz4b9 Qz51.
Import Qzf21 Qzf06.
Import Qz1305 Qz1303.
Import Qz1b44 Qz48b Qz3c6 Qz4e8 Qzd0e.
Import Qz1b59 Qz132e.
Import Qzf61 Qzf26.
Import Qz12fe Qz15a6 Qzdde.
Import Qz1b3f Qz1b5c Qzdbc.
Import Qzf59.
Import Qzf57 Qzf5c.
Import Qzf5d.
Import Qz1369 Qz1279 Qz170f.

Import Qz18a4 Qz195a Qz463.

Import Qz18a5 Qz18ad Qz60f Qze82 Qz458 Qz45c Qz12a6 Qz321.
Import Qz195c.
Import Qz195b Qz461 Qz2c5.

Import Qz18ac.
Import Qze91 Qz49e Qz2c4 Qze43 Qz4b6 Qz378 Qz68 Qz2c2 Qz704 Qze72 Qzd7b.

Import Qzd78 Qzf5e Qze75 Qza1 Qzf3 Qz4d.

Import Qzf56.
Import Qz88c.

Import Qz1d1 Qz1d2 Qz3e6 Qz3e7 Qz3e5 MessageFields.


Import Qz1b5d Qz1b62 Qz172f Qze86 Qz136c Qz197f Qz172e.
Import Qz1b63 Qz18bd Qz3dc Qz1980 Qz10ff.
Import Qzf6b Qz86c Qz2c0.
Import Qz8b1.

Import Qz6c0 Qz135f Qz6ba Qz1273 Qz1271 Qz6b7.
Import Qz1895 Qz1897 Qz189b Qz157c Qz1894 Qz1372 Qze6f Qz4b7.
Import Qz189c Qz189d Qz1587 Qz1594 Qz2ee Qz3c8 Qze63 Qz3c9.
Import Qz159b Qz159a Qz1596 Qz1597.
Import Qz1889 Qz1881 Qz6f5.

Import Qz1867.
Import Qz18a0 Qz1899.
Import Qz1b65 Qz1376 Qz188c Qz136f Qz1377 Qz188e.
Import Qz1374.
Import Qz1b64 Qz1be8.
Import Qz1bea Qz1240 Qze5f Qz171a.




Import Qz1b4c Qz491 Qz48e Qz48f Qz490 Qz1cd Qz101f Qzd7f.
Import Qz1b4a Qz1bee Qz1b49 Qz712 Qz1c.
Import Qz188b Qzf46.
Import Qz1981 Qz1b42.
Import Qz1be7 Qz1be6 Qz186f Qz1b67.

Import Qz1c18 Qz1c17 Qz165f.
Import Qz872 Qz479 Qz71b.
Import Qz2e5.
Import Qz1b6c Qzf2 Qz1b9 Qz133e Qzf0c Qz1349 Qz1364.
Import Qz1959 Qz1b6e Qz1311 Qz188a Qz1375.
Import Qz1afe Qz188f Qz1957 Qz189f Qz189e.
Import Qz1aff Qz1aea Qz1ae9.
Import Qz1958 Qz1b66 Qz1893 Qz1b68.
Import Qz1b08 Qz1afc Qz1afa Qz1b4.
Import Qz1b6f Qz1aa2 Qz1af8 Qzf0d Qz1828 Qz1af5.
Import Qz1b10 Qz1ab1.
Import Qz1b71 Qz1b70.
Import Qz1b11 Qz1b0f Qz1b73 Qz5f7.
Import Qz1b1c Qz1b1b Qz1bb7.
Import Qz1b1e Qz1ac2.
Import Qz1b25.
Import Qz1b24.
Import Qz1bbe.
Import Qz1be5 Qz1be4 Qz1be3.
Import Qz1b36 Qz1b35 Qz1b29 Qz1983 Qz1010.
Import Qz1b56.

Import Qz46d.
Import Qz1b0 Qz471 Qz472 Qz46f Qz46c Qz40.

Import Qz473.
Import Qz17b Qz16f Qz17a Qz466.
Import Qz474 Qz469 Qz1b3 Qz2c Qz1a9.
Import Qz475 Qz476.

Import Qz477.
Import Qz478.
Import Qz47c.
Import Qz47d.
Import Qz47e Qz47f.
Import Qz480 Qz482.
Import Qz3b9 Qz2e2.
Import Qz3c3 Qz2c8 Qzd2 Qz149 Qz3be Qz2ec Qz3d2 Qzde.
Import Qz486 Qzd3.
Import Qz488 Qz489 Qz2b4 Qz2b2 Qz462.
Import Qz48a.
Import Qz48c.
Import Qz495 Qz3e4 Qz3df.
Import Qz2b5 Qz496 Qz497 Qz3c0 Qz3c5 Qze4 Qz3bf Qz3d1 Qz2e3.


Import Qz1beb Qz1b51 Qz1b4d Qzf0 Qz3de Qze50.
Import Qz498.
Import Qz12c1 Qze93.
Import Qz1cb Qz178 Qzf9 Qz177 Qz176 Qzc Qz10 Qz11 Qzc7 Qz80 Qzcf Qz106.
Import Qz1cc Qz1c7.

Import Qz1bec Qz1b26.
Import Qz67d.

Import Qz1c29 Qz1bef Qz12d2 Qz1c2a Qz1bed.
Import Qz1c1a Qz1c19 Qz1c1b.
Import Qz1c1c Qz1c1f Qz1c20 Qz1c1e Qz1c1d.
Import Qz1c21.
Import Qz1c2b Qz1c22.
Import Qz8c3 Qz515.
Import Qz5ae Qz50e Qz5b7 Qz640 Qz63e.
Import Qz16b Qz873 Qz50 Qz5b2 Qz5b6 Qz189 Qz54b.
Import Qz679 Qz384 Qz15a Qz5b0.
Import Qz8d5 Qz672 Qz662 Qz8d6.
Import Qz3ba Qz8cc Qz8d8 Qz3b7.
Import Qz66f.
Import Qz150 Qzcde Qzaa1 Qz4f5 Qz16a Qza9f Qz3b5 Qzef Qz906.
Import Qzcdf Qzc01 Qz9d.
Import Qzceb Qzce5.
Import Qzded Qzad2.
Import Qzdee.
Import Qzddb Qzdef Qzdf0.
Import Qzdf1.
Import Qz127b Qz3e3 Qz5f8.
Import Qzf19 Qzf76 Qzdf2 Qz158.
Import Qzeff.

Import Qzf83 Qzebc.
Import Qz127c Qz127d.
Import Qz127e.
Import Qzef0 Qzed2 Qzefe Qzf79 Qzf84 Qzf7b Qzeed.
Import Qz1281.
Import Qz1282.
Import Qz12ae.
Import Qz8b7.
Import Qzd65 Qze99.
Import Qz2f2 Qz197 Qz12ac Qz455 Qz129b Qz12ab Qzd6f Qzdda Qzcee Qzd14.

Import Qzcc9 Qz8d7 Qzd13 Qz8e9 Qze78 Qz8e8 Qzc74 Qzab6.
Import Qz1c4a.
Import Qz6a8.
Import Qzd5d.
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
Import Qzd66.
Import Qz670 Qze97 Qze96 Qze98.
Import Qzddd.
Import Ast HostMemory.
Import Qz1c49 Qz12a0 Qzbfc Qz12ab.
Import Qzf6e Qz2c8 Qzf6f Qzf71.
Import Qzebd Qzec2 Qzf76 Qzeed Qzd62 Qz4e8.
Import Qzf7a Qzed2 Qze9c Qze96.
Import Qzed5 Qzf7c.
Import Qzef0 Qzf7d Qzf7b Qzf14 Qzf13 Qzf15.
Import Qzf83.




Import Qz185e.
Import Qz8d5.
Import Qz663 Qzc07.
Import Qzd5e Qzd5d Qzd5f Qz8c3.
Import Qzd64 Qzd6f.
Import Qzd71.
Import Qzdf2 Qzd60.

Import Qzdf4.
Import Qzf0f.

Import Qzefe.
Import Qze19.
Import Qzdda Qz197 Qz8d7 Qzd13.
Import Qzddb.
Import Qzde3 Qzde4 Qzcdb.
Import Qze1a Qzddc Qzdf7 Qzcda Qzcbf Qzcca Qzde6 Qzdef.

Import Qze31 Qze32 Qze3f.
Import Qze41 Qzef6 Qzf0c Qz1283 Qz1284 Qzf01 Qz1285 Qzf1c Qz1286 Qzf18.
Import Qz8f2 Qz1287.
Import Qze1c.

Import Qz1296.
Import Qz12b4 Qz12b3 Qz12b8.
Import Qz12ba Qz12bb Qz128a.
Import Qz12bc Qz1288 Qz12be.
Import Qzeb2.
Import Qze98 Qz1710 Qz170f Qzc0c Qzd65 Qz8c5 Qz1270 Qzc08 Qzc06 Qz11ab.
Import Qz128b Qz128d Qz128c Qz1291 Qzebc.
Import Qz1299 Qz1298 Qz127c Qz12bf Qz1293 Qz1292 Qz1828 Qz1c4b Qz1c4c.
Import Qzf84.

Import Qz56 Qz42 Qz378 Qz154 Qz384 Qz629 Qz74.
Import Qz1c7 Qz600 Qz62f Qz5ff Qz62d Qz5d5 Qz330.
Import Qz631 Qz630 Qz628.
Import Qz632 Qz645 Qz646 Qz640 Qz5ad Qz158 Qz189 Qz16b.
Import Qz647 Qz649 Qz648.
Import Qz64a Qz50e.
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
Import Qz6a6 Qz6a2 Qz6a3.
Import Qz6a7 Qz6a8 Qz6a9 Qz64c.
Import Qz6aa Qz677.
Import Qz8d1 Qz8d2.
Import Qz8d3 Qzfc Qz2e9 Qz88e Qz320.
Import Qz8df Qz8eb Qz6ad Qz4a6.
Import Qz8ec Qzbe7.
Import Qzcc5 Qz8bc Qz5bd Qz8db.
Import Qzcc6.
Import Qzcc7 Qz8e8 Qz8e9 Qzcc8 Qzab6.


Import Qzcc9 Qz129b.
Import Qz12ca Qz1c52 Qz1c53 Qz1c51 Qz1c4f Qz1c4d Qz185f Qz1c4e Qze99 Qz1297 Qz1295.

Import Qze1b Qzdf5 Qzcee Qzd14 Qze2c Qzd0e Qz621 Qz670.
Import Qz12ad Qze97 Qz1281 Qz1280 Qz127e Qzf19.
Import Qz1282 Qz129a Qz12af Qz12b2.
Import Qz1c54 Qz185d Qz1c55 Qzf79.
Import Qz187b.
Import Qz150 Qz708 Qz5bb Qz389.
Import Qz709 Qz4f8 Qze7 Qz64 Qz1c6.
Import Qzbfd Qzcbb Qzcbc Qzc49.
Import Qzad2.
Import Qz1e Qze3d.
Import Qze0 Qz54.
Import Qz1c57 Qz1c56 Qze3e Qz906 Qzab5 Qz1c50 Qz186f.

Import Qz2b5 Qz36d Qz1da Qz55 Qzc Qz10.
Import Qz76 Qzbce Qz12c6 Qz334 Qz12c5.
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

Import Qz17c Qz159b Qz159a Qz159d Qzf07 Qzf0a Qz1b9.
Import Qz1c21 Qz1c22 Qz1c1f.
Import Qz1b27 Qz1899 Qz188c Qz1b51.
Import Qz36e Qz12c7 Qzc54 Qz1c23.

Import Qzf34 Qzf36.
Import Qz11c7 Qz1ae7 Qz450 Qz23 Qz624 Qz625 Qz121d.
Import Qz1aef Qz4f5 Qz4bb Qz1c Qz1d2 Qz185 Qz1af2 Qz1af1.
Import Qz1892 Qze6a Qze68 Qz1af6.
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
Import Qz1f0 Qz1f1 Qz1f7 Qz3e1 Qz14ef Qz19d6 Qz19ea Qz8a8 Qz186d Qz84c Qz208 Qz8a7 Qz85b Qz854.
Import Qz1a95 Qz19fb Qz19fe Qz1454.
Import Qz1a97.




Import Qz1ab1.

Import Qz1ab9.
Import Qz1abb Qz1abe Qzf98 Qzfa2 Qz1abd.
Import Qz1abf Qz1ac2.
Import Qz1ac3 Qz1ac7.
Import Qz1ab4 Qz1ac9.
Import Qz4f6 Qze6c Qze71 Qze73.
Import Qz17d.
Import Qz1aca Qz1acb Qz1ac1 Qz1ac0 Qz12d4 Qz12d2.
Import Qz1acc Qz1017 Qz120 Qzdb Qz1acd Qz1ad9 Qz1595 Qz47f Qz1593 Qzfc1 Qz1ada Qzf9a Qzfb0.
Import Qz1011.
Import Qz1b1c Qz1b1f Qz1ade Qz1adc.
Import Qz1abc Qz1b1d Qz1b16 Qz49 Qz1ae2.

Import Qzc01.
Import Qz165b.
Import Qz1aaf Qz1b11 Qz1b10.
Import Qz1b1e.
Import Qz1b20 Qz4f2 Qz1b21 Qz1b22 Qz1b23 Qz1b24.

Import Qz1afe Qz15af.


Import Qz1368 Qz1352 Qz1350.
Import Qz335.
Import Qz1370 Qz1363 Qz6c0 Qz1270.
Import Qzd1.
Import Qz710 Qz1371.
Import Qz1128.
Import Qz134f Qz1d0 Qz1373 Qz136e.

Import Qzdcd Qzdd3.



Import Qz1896 Qz1323 Qz1273 Qz135f.
Import Qz148.
Import Qz1279 Qz1369.

Import Qz1828.


Import Qze86 Qz10ff.
Import Qz18a1 Qz18ac Qz8b3.
Import Qz15b0.
Import Qz18ba Qz18b9.
Import Qz1866.
Import Qz1432.
Import Qz167 Qz12f.
Import Qz154 Qz156 Qz152 Qz86.
Import Qz155 Qz169 Qz16c.

Import Qz17e Qz183.
Import Qz14e.
Import Qz186.
Import Qz187 Qz188.

Import Qz500.
Import Qz501 Qz166.

Import Qz50f Qz5b1.
Import Qz153 Qz6b8 Qz6b7.
Import Qz6b9 Qz6b6 Qz569.
Import Qz1c5a Qz6ba.
Import Qz509 Qz507 Qz165 Qz50d Qz50c Qz164.
Import Qz514 Qz163.
Import Qz151 Qz51c Qz505.
Import Qze9d Qze95.
Import Qze9e Qze9f Qz582 Qzea2.
Import Qzd84 Qz52c Qz54d Qz521 Qzea3 Qzea4 Qzea5 Qze94 Qzea7 Qz52d Qz2f5 Qzead Qz527.
Import Qzeae Qzeb5 Qzea8.
Import Qzeb6.
Import Qzeb7 Qzeb8.

Import Qzee5 Qzee1 Qzee4.
Import Qzee9 Qzed4.
Import Qzcd5.
Import Qzef9.
Import Qzefd Qzefa.
Import Qz64c Qz334.
Import Qz1c21 Qz1c22.
Import Qzf2f Qzf30 Qzf32 Qz61f.
Import Qzf33 Qz157f.
Import Qz1889 Qz1893 Qz1881.
Import Qz1ab8 Qz1a9f Qz1ae7 Qz121d Qzcf2.

Import Qz1b6f Qz1af4.
Import Qz1aff Qz1895 Qz1aeb Qz1312 Qz476.
Import Qz1af8 Qz1374 Qz1af5.
Import Qz121e Qz11c7 Qz927 Qzd2a.
Import Qz1580 Qz1577 Qz157d Qze6b Qz1576 Qz165d Qze72 Qz165e.
Import Qz1660.
Import Qz1b08 Qz189c Qz1375 Qz1867 Qz1372 Qz1377.
Import Qz1784 Qz1b0b Qz17f8.
Import Qz1c5e.
Import Qz1ba8.




Import Qz89b Qzd79 Qz5f7.

Import Qz718 Qz6b1 Qz172e Qz172f Qz1730.

Import Qz1c60 Qz1980 Qz1376 Qz136c Qz1b5d Qz188e Qz136f.
Import Qz18bd Qz18a0.
Import Qz188c Qz189f Qz188a.
Import Qz1874 Qz1898 Qz1957.
Import Qz1be6 Qz1981 Qz1b67.
Import Qzcd0.
Import Qz957 Qzaff Qzb00 Qzaea.





Import Qz8dd Qz8de.

Import Qzae4 Qzae5 Qzb01 Qzae6.
Import Qzb9d Qzba0 Qzc4a Qzc53 Qzc55 Qzc7f.
Import Qzc80 Qzc75 Qzc49.
Import Qzcb0 Qzcaf Qz1c3 Qzcb3.
Import Qzcb9 Qzd1f Qzd20 Qzd21 Qzd22 Qzd23 Qzd45 Qzd43 Qzd41 Qzd46 Qzd57 Qzd58.
Import Qzd59 Qzcb7 Qzd5a.
Import Qzd4f.
Import Qzd6f Qzd71.
Import Qzde3 Qzde4 Qzcdb.

Import Qz1284 Qz1285.
Import Qz1286 Qz1287 Qz128a Qz1280.
Import Qz1295 Qz1297 Qz12b4 Qz12b3 Qz12b8 Qz12ba Qz12bb.
Import Qz4bf Qz4ef Qz415.
Import Qz16d Qz712 Qz1ca Qz5c.
Import Qz1cb Qz86c Qz1d1 Qz4ee Qz2c0 Qze4b.
Import Qze4c Qze4d Qzd81 Qzd80.
Import Qze4e Qze49 Qz4e7 Qze4f Qzdbb Qzdb3.
Import Qzf53 Qzf55 Qzf62.
Import Qzf61 Qzf65 Qzf66 Qzf64 Qzf63.
Import Qzf6b Qzf6d.

Import Qzf94 Qzf95.
Import Qz12d1 Qz12dd Qz12da Qz12e2 Qz12e7.


Import Qz12e9 Qz12cd.


Import Qzf74 Qz871.
Import Qzf75.


Import Qzf90.
Import Qzf92.
Import Qzf93 Qzf91.
Import Qzf96.
Import Qz12eb.
Import Qz105f Qz12fc Qz12ea.

Import Qz1c65 Qz12fd.

Import Qz187b.

Import Qzf44 Qz1c66.
Import Qz1cd5.
Import Qz1c17 Qz1cd6.
Import Qz1cd7 Qz1cda.
Import Qz1cdb Qz1cdc Qz1cd3 Qzf57.
Import Qz1cdd Qz1ce1.
Import Qz1ce4 Qz12e8 Qz1cca.
Import Qz1ce9.
Import Qz1cea Qz3be.
Import Qz1959 Qz1ceb.
Import Qz1cec Qz12d5.

Import Qz1ced.
Import Qz1cee Qz472 Qz2e5 Qz46f.
Import Qz1cf7.

Import Qz1c5c Qz1c5d Qz1c5f.

Import Qz2e1.

Import Qz1282 Qz1281.
Import Qz1c59 Qz1c4e Qz1c58.
Import Qzed Qz4b5.

Import Qz130c Qz1bf0.

Import Qz1304.
Import Qz1cf8 Qz1305 Qz1bf1 Qz1b51 Qz1c1f.
Import Qzf3b Qzf39.
Import Qz133d Qz1310 Qz130e Qz12fe Qz130f Qzf3d Qzf42.
Import Qz133e.
Import Qz1899 Qz1300.
Import Qz1c4d.
Import Qzf76.

Import Qzf77 Qzf11.
Import Qzf86 Qzf87 Qzf78.
Import Qzf88.
Import Qz1296 Qz1299.
Import Qz12bc Qz12de Qz127f Qz127e Qz129a Qz12e4.
Import Qz12e6.
Import Qz18d.
Import Qzf84 Qz12e5.
Import Qz1c23 Qz189e Qz12c1 Qz127b Qz188f Qz188b.


Import Qz14b Qze9b Qze9a.
Import Qze9c Qzebd Qzec2.
Import Qzf00.
Import Qz1c3a Qz1556 Qz1466 Qz1844.
Import Qz1551 Qz1566 Qz1560 Qz1538.
Import Qz155d Qz16ea Qz1561 Qz153f.




Import Qz717 Qz186e.
Import Qz123e.
Import Qz630.
Import Qz1c2b Qz1cfa Qz152f Qz1c2d Qz1c5b Qz1cfb Qz1197.
Import Qz31c Qz457 Qz2df.
Import Qz459.

Import Qz45b Qz32d Qz32f Qz32c Qz5d1 Qz5d4 Qz314 Qz5d3 Qz5d0.
Import Qz76 Qz75 Qz8 Qz4.
Import Qza Qz44c Qz9 Qz19a.
Import Qz458.

Import Qze37.
Import Qz478.

Import Qze38.
Import Qzf6e.
Import ReachReturning Qzf8a.


Import Qzf1e.
Import Qz206d Qz1f22 Qz1cf9.
Import Qzf89.
Import Qze67.
Import Qzf70 Qzea0 Qze68.

Import Qzd7f.
Import Qz1a8 Qze4a Qzf22 Qz702.

Import Qzf72.
Import Qz9e Qz2b4.
Import Qz2c7.
Import ReachKey Qzf97 Qzf8c Qzf8b Qzf71 Qz2c8.
Import Qz608 Qzab1 Qz31d Qz609.
Import Qz332 Qz454.
Import Qzbcc Qz19b Qz9a.
Import Qzbcd Qz622.
Import Qzbce Qzbcf Qzcfd Qz651.

Import Qzcfe.
Import Qz4c4 Qz494.
Import Qz6ff Qz190.
Import Qz700 Qz175 Qz480.
Import Qz701.
Import Qz872 Qz1cc.


Import Qz157 Qz80.
Import Qz2071 Qzf6c Qz185 Qzf73.


Import Qzeb2 Qz508.
Import Qzed3 Qzeef Qzef5.


Import Qz2073 Qz2072 Qz2070 Qz206f Qz165f Qz1bee Qzf6f.
Import Qzf46 Qzf Qzf52 Qzf28 Qze6a Qzf51.

Import Qz1a99 Qz1a9c Qz1a9d Qz1a9b Qz46d Qzf50 Qz325.

Import Qz1aa2 Qz152b.
Import Qz1aa9 Qz1aac Qz152c Qz1aad.



Import Qz207c Qz207a Qz2079 Qz2078 BBCall Qz2075 Qz2074 Qz207d Qz1a9e Qz1aba Qz1ab5 Qz1ab3 Qz1aae Qz1aa3 Qz1ab2 Qz1a9a Qz1870.


























Import Qz2cff.




Import Qz317 Qz5fa Qz3b3 Qz628.
Import Qz876 Qz877 Qz88f Qz7.
Import Qz8b9 Qz8d0 Qz4a5.
Import Qz453 Qz8d4 Qz6a6 Qz64a Qz874.
Import Qz8ec.
Import Qz8f3 Qz8ea Qz8e6 Qz7c5 Qz8f4 Qz362 Qz883.
Import Qz8f5 Qz8fd Qz8fe Qz8ff Qz908 Qz8f6.
Import Qzb02 Qzb03 Qzb1d Qzb5f Qzb9c Qzb1e Qzb5c Qzb5b Qz82c.
Import Qzc81 Qzc87 Qzc85 Qzc88 Qz624.
Import Qzcab Qzcac Qzc77 Qzc63 Qzc60 Qzfc Qz4fa.
Import Qzcad Qz1c2.
Import Qzc0b.



Import Qzde1 Qzde5.


Import Qze12.




Import Qz11 Qz1d2.

Import Qz13a1 Qz13b0 Qzbfc Qz118e.
Import Qz13ac.
Import Qz16b3 Qz1993 Qz19a0.
Import Qz19a1.
Import Qz19a2.
Import Qz8b0 Qz150f.
Import Qzc0d Qz1218 Qze63.





Import Qzde7 Qzde0 Qzde8.
Import Qzdf8 Qzdfc Qz5ff Qz5c0.

Import Qze44 Qze17.






Import Qz13a9 Qzab6 Qz5bd.
Import Qze0b Qze1e Qz9a6 Qze10.

Import Qzf19 Qzf1a Qzf1c.



Import Qze30.
Import Qze22.
Import Qz1b79 Qz1b78 Qzf01 Qze24.
Import Qz1b7a Qz1b7b Qz1b7c Qz1b7d.
Import Qze52 Qze51.
Import Qze54 Qze56.
Import Qz1985.
Import Qz1196.
Import Qzdf6.


Import Qzdda Qz455 Qz319 Qzcee Qzd14 Qz8e9 Qzd13.

Import Qz5ae Qz50e Qz5b7 Qz640 Qz63e.
Import Qz16b Qz5b6 Qz54b.
Import Qz384 Qz15a.
Import Qz8d6.
Import Qz8d8.
Import Qzaa1.
Import Qzdf0.

Import Qzdf5.
Import Qze19.
Import Qze2c.

Import Qze32 Qze3f.
Import Qze40.

Import Qzdf2 Qz8d5.

Import Qze1b Qzdf7 Qze1c Qzdef.
Import Qze23 Qze25 Qze27 Qze29 Qze09.
Import Qz316 Qz6ce Qz62d Qz2e0 Qz6f8 Qz6f9 Qz631 Qz629 Qz6fd.
Import Qz6fe Qz648 Qz875.
Import Qz895 Qz898 Qz381 Qz3b1 Qz64e.
Import Qzd74 Qz8b2.
Import Qzcf0.
Import Qzdc1 Qzdc2 Qz8b4 Qz1b3.
Import Qz8e5.
Import Qzace Qz8c9.
Import Qzdc4.
Import Qzdc5 Qzc0 Qzc3.

Import Qz4d.
Import Qz906.
Import Qzb6.
Import Qzfd Qz16a.
Import Qze0a Qz18e.
Import Qz515 Qz5b2 Qz5b0.
Import Qze0c.
Import Qze1f.
Import Qze21.
Import Qzec Qzeb Qz1b0 Qz1a9 Qz1bd Qz2c Qzc.
Import Qz3bd Qz2e2.
Import Qzf2 Qz2c9.
Import Qz1b4 Qz2ed Qz3c1 Qz3c2 Qz2ca.
Import Qz3c4 Qz3c7 Qz3c3.
Import Qz3c8 Qz3c9 Qz3ca.
Import Qz3cd.
Import Qz3d3 Qz3db.
Import Qz3e2.

Import Qz60b Qz60d Qz60a Qz469.
Import Qz49f.
Import Qz611.




Import Qz170.




Import Qzaac.

Import Qzcf8 Qzcf9.






Import Qze26.



Import Qz189.
Import Qz5be Qz7c1 Qzc54 Qz3ab.
Import Qz1857.
Import Qz19aa.
Import Qze18 Qzdfe Qzdc9 Qze06.
Import Qzf18.



Import Qz13bf Qze1a Qze1d Qze2a Qze31 Qz1283 Qze41 Qz1b81 Qze57 Qze58 Qz1986 Qze53 Qze2b Qz13c0 Qz19a7 Qz19ab Qze42 Qz1987 Qz13c1 Qze59.
Import Qz19ac.
Import Qz2d01 Qz2d00.



Import Qz1732 Qz8ad.






















Import Qz19ae Qz19a6.



Import Qz4ff.

Import Qz8cb.



Import Qzcb8.

Import Qzcca.



Import Qzddf Qz8c4 Qz8db Qz8be Qzce6 Qz679.
Import Qza9f Qzcda.
Import Qzddb Qzde6.
Import Qzde9 Qzdeb Qzdec Qzdf1.
Import Qzdfb.
Import Qze16.


Import Qzd61.




Import Qz89a.

Import Qzccc.
Import Qz19b3.

Import Qz8c7.

Import Qzcbf.
Import Qzd5c.





Import Qzce0.


Import Qzd63 Qz10e3.
Import Qz176d Qz19b7.


Import Qz6ad.

Import Qz8eb.
Import Qzcc1 Qzcc3 Qzcc2.
Import Qz8cc.

Import Qz19b6 Qz19b5.


Import Qz31f Qz326.
Import Qz327.
Import Qz329 Qz32a Qze7.
Import Qz3b5 Qze6.
Import Qz3b6.
Import Qz2db Qz2f0.
Import Qz2f1 Qz2f2.
Import Qz19ba Qz19bb Qz2cfd.

Import Qz207f Qz207e.
Import Qzdbc Qz2ea.
Import Qz19b4 Qzd75 Qzdbf.
Import Qz8ae Qz1fe3 Qzd66.
Import Qz1e08 Qz15c2 Qz1397.


Import Qz1fdb.

Import Qz1fde.
Import Qz1fe1 Qz1fe6 Qz2d04 Qz1d54 Qz1ea3 Qz18b0.
Import Qz776 Qz1fe0 Qz1fdd.
Import Qze14.
Import Qzf54 Qz1659 Qz14a.

Import Qz1fe5 Qzf45.
Import Qz2d05.


Import Qz2d07.
Import Qz2d06.
Import Qzaad Qz2ec.
Import Qz1731 Qze7c Qz4b7.
Import Qz18ae Qz18af Qz18b1 Qz18b2 Qz18b3 Qzf1b Qzaae Qzaaa Qze7b.
Import Qz47a Qz614 Qz617 Qz612 Qz50.
Import Qzd3 Qz61c.
Import Qz610 Qz61d.
Import Qz86f.

Import Qzaa6 Qz6ac Qzaa7 Qzaa9 Qz3de Qz625.
Import Qzab3.
Import Qz8b5 Qze07.
Import Qze08 Qzac9.
Import Qzd04 Qzd05 Qzd06 Qzd07 Qzcfa.
Import Qzd08 Qz6b4 Qzd0d.
Import Qz4cb.
Import Qz2bc Qz197.
Import Qze33 Qzdbe.
Import Qz301 Qz897 Qze34 Qzd0f Qze35 Qz2e9.
Import Qzddc Qz771.
Import Qze5b Qz896 Qz328.
Import Qze91 Qzd7b Qz49e Qze43.
Import Qz1597.
Import Qz171a Qz18a3 Qzd0b Qzd0a Qz60f Qz456 Qz45c.
Import Qz18ad Qz18a5 Qz1fc7 Qz1ff6 Qz18a2 Qz18a4 Qz10.

Import Qzef6 Qz1763 Qz1344 Qzf1f Qzf20 Qze93 Qz1d3 Qze6f Qz1733 Qz172d.
Import Qzf21.
Import Qz2c4 Qz2b6.
Import Qz2c5 Qz3da.
Import Qz3dc Qz1af Qz3df Qz3d1.
Import Qz4a9 Qz4ac Qz1d7 Qz2ee.
Import Qz4ab.
Import Qze61 Qzabb Qze60 Qze5f.
Import Qze62 Qzf67 Qzf68 Qz3dd.
Import Qz2cfe Qzf69 Qzf26 Qz133c.
Import Qz17b Qz615.



Import Qz1d2b Qz1e0b Qz618 Qzdc0 Qzaaf Qz61a Qz3e4 Qz17a Qz1dc7 Qz1e0a Qze48 Qz4e8 Qz3d2 Qz450 Qz170f Qze45 Qz15bf Qz15c3 Qz1dc0 Qz1dc2 Qz1d2a Qz1620 Qz8af Qz899 Qze11 Qzddd Qze04 Qze47 Qz36e Qze03 Qzd78 Qz321 Qz36d Qz1da Qz3b4 Qz23 Qz5d5 Qz1dc1.
Import Qz1d31 Qz1e10.
Import Qz1e09.
Import Qz1e0f Qz1e13 Qz1e14 Qz1631 Qz10d5 Qz8d7 Qz1e15 Qz8f2 Qz1d47 Qz1e16 Qze28 Qz1e17 Qz1d34 Qzd0e Qzaa2 Qz870 Qzaa4 Qzaa5.
Import Qz1e18 Qz1e20 Qz1e2b Qz1d48 Qz1e21 Qz1e23 Qz1e1e Qze39 Qzab4 Qz1e1b Qz1e1a Qz1e19 Qz1e1d Qz1e24 Qzaa3 Qz1d32.

Import Qzf31 Qz479 Qz60c.
Import Qz1c6c Qz616 Qz56 Qz150a.


Import Qz102c Qzd5e Qzd5d Qz8c5 Qz6a8 Qz6a5 Qz6aa Qzd70 Qzd64 Qz8c2.
Import Qz1157 Qz114e Qz10e1.

Import Qz143d Qz1440 Qz1435 Qz1441 Qz1039 Qz140e.
Import Qz6a1 Qz1434 Qz6a3.
Import Qz1d18 Qz1456.
Import Qz1d1a Qz48f Qz491 Qze01.
Import Qzab0.
Import Qz1d4c Qz1d19 Qz48e.
Import Qz1d4d.
Import Qz1c7 Qz4f5.
Import Qz1d51.
Import Qz1d52 Qz8b8.
Import Qz1d6e Qz1f54 Qz186f Qz19a5.

Import Qz3b7 Qz3b8.
Import Qz3b9 Qz68 Qz3ba Qz63 Qz9f Qz3bc Qz4a0 Qz2e8.
Import Qz4a1 Qz4a6 Qzdf Qz320.
Import Qzdc3 Qze78 Qzfef.
Import Qz1000 Qze7e Qz2c2.
Import Qz31e Qz8c Qze89 Qz477 Qz890.
Import Qz873 Qz1d2f Qzcde Qzcdf Qz8c3 Qz32b Qz330 Qz6fb Qzdee ProtectedGlobal Qz2b5.
Import Qz44a Qzef Qz382 Qz149 Qz1d30 Qz621 Qzdc8 Qzdc7 Qz8da Qzcc6 Qz61b Qz620 Qz42 Qz4f9 Qz51 Qz60e Qzdc6 Qz8b1.
Import Qz1003 Qz1fe4 Qz2d02 Qz1002 Qzd76 Qzd77 Qz323 Qz4a2 Qzdbd.
Import Qz1e2c.
Import Qzcf7.
Import Qz1e57 Qz1d76 Qz1d77 Qz1be0 Qz1e2d Qz171c.
Import Qz1d6f Qz1d70 Qze50.
Import Qz1715 Qz1010.
Import Qz1e30 Qz2d08 Qz1d6d Qz9d Qz1d4f Qz1d1b Qz8b7.
Import Qz2d09 Qz2d0b Qz1e2e Qz1e2f.
Import Qz1d1d Qzd5b Qz1d1c Qz473 Qze05 Qz8a9.
Import Qz55 Qz16b8 Qz123d Qz1c6 Qzfbb Qz16fc.
Import Qzef0.
Import Qz1d96.
Import Qz166a Qz156b.
Import Qz167d Qz16b6 Qz16b5 Qz1524 Qz1522 Qz1386 Qz1ba Qzd52.
Import Qzd60.
Import Qz11ab Qzf0c Qz6f5 Qzde.
Import Qzc09 Qz2ef Qz1c5 Qza1 Qz1623 Qz1643 Qz1393 Qz150 Qz676 Qz318 Qz19be Qz19c0 Qz19bf Qz19ce Qz19cc Qz44f Qz4a Qzc14 Qzd0 Qz3ac Qz333 Qz3ad Qz31b Qz5f3 Qz41a Qze0 Qz67 Qz14d3 Qzc0c Qz5bf Qz40 Qz601 Qz13a3 Qz1c Qz64 Qz6a4 Qz66f Qzf7 Qz74 Qz600 Qz173 Qz1615 Qz5bc Qz19cf Qz19d1 Qzf5 Qz14fd.
Import Qz19d2 Qz8f Qz675 Qz158 Qz1035 Qz1345.
Import Qz1e31 Qz16b9 Qz1e32 Qz1e33 Qz1321 Qzeed.
Import Qz19a9 Qzeff Qz107e.
Import Qz143e Qz143c Qzf0d Qzd65 Qz1396 Qz1433 Qzd62 Qz143f Qz118b.

Import Qz17c9 Qz16af Qz1788 Qz16ac.
Import Qz116d Qz1573 Qz15bb Qz170b Qz170c Qz1e34 Qz15bc.
Import Qz1e35 Qz1e36 Qz1e37.
Import Qz1436 Qzd5f Qz114b Qz114a Qz114d Qz111f Qz1147 Qz114f Qz1136 Qz1104 Qz1103 Qz1437 Qz17c Qze1 Qz2ac.
Import Qz1438 Qz143b.
Import Qz1439 Qz1101.
Import Qz1571.
Import Qzc08 Qze97 Qze98 Qzc06 Qz10ed Qzc07 Qz10e4 Qze99 Qz663 Qz670 Qz159 Qz81 Qzd4 Qz4f Qz184 Qze3 Qz54 Qz18 Qz1e Qz5 Qz3 Qz1 Qz378.
Import Qz1378 Qzed5 Qzefe Qz11a9 Qz1570 Qz671 Qz672 Qz5ad Qze96 Qzf79.
Import Qz1830.
Import Qz1831.

Import Qz1458 Qz145d Qz662 Qz673.
Import Qz1787 Qz1395.
Import Qz1e38 Qz1832 Qzebc Qz66e Qzeb3.
Import Qz1e39 Qz1e3a.
Import Qz1785 Qz1783 Qz118c.
Import Qz1e3b Qz1e3c Qz19a8 Qzed2.
Import Qz170e Qz1e46.
Import pan_commonProps.
Import Qz8f2 Qz1393 Qzd57 Qzd41.
Import Qzd64 Qz8b7 Qz114e Qz1157 Qz1390 Qz10e3 Qzd5a Qzd5e Qz10e0 Qz10e1 Qzcb7.
Import Qz1394.
Import Qze9a Qze9b Qze9f Qz10c2.
Import Qz114b Qzd52 Qzdcd Qz118d.
Import Qz118c.
Import Qz1396 Qz15bb.
Import Qze98.




Import Qz1395.
Import Qz17d5 Qz17d4 Qz11de Qz17b5 Qz153 Qz17a3.
Import Qz17d6 Qz16ac Qz118b Qz114d Qz116d Qzd5d Qz171c.
Import Qz6a6.


Import Qz1d77 Qz1d75 Qz1e2e Qz1d1b Qz1d76 Qz1d74 Qz1d6e Qz8d6 Qz5b2 Qz5b0 Qz16 Qz1840 Qz649 Qzcd5.
Import Qz17e4.
Import Qzed2 Qz17e2.


Import Qze96 Qzd66.
Import Qz1e31 Qz1783.

Import Qz1e3b Qz1e4c Qz1ed9 Qze11.
Import Qzef6.
Import Qz1e47.
Import Qz1ee0.
Import Qz1ee1 Qz1edf Qz1f54 Qz19a5.
Import Qz2d0a Qz2d0d Qz1ee6 Qz18b6 Qz1d8f Qz2d0b.

Import Qz2d10 Qz2d0f Qz2d0e.


Import Qzf0c Qz6f5.
Import Qz1d2b Qz1c6c Qz170e Qz16af Qz1d2a Qz140e Qz621 Qz870 Qz620 Qz1d2c Qz150a Qz123e Qz16f7 Qz107e Qz36e Qzaa4 Qzaa5.
Import Qzaa3 Qz1d2d.
Import Qz1d2e Qz1d31 Qz1d33.
Import Qz1659 Qzd62.
Import Qzdf.
Import Qze0 Qz1bdf.
Import Qz383 ProtectedGlobal Qz382 Qzfc Qz6e3 Qzd7f.
Import Qz2b5 Qz1016.
Import Qz1d34.
Import Qz710 Qz95a Qz9d Qzfd Qz40.
Import Qz103f Qz1c6.
Import Qz1040.
Import Qz1041 Qz378 Qz1044.
Import Qz1045 Qzfe9.
Import Qz10f4 Qz105e Qz62d.
Import Qz10f5 Qz50 Qz8c.
Import Qzfe7 Qz679.
Import Qz631 Qz156.
Import Qz10f7 Qz5fa.
Import Qz10f8 Qz10fc.

Import Qz10fd Qz682.
Import Qz10fe.
Import Qz1102 Qz10fb Qz10f6.
Import Qz1103 Qz1100.
Import Qz691 Qz1090 Qz1089.
Import Qz1104.
Import Qz1106 Qz111e.

Import Qz1120 Qz10cb.
Import Qz1121 Qz1110 Qz1122.
Import Qz1123 Qz1125 Qz1124 Qz112c.
Import Qz1131 Qz1134 Qz1138 Qz113f Qz1101 Qz1051.
Import Qz1140 Qz1115 Qz111a Qz10ff Qz1119.
Import Qz1144 Qz1132.
Import Qz1145 Qz1146 Qz16a.
Import Qz1149 Qz111f Qz1136 Qz1105.
Import Qz171d Qz1785 Qz170b Qz1780.
Import Qz114a Qz1e2d Qz10e4.
Import Qz1edb Qz1e48 Qz1180.
Import Qzd65 Qz6aa Qz6a8 Qzc0c Qze97 Qzd60 Qz8c5.
Import Qz1321 Qze99 Qzf0d.
Import Qz1e32 Qz15c5 Qz165b Qz1345 Qz1eda.
Import Qz8de Qz8d5 Qz66f Qz66e.
Import Qz8f3.
Import Qzbfe Qzbff Qzbfd Qz662 Qz663.
Import Qzc00.
Import Qzc02 Qzc04.
Import Qzc05 Qz693.
Import Qz16b Qz158 Qz672 Qz189 Qz184.

Import Qzc07.
Import Qzc01 Qz6a5 Qz676.

Import Qz1ede Qz1edd Qz1e2f.
Import Qz1d4b Qz1d1a Qz1d4c Qz1d4d Qz1d19 Qzab0 Qz6a4 Qz1d4e Qz1d4f Qz1d1c Qz4f5 Qz1270 Qz19cc Qz450.
Import Qz1d50 Qz1d53 Qz1d1d Qz1d52.
Import Qz1d54 Qz1d69 Qz19d2 Qzc09 Qzc08 Qz670 Qz675 Qzc06.
Import Qz1d6b Qz1d6c Qz1d6d Qz1d6f Qz1d70 Qz56 Qz616 Qz54 Qze50.
Import Qz1d71 Qzaaf Qzaa2 Qzcf7 Qz17c Qz3e4 Qz5ad Qz2c8 Qz86f.
Import Qz1d72 Qz19a9 Qzebc Qz16b8 Qzd5b.
Import Qz1d73 Qz1d90 Qz1d91 Qz1d92 Qz1d98.
Import Qz1db7 Qz1db0 Qz1db1 Qz1db3 Qz5be.
Import Qz1db5.
Import Qz8f Qz197 Qz389 Qz2ef Qz7 Qz4f9 Qz15d0.
Import Qz13ae Qz3b8 Qz1259.
Import Qz15d6 Qz15cd Qz124f Qz32b Qz31f Qz32a Qzc8d Qze6.
Import Qz125b Qz15d7 Qz124e.
Import Qz15da Qz124c.
Import Qz15dc Qz15dd Qz1017.
Import Qz15de Qz15df.
Import Qz15d8 Qz15d9.
Import Qz1db8 Qz1db9 Qz15e0 Qz125e Qz1257 Qz15db Qz624 Qz625 Qz629 Qz124d Qz419 Qze7f Qz123d Qz165e Qz491 Qz48f.
Import Qz12a6 Qz5 Qz3 Qz81 Qze1 Qz31e Qze3 Qz4f Qz17a Qz2ac Qz126e Qz1bd1 Qz622 Qz1010 Qz11f7 Qz173 Qz1bda Qz1bd7 Qz1bdb Qz159 Qz4a Qz1218 Qz1 Qzd4.
Import Qz1bcd Qz1bcc Qzfbb Qz1011 Qz393 Qz1230 Qz18 Qz11fd Qzde Qz126b Qz1203 Qz1bde Qz1bc7 Qz42 Qz51 Qz2db Qz1212 Qz101e Qz67.
Import Qz600 Qzc14 Qz333 Qz5bf Qz3ad Qz3ac Qz3ab Qz14b1 Qz318 Qz44a Qz1be0.
Import Qz44d Qz608 Qz1e Qz453 Qz44f Qz23 Qz44e Qz41a Qz3ae Qz7c1.
Import Qz60c Qz1483 Qz1715 Qz55 Qz473 Qz477 Qz1dac Qz1dad Qz1d99 Qz1d9a Qze74 Qz17b.
Import Qz1dbb Qz1dba Qz1dae Qz1daf.

Import Qz1da4 Qze7f Qz1da8 Qz1dab Qz1da7 Qz38d Qz1da0 Qz1da2 Qz1bdc Qz1bc4 Qz1bc3 Qz1bd9.
Import Qz16b8 Qzfbb Qzebc Qz8a9.
Import Qzefe Qz64c Qz16fc Qze98 Qze96.
Import Qz17cc Qzd60 Qz184 Qz1542 Qze05.
Import Qz44a Qz1483.

Import Qz1c3 Qz6ad Qz6ac Qz600.
Import Qz1db5 Qz1d4b Qz1d4c Qz1e2f Qz1e4c Qz1e4b Qz1d1d Qz1d91 Qzab0 Qz1e51 Qzdef Qzd52 Qzd54 Qz450 Qz8f2 Qzcca Qz3ad Qzdf7 Qz8b7.
Import Qz1e52.
Import Qzc84 Qz625 Qz8ec Qz8e6 Qz32b.
Import Qz1a9.
Import Qz1019 Qz14b1 Qzc14 Qz1011 Qz1010 Qz101e.
Import Qz1d6e Qz144e Qz1d8d Qz1715.
Import Qz1d8e Qz40 Qz493 Qz2d2 Qz1262.
Import Qz330 Qz1d52 Qz1d94 Qz31f Qz32a Qz18b6 Qz1d93.
Import Qz123d.
Import Qz1ee0 Qz1d95 Qz19a9 Qz17e4 Qz17e2.
Import Qze97 Qzd65 Qz8c5 Qz6a5 Qzd5e Qzd5d Qzd62.
Import Qz1ee3 Qzc85 Qz8f3 Qz8eb Qz624 Qz876 Qz1d56.
Import Qz1ee5 Qz1ee2 Qz1dac Qz1d73 Qz1956 Qz1218 Qz1eda Qzf0c Qz6f5 Qz1783.
Import Qz1d1c Qz6a4 Qzc08 Qzd5b Qzc06 Qz5ad.
Import Qzd5f.
Import Qz1ede Qze99.
Import Qzaa3 Qz19d2 Qz107e Qz19cc Qz16a Qze0.
Import Qz6e3 Qz5f3 Qz365 Qz73.
Import Qzdf.
Import Qz42 Qz1258 Qzd7f.
Import Qz1c6 Qz2ef Qzf5 Qz662.
Import Qz25b7 Qz1bdf Qz1be0.
Import Qz1e47 Qz1e3a.
Import Qz1ee1 Qz2d11.
Import Qz2d12 Qz1d74 Qz15c5.
Import Qzcfa Qz874 Qz8d6 Qzcfd Qzf7 Qz1c7 Qzbcf Qzcfc Qzd01 Qzd0e Qzcf5.
Import Qzced Qze3b Qze3a Qze39 Qze3c.
Import Qz175 Qzab5 Qz679 Qz906.
Import Qz1d34 Qz63 Qz2bc Qz4cb Qzd06 Qz491 Qz48f Qz48e Qz67 Qz18 Qz60c Qzf0d Qz1d2a Qz140e Qz670 Qz170e Qz16af Qz170b Qzc09 Qzc0c Qz4a Qz17a Qz2ac Qz23 Qzab4.
Import Qzaa2 Qz1d35 Qz4f5 Qz54 Qz1c6c Qze50 Qz1d45 Qz709 Qz16f7 Qz173.
Import Qz8d7 Qz477 Qz873 Qz1d2f.
Import Qz1d46.
Import Qz60e Qz3e2 Qz60b Qz60d Qz479 Qz473 Qz81 Qze1 Qz31e Qz17c Qz3e4 Qz378 Qz3dc Qze89.
Import Qz5 Qz1 Qz4e.
Import Qz55 Qz56 Qz3.
Import ProtectedGlobal.
Import Qz1c Qzf2 Qzde Qz4d Qz51 Qzd4.
Import Qz2d13 Qz1d47 Qz1ee4 Qz123e Qz2b5.
Import Qz319 Qz1646 Qz2db Qz3ae Qz7c1 Qz5be Qz3ac Qz3ab Qz333.
Import Qz31b Qz1e Qz609 Qz332 Qz454 Qz197 Qz2f2 Qz318 Qz150a Qz8b8 Qze3 Qz4f Qz159.
Import Qz1ee6 Qz1d8f.
Import HostMemory.
Import Qz1ae4 Qz1ae3 Qz1ae1 Qz1b4 Qz2e5 Qzf47 Qzfcc Qze89 Qz100d.
Import Qz1ae5 Qz477 Qze6f Qz1443.
Import Qz380.
Import Qz2e Qz1c Qz42 Qz50 Qz9e Qz73 Qz40 Qz64 Qz4d Qza1 Qzf0 Qz1c6.
Import Qz412 Qz2f Qz365 Qz6.
Import Qz413 Qzfd Qz170 Qz1c5.
Import Qz1bf Qz1c1 Qz1c0 Qz2b5 Qz9c Qz8c Qz51.

Import Qz417.
Import Qz418 Qz419 Qz38f Qz38c Qz38d Qz9f Qz16a.


Import Qz1ae6 Qz4bb Qz389 Qz197 Qz2ef Qz4f6 Qzfbc Qz122a Qz1011 Qz1adf.


Import Qzfbb.

Import Qz76 Qz3e9 Qz4c4.
Import Qze6b Qz12c1 Qz1b1d Qz1af7 Qz1ac0 Qz1b25 Qz189e Qz188a Qzf98 Qz127b Qz1abc Qze6a Qz1b1e Qz4b5 Qz1b16 Qz49.
Import Qzf19 Qz1288.
Import Qz127e.
Import Qz490.
Import Qz121e.

Import Qz177f Qz15bc.
Import Qz1e3c.
Import Qz1edf Qz1785.

Import Qz17ca Qz1e0d Qz1d2a Qz140e Qz170b.
Import Qz2d15 Qz2d14 Qz1e0e Qzefe Qz1e4c Qz1395 Qz1787 Qz10e1 Qz1783 Qz17e2.
Import Qz1d1d Qz1e2f Qz19d2.
Import Qzf0d.
Import Qz582 Qze96 Qze94.
Import Qzd92 Qzd8d Qzead Qze97 Qzeb3 Qzebc Qzeb2 Qze98 Qzd9b Qz866.
Import Qzeec Qze9b Qze9a Qze99.
Import Qz2d16 Qzeed Qzf0c Qz6f5 Qz1345 Qz1b0b Qz1659 Qzde.

Import Qz15c7 Qz1182 Qz117f Qz111f Qz118b Qz114e Qzde2 Qzc09 Qzc0c Qzd60 Qz6a8 Qzd5d Qz6a5 Qzd5e Qzd5b Qzc08 Qz670 Qz8f2 Qz8b7 Qzd64 Qz184 Qz54.
Import Qz114b Qz114a Qz1156 Qz1136 Qz107e Qz1157 Qz1194.
Import Qz1621 Qz1620 Qz1390 Qzc06.
Import Qz15c8 Qz1148 Qz11e5 Qz115c Qz13bb Qzcde Qzaa1 Qza9f Qz13a0.
Import Qz8d5 Qz662.
Import Qz1ddf Qz1de1 Qz1de0 Qz158.
Import Qz1dee Qz1ded Qz1dec Qzd5f Qzf79 Qz10e4 Qz6a6 Qz8c5.
Import Qz675 Qz8bf Qz690.
Import Qz66e Qz671.
Import Qz8c0.

Import Qz693 Qz515 Qz676.


Import Qz8c2 Qz679.
Import Qz1e48 Qz1eda Qz1180 Qz1edc Qzed2.
Import Qz1edd Qz1edb.
Import Qz1ee5.
Import Qz1ede.
Import Qz1cfa.
Import Qz127c Qz1289.
Import Qzc01.
Import Qz1e32 Qz2d17 Qz1d04 Qz127d Qzdef.
Import Qz2d18 Qz2d19 Qz8c3.
Import Qz128a.
Import Qz624 Qz1d73 Qz1d90 Qz1d91 Qz1d92 Qz1d98.
Import Qz1e49 Qz1d45 Qz709 Qz165e Qze7f Qz319.
Import Qz1e4a.
Import Qz45a Qz9d.
Import Qzfde Qz1069 Qzfe5 ProtectedGlobal Qz5c0.
Import Qz1db6 Qz1db5 Qze05 Qz8a9 Qz8f Qz64e.
Import Qz1d9a Qz1dbb Qz1d4d Qz1d4c Qz1be0 Qz1010 Qzab0 Qz1d52.


Import Qzcf0 Qzfdc Qz41a Qz62d.
Import Qzfdd Qz1062 Qzfe6 Qz44e Qz3b3.
Import Qzc5b Qz104d Qz106c Qz106a Qz18e0.


Import Qz1ee4 Qz1d34.
Import Qzcc7 Qzcc6 Qz8be Qz8bc Qz5bd Qz8b9 Qzc74.
Import Qz8e8.
Import Qzd13 Qz1ee6 Qzcc9.
Import Qz1ee7.
Import Qz609 Qz623.
Import Qz608.
Import Qz698 Qz697 Qz414 Qz416 Qz7 Qz48e Qz48f.


Import Qzd0e Qz4a2 Qzd0f Qz621 Qz4a.
Import Qzaa9 Qz321 Qzaa2 Qzd06 Qz491.

Import Qz32b Qz32a Qz31f Qz382 Qz5f9 Qz67 Qz1 Qz876 Qz5ff.
Import Qz1d1e Qz1064 Qzd03 Qzcf1 Qz3de Qz64f Qz1060 Qz1061 Qzf7 Qzfe2.
Import Qzbce Qzfdb Qz2e9.


Import Qz1dbc.
Import Qz458 Qzd0a Qz60f Qz2df Qz36d Qz332 Qz459 Qz45c.
Import Qzd0b Qz6b4 Qzd08 Qz8af.
Import Qz1d48 Qz1d47.
Import Qz1d49 Qzab2.
Import Qzcef Qz3b1 Qz3ac Qz333.

Import Qz600 Qz5bf Qz5f7.
Import Qz616 Qz56 Qz4f5 Qz17a Qz60c Qz479 Qz55 Qz17b Qz61c.
Import Qz625 Qz626 Qz456 Qz6aa Qz329 Qzef.
Import Qz6ab.
Import Qzaab Qz870.
Import Qzd4 Qz3ad Qz6ac Qz1da Qzced Qzac9 Qz8e6 Qz6ad Qzab6 Qzaac Qzaa6 Qzaa7 Qz3b7.
Import Qz8dd Qz8d8.
Import Qze2e Qz11ce Qz11c8 Qzc0d Qz889 Qzc54 Qz31b Qz3ab Qz8ea Qz3 Qz44a Qz2ac Qz44f Qz927 Qzc3e Qze30.
Import Qzab3.
Import Qz330 Qzae5 Qze0 Qzd10 Qz318.
Import Qz17e9.
Import Qzbcc Qz8d7 Qz17c Qzbcf Qzab1 Qz450 Qz23 Qz378 Qz18 Qzab4 Qz8e9 Qz5d5 Qz1879 Qze1 Qz630 Qz31e Qz81 Qze3 Qz5 Qz159 Qz473 Qz1e Qz173 Qzcee Qzd12 Qz187a Qz4f Qzd14.
Import Qz1dbd Qz187b Qzcf5 Qzd01 Qzcfc Qz63.
Import Qz1dbe.

Import Qzde.
Import Qz2d1a Qzcfc.
Import Qz1dbf Qz1ee8.
Import Qz1e61 Qz17ca Qz178c Qz1787 Qz673 Qzd65 Qzd62 Qz8b7 Qzcf0 Qzc0c Qz6a5 Qz6aa Qz8c5 Qz4a Qz670 Qz184.
Import Qz1d32 Qz1d2f Qz649 Qz31f Qzaa7.
Import Qz1af Qz3dc Qz86d Qz16d.

Import Qz2d18 Qz1e62 Qz874 Qz873.
Import Qz1e14 Qz8d7 Qz60c Qz479 Qz4f5 Qz56 Qz54 Qz477 Qz473 Qz616 Qz18 Qz1e Qze1 Qz2ac Qzddd Qz159 Qz15bf Qzf0d Qz107e Qz1 Qz5 Qz3 Qz67 Qz1d47 Qz1d45 Qz709 Qz1d34 Qz123e Qz2b5 ProtectedGlobal Qz48f Qz150a.
Import Qz2d1c Qz2d1b.
Import Qz2d1d Qz1d35.
Import Qz1c6c.
Import Qz1e53.
Import Qze81 Qz4f Qz304 Qz8c Qz44a Qz4c Qz4d Qz2b8 Qz318 Qzbcd Qze74.
Import Qz81 Qze3 Qz31e Qze78 Qz17c Qzd4 Qz42 Qz17b Qz173 Qz2ef Qz17a.
Import Qz2d1e Qz2d1f Qz1d8f Qz1b26 Qzfbb.
Import Qz55 Qz40 Qz1c Qz2d2 Qz19d2 Qz8b8 Qz123d.
Import Classical_Prop FunctionalExtensionality PropExtensionality.

Import Qz2d20 Qz2d23 Qz48f Qz1edf Qz1d1f Qz2d1e Qz173 Qz123d.


Import Qz874 Qz873 Qz5b6 Qz5ae Qz5ad Qz54b Qz5b0 Qz189 Qz5b2 Qz5a4 Qz318 Qz8a9 Qz61c Qz1af Qz55 Qz17a Qz473.
Import Qz2d24 Qz2d18 Qzf79 Qz8d6 Qz1345 Qz2d16.
Import Qzab0 Qz14f9 Qz165e Qze0d.
Import Qz1010.
Import Qz170e Qz16af Qz170b.
Import Qz2d0b Qz1ede Qz15c5.
Import Qz1d6f Qz1d8f.
Import Qz2d0a Qz1d8e.
Import Qz32b.
Import Qz2d25 Qz1d70 Qz1d6d Qz1c6c Qz8b8.

Import Qz25b7.
Import Qz1e83 Qz499 Qz467 Qz1884 Qze50 Qz1c7.
Import Qz2c8 Qz496 Qz17b ProtectedGlobal Qz2b5 Qz8c.
Import Qz1e84 Qz679 Qzef6 Qz1285 Qzfd Qz9d Qzf4e Qz184 Qz51.
Import Qz7 Qz416 Qz414 Qz698 Qz41a Qz697 Qz418 Qz378 Qz16e6 Qzc08 Qzc06 Qze99 Qzebc Qzeed Qz6f5.
Import Qz89.
Import Qz107e.
Import Qz25b8 Qz1e8d Qz19d2.
Import Qz1e Qz3 Qz5 Qz81 Qze1 Qze3 Qz18 Qzde Qzf51 Qz1e82 Qz1e85 Qzc14 Qz64 Qz8f Qz6e3 Qz64f.
Import Qz1e86.
Import Qz1e87 Qz1e89 Qz1e8a Qzddd Qz54 Qzd4 Qz2dd Qz1 Qz2ac Qz4f Qz159 Qz4a Qz1e88.
Import Parameters.

Import Qzddb Qzddc.
Import Qz2d26 Qz1e8b.
Import Qz630.
Import Qz2d1d Qz2d1c.
Import Qz15bc Qz1c2f Qz15bf Qz1e5c.
Import Qz1e60 Qz1e5e Qz17c9 Qz1e64 Qz17ca Qz15c3 Qz1e65 Qz1e66 Qz1e67 Qz1e5d Qz673.
Import Qz1e68 Qz64f Qz1e69 Qzd6a Qzddd.
Import Qz1e74.
Import Qz1831 Qz1844.
Import Qz1845 Qz2d14.
Import Qz10e9 Qz10e4 Qz107e Qz10e1.
Import Qz1157 Qz1181.
Import Qz177f Qz16af Qzf0d Qzd65 Qze97 Qz8b7 Qzd62 Qz1182 Qz117f Qz16ac.
Import Qze99 Qzd60 Qz1155 Qz1052 Qz15b8 Qz2ac.
Import Qz1321 Qz1395 Qz170b Qz15c5.
Import Qz170d Qz170c Qze98.
Import Qz1780 Qz1e0c Qz1787 Qzefe.
Import Qz2d16 Qz2d27 Qz1e0d Qzf79.
Import Qz2d18.
Import Qz2d17.
Import Qzd72.
Import Qz2d28 Qz2d24.
Import Qz18 Qz184 Qz158 Qz680 Qze1 Qz82 Qz3 Qz5 Qz67e Qz150 Qz1 Qzd4.
Import Qz81 Qz1e Qze3 Qz69f Qz5f3 Qz479 Qz54 Qz42 Qz8f.
Import Qzd73 Qz679 Qzf0 Qzdc9 Qze0 Qz3b8.
Import Qz677 Qzd52 Qz4a Qz51.
Import Qz49 Qzdca.
Import Qzdcb Qz40.
Import Qzbfc Qz156 Qzfd Qzdd0 Qz159 Qz86 Qz16a Qzdcc.

Import Qzdcd Qzdd1 Qzef.
Import Qzdd2 Qz890.
Import Qz1e6f Qz1659.
Import Qz1843 Qzeed Qzebc Qz11a9.
Import Qzdd3 Qz1e73.
Import Qz2d29 Qz1e6b.
Import SiteEm Qzfd4 Qzfd1 Qz459 Qz458 Qz45c Qze82 Qz318 Qze78 Qzfd6 PlacedSites Qze8f Qze79 HandlerFam3 Qze8e Qzfd7 Qz17c Qzfc8 CoreSites2 Qzfa3 Qzfc3 Qze7a Qze7e Qze7d Qz1a8 Qzfc9 Qzfca Qze89 Qz473 Qz4f Qz63 Qz67 Qz2ef Qzc14 Qz4f9 Qz1010 Qzfb5 Qzfb4 Qzea Qzfab Qz8c Qz18e Qz190 Qz120 Qz4f5 Qzfbd Qzfbe Qzfbb Qzfbc Qz173 Qz55 Qzf9f Qzdd Qzdb Qzf9e Qzfa9 Qz149 Qz3d2 Qze77 Qz68 Qz1011 Qz1018 Qz1019 Qz101a Qz101c Qz418 Qz416 Qz414 Qz7 Qz378 Qz101d Qzfbf Qz1017 Qz17d Qz9d Qz100e Qz100f Qzfd5 Qzfcf CoreSites3 Qz4d Qz1c6 Qz100d Qz17b.
Import Qz1e62.
Import Qz60c.
Import Qz616.
Import Qz2d1b Qz1d35 Qz1c6c Qz8b8.
Import list rich_list.
Import Qz1211 Qz1024 Qzef Qzbcd Qz623 Qz4f2.
Import Qz2d1c Qz2d1d Qz2d1b.
Import Qz2d1f.

Import Qz123d.
Import Qz1e49 Qz1d1e Qz1d45 Qz709 Qze05 Qz491 Qz165e Qz473 Qze7f Qz319 Qz3ab.
Import Qz1bd4 Qz1e5a Qz1e70 Qz61c Qz8a9.
Import Qz1e8c Qz1e85 Qz1e8d.
Import Qz31e.
Import Qz86f.
Import Qzab0 Qzaad Qzaac Qz3eb.
Import Qz1bc7 Qz122a.
Import Qz318 Qz44f Qz1e.
Import Qz44a Qz44e Qz41a Qz450 Qz0 Qz608 Qz44d.
Import Qz459 Qz5f7 Qz5d5 Qz63 Qz330 Qz3ad Qz454.
Import Qz1e8f Qz1bd2 Qz1e8e.
Import Qz1c6 Qz3 Qz1 Qz4a Qze0 Qzc20 Qz18 Qz67 Qz2ac Qz5c Qz54 Qze1 Qz81 Qz679 Qze3 Qz159 Qz173 Qz8f Qz17a Qz4f.
Import Qz5.
Import Qz12a8.
Import Qz2b5 Qz2ef Qz42.
Import Qz2501 Qzddd.
Import Qz1e71 Qz2d2b.

Import Qz2d2c Qz2d2d Qz2d2a Qz1d6f Qz2d25 Qz101e.
Import Qz2d0a Qz1d8e Qz1218.
Import Qz2d2e Qz2d2f Qz2d21 Qz2d22 Qz2d23.
Import FunctionalExtensionality PropExtensionality.
Import Qz2d21.

Import Qz1fdf Qz8aa Qz36d Qz19ae Qz1d2a.
Import Qz3de Qz2ea Qz771 Qz89b Qz8ae Qz2e0 Qz897 Qz899 Qz3b4 Qz3da Qz49e Qz2c2 Qz3b5 Qz896 Qz1da Qz3b6 Qz3dc.
Import Qzde Qz2c4.
Import Qzfe0 Qzce7.
Import Qze2e Qz927.
Import Qz1fe0 Qz8af Qzd13.
Import Qzcc4 Qzcc1 Qzcaf.
Import Qzcc2.
Import Qzc05 Qzccc.

Import Qzd56.
Import Qz8c.
Import Qz9d Qz38e Qz392 Qz959 Qz389 Qz388 Qz2b6.
Import Qz95a Qz95b Qz95e Qz40 Qz1c.
Import Qzd47 Qzaf0 Qzce2 Qzc02 Qzcd7.
Import Qzd48 Qzd4b Qzd19 Qzd1e Qz8bd Qzcea Qzcd1 Qzd4e.
Import Qz3b7 Qzbfd Qzcbc.
Import Qzaa1 Qz8dd Qzccb.
Import Qz8cc Qz895.
Import Qzccf Qzc01.
Import Qzd4f Qzcd0.
Import Qz2d30 Qz1e2f.

Import Qz1e50 Qz1d56 Qz8e6 Qz8eb Qz3ac Qz333 Qz1aaa Qz1aab.

Import Qz88f Qz3ab Qz330 Qzd53 Qzd51 Qz6ac Qz600 Qz890 Qz8f.
Import Qz1e53 Qz1e6f Qz15bf Qz1e8c Qz1e70 Qzd62 Qz1e68 Qz1783 Qz1785 Qz15bc Qz1843 Qz673 Qze97.
Import Qz1e51 Qz10d5 Qz1ee6.

Import Qz1fe5.
Import Qz2d06.

Import Qz2d09.
Import Qzd6a Qz158 Qz6a6 Qzddd.
Import Qz2d0e Qz1003 Qzdbc Qz2d02.
Import Qz2d10 Qz2d0f.
Import Qz2d31.

Import Qz2d36 Qz2d76 Qz2d3f Qz2d34 Qz2d35.
Import Qz2d77 Qz2d79 Qz2d78.

Import Qz15c7 Qz13a0 Qz1182 Qz117f Qz1180 Qz111f Qz114e Qzde2 Qzd14 Qzcee Qz8e9 Qzc09 Qzc0c Qzd60 Qz10e4 Qz6a8 Qzd5d Qz8c5 Qz6a5 Qzd5e Qz6aa Qzd5b Qzc08 Qz670 Qz8f2 Qz184 Qz8d7 Qz378.
Import Qz15c8 Qz15e2 Qz15e3 Qz1014 Qz15cd Qz102f Qz624 Qz15e5 Qze50 Qz662.

Import Qz15e7 Qzbb3 Qz161c Qz15e9 Qz38a Qz1194 ProtectedGlobal Qz2b5 Qz161e Qz4ff.
Import Qz1622 Qzbb5 Qz15ed Qz1252 Qzbb4 Qz105a Qz69 Qz50 Qzc5b Qz161b Qz1623 Qz327.
Import Qz1624 Qz1625 Qz1655 Qzd1f.
Import Qz1de2 Qz1de3 Qz1ddc Qz1dde Qz16e.
Import Qz1de5 Qz1c4a Qzbfc Qz1ddd Qz1c50 Qz2ef.
Import Qz1dea Qz1df4 Qz1ddf Qz4f5 Qzc7c Qz1454 Qz1010 Qz121e Qz64f Qz64e Qz105f Qzef.
Import Qz1df5.
Import Qz1df6 Qz1099.
Import Qz1df9 Qz1197 Qz1652.
Import Qz2d7a Qz2d8e Qz2d90 Qz1de1 Qzd54 Qz6ad Qz161d Qz1de4.
Import Qz2d92.
Import Qz2d93 Qz164a Qz1750 Qz1638 Qzd59 Qzcb8 Qz1656.
Import Qz1dd6 Qz1dd7 Qz1744.
Import Qz1dfa Qz15e6 Qz2d94.

Import Qz1621 Qzd52.
Import Qz2d95 Qz1767 Qz2d96.
Import Qz2d97.
Import Qz2d99 Qzf0d.

Import Qz2d86 Qz2316 Qz1631 Qzd2a Qz11e5 Qzcca Qz2325.
Import Qzb04.
Import Qz450 Qz44a Qzc14 Qzcc3 Qzd1d Qzd1b Qz1611 Qz1613 Qzd50 Qz8f5.
Import Qz54 Qz1392 Qz1614 Qz109c.
Import Qzd68 Qzd7f Qz679 Qz67 Qz174 Qze7 Qz5ff.
Import Qz13a2 Qz64 Qz1c6.

Import Qz2d91.

Import Qz1de9 Qz2da1 Qz2da2 Qz1dec.
Import Qz2dac Qz1def Qz2d83.
Import Qz2d9b Qz2d9a.
Import Qz1e07 Qz15e4 Qz118e Qzddb Qzd64 Qz8b7 Qz118b Qz44f Qz159 Qz5fa Qz382 Qz107e Qz1 Qz23 Qze1.
Import Qz1051 Qz1e08.
Import Qz784 Qz19d2 Qz1e06 Qz4f.
Import Qz1e5d Qz1620 Qzd66 Qzd65.
Import Qzdbd Qzd4.
Import Qz1fe2.
Import Qz1fe3 Qz19d1.
Import Qz2dad Qz2dae Qz2daf.
Import Qz2db0 Qz1345.
Import Qz1615 Qz1393 Qzd57.
Import Qz3 Qz5 Qz81 Qzc70 Qz1c2 Qz10 Qzc Qz55 Qzfda Qz318 Qz2ac Qz18 Qz63 Qz5f7 Qz5d5 Qz3ad Qz1c3 Qz4a Qz876 Qze3 Qz1e.
Import Qz1770 Qzc5c Qzc56 Qz8b8 Qz71f Qzf Qz31b Qz17c.
Import Qzc57 Qzc59 Qz3b8 Qz32b Qz383.
Import Qzfc Qz32a Qz281c Qz15eb Qz15ea Qz2e9 Qz175 Qz31e.
Import Qz1626 Qz13a3 Qz8c7 Qzf7 Qze0 Qz4a6 Qz173.

Import Qz8c Qz38a Qz4d Qz63 Qz385 Qzbb5 Qz69.
Import Qz4f9.
Import Qzc56 Qzc59 Qz1392 Qzf Qz32b.
Import Qz1766 Qz164a Qz1615 Qz1614.
Import Qz2db1 Qz2db2.
Import Qz1df9 Qz2325.
Import Qz2d8a Qz2db3 Qz2d83.
Import Qz2dd1 Qz318 Qz1197.
Import Qz2dd3 Qz2dd4.
Import Qz2dbf.
Import Qz2de2 Qz2de3 Qz2dd6 Qze7d Qze79 Qz19d2.
Import Qz1de3 Qz1621.
Import Qz2dce Qz2dcd.
Import Qz2d90 Qz1de1 Qzd54 Qzce0 Qz2dbd.

Import Qz2dcf.
Import Qz8f Qz890.
Import Qz2d9b Qz2d9a.


Import Qz1e06.
Import Qz2dcc Qzc57 Qz383 Qz231e Qz2dd2.
Import Qz2de7 Qz2de9 Qz2de8.




Import Qz2d97.
Import Qz2df8 Qz2de6 Qz2de5.
Import Qz2dfa Qz2dfb.
Import Qz1402 Qzd41 Qz13a9 Qz8bc Qz8be Qzce6 Qz6ad.
Import Qz140a Qze2f.
Import Qzfc.

Import Qz4ff Qz2326 Qz1940 Qz4fa Qz17c Qz55.
Import Qz1941 Qz56.
Import Qz1c6 Qzc75 Qzc72.
Import Qzcaf Qzcb8 Qz8f5.
Import Qz2df9 Qz3b8 Qz1050.
Import Qzc5c Qz176b.
Import Qz2dfc Qz2dfd Qz281d.
Import Qz2dfe Qz2dff Qz176e.

Import Qz1400 Qz140b Qz1627 Qz1638 Qz4a Qz1631.
Import Qz161f Qz1640 Qz161b Qz104d Qzc5b Qzd59.
Import Qz1642 Qz1651 Qz1650 Qz1044 Qzd46.
Import Qz1654 Qz15ec.
Import Qz1656 Qzc0c Qz6a5 Qzc09 Qz6a6 Qz6aa.
Import Qzcc1 Qzcc2 Qz54.
Import Qzcc3 Qzcd1 Qzce2 Qzce3 Qz8b8.
Import Qzd1b Qz1616 Qzd68 Qzd50 Qzd55 Qzd22 Qzd1f Qzccc.
Import Qz1393 Qzd57 Qzd4.
Import Qz1652.
Import Qzddd Qz1fe2 Qz2e01.
Import Qz2e02.
Import Qzd62 Qz1e5d.
Import Qz1e6f Qz1e60 Qz2e03 Qz2e3e Qzd65.
Import Qzfe6 Qz2e47 Qz2e3f Qz106c Qz378.
Import Qz1e0a Qz1e0b Qz1e17.
Import Qz2e4a Qz2e4d Qz2e53 Qz2e00 Qz1617 Qz2e54.
Import Qz1777 Qz1d2a Qz1e6e Qz3de Qz628 Qz1d27.
Import Qz2dea Qz2e59 Qz2e5a Qz5ff Qz2e5b.
Import Qz1fda Qz1e2c Qzd0e.
Import Qz2df0 Qz1d30.
Import Qz142c Qz2de1.
Import Qz3b3 Qz2e5c Qz1fe3 Qz2df7 Qz176a Qzc0b.
Import Qz1768 Qz2df3 Qz2df5 Qz2df6 Qz2de4 Qz1776 Qz232b Qz176f Qz1655 Qzf7 Qz2324 Qz15e6 Qz2dd0 Qz2dc0 Qz2dd5 Qz1dde Qz1769 Qz8c7 Qz2d7a Qz81 Qze1 Qz1e Qz1 Qz5 Qz3 Qz1dc1 Qz18 Qz2ac Qze3 Qz23 Qz450 Qz784 Qz161d Qze0 Qz1623 Qzfda Qz8f2 Qzdef Qz670 Qz11e5 Qz783 Qzfdf Qz2327 Qz31e Qz4f Qz159 Qz13a3 Qz173 Qz5d5 Qz44f Qz8b1 Qz1c2 Qz2323 Qz2df2 Qzcca Qzd52 Qzd64.
Import Qz31b Qz174a Qz232a Qz327 Qz876 Qz1c3 Qz32a Qz1de5.
Import Qz2d96 Qz1620 Qzc08 Qz15c7 Qz10e4 Qz1767.
Import List.
Import Qz1768 Qz383 Qz1766 Qz1393 Qzc57 Qz1614 Qz1615.
Import Qz176a Qzcc1 Qzd59 Qzcb8 Qzc0b Qz1620 Qz1402.
Import Qz176b Qz176c Qzd68 Qzce0 Qz8c7 Qz1613 Qzd1b Qz1617 Qz1400 Qz890 Qz164a Qzfc Qz8f Qz679 Qz8f5.
Import Qz139f Qz118b Qz8b7 Qz118e Qzd65 Qzd66 Qz8c3 Qz8d5 Qz54 Qz184.
Import Qz13b7 Qz8d7 Qzcdb Qz6a8 Qz8c2 Qz6a6 Qzd70 Qz10e4 Qzd5f Qzd6f Qzd71 Qz378 Qz13a0 Qz118f Qzc09.
Import Qzd5e Qzd60 Qz8c5 Qz6aa Qze96 Qzc06 Qzd5b Qz873 Qzd4f Qzd57 Qzefe Qz6a5 Qz8c.
Import Qzd5d Qzc0c Qzc08 Qz8f2 Qz672 Qzc07 Qz670 Qz662.
Import Qz15c7 Qz1d81 Qz874 Qze97 Qzd64.
Import Qz2dd0 Qz176f Qz2df4 Qz1769 Qz1656 Qz1767.
Import Qz2df5 Qz2d9b Qz2d9a.
Import Qz2df7 Qz2e5d.
Import Qz13a3 Qz1 Qz1014 Qzb04 Qz161d Qz1623 Qze0 Qz3b8 Qz4fa Qz1253 Qzbb4 Qz2316 Qzd2a Qz63 Qzc6a Qz231e Qz41 Qz5 Qz3 Qzd4 Qz37e Qz4a Qzbb5 Qzbb3.
Import Qz2dd2 Qz37c Qz375 Qz36f.
Import Qz2dd3 Qz2324 Qz2dcb Qz231c Qz231d Qz778 Qz783 Qz784 Qz2318 Qz2323 Qz785 Qz77f Qz231a Qz2322 Qz2dd4 Qz5f7 Qz318 Qzf7 Qz174a Qz2dc9 Qze7.
Import Qz459 Qz454 Qz150 Qze1 Qz4f.
Import Qz2de3 Qz2de1 Qz2dd6 Qz1e07 Qz19d2 Qz142c Qze79 Qz17b.
Import Qz2de6 Qz2de4 Qz2de5.

Import Qz2e5f Qzcca.
Import Qz1c6 Qz232b Qz2329 Qzfda Qz17c Qz4ff Qz450 Qz232d Qz1776 Qz230e Qz44f Qz23 Qz31b Qz6ad Qzd52 Qz2328 Qz18 Qz2ac Qz5d5 Qz81 Qz1050 Qze3 Qz1e Qz6ac Qz159 Qz173.
Import Qzc5c Qz176e.
Import Qz2df3 Qz1c2.
Import Qz2e5e Qz2e60.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Opaque guestAst guest_table.

(* The beneficiary allocation and Warm with kloop_word in place of the global system environment word. *)
Theorem guarded_beneficiary_allocation_reach_k input ctxt s0 k first en m e u lower bs pl rows n bo arr ws array:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
returning_environment_word start (lower+1) ->kloop_word start (lower+1) ->
(forall init,reached Qz1e.entry_call start (Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall x z r,reached Qz1e.entry_call start tx_body x ->evaluate(tx_body,x)=(Some(panSem.Return r),z) ->
lower+1<=clock z ->guard x ->guard z) ->
(forall iter,lower<=clock iter ->reached Qz1e.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
reached Qz1e.entry_call start tx_body en ->
evaluate(Qz8c7.fresh_tx_call,en)=(None,m) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)m ->
caller_path array_mark address_array_allocation u environment_allocation e ->lower<=clock u ->heap_ptr_at u array ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->w2n sponge_frontier<=w2n bs ->
88<=w2n bs ->w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+52<=w2n bo ->w2n bo<=w2n arr ->
block_environment_rows en bs bo ->reservation_beneficiary u array.
Proof.
intros D start guard U P Ret KW Init Prior Input At Fresh Path Au Time Hp Mf Seed Low Sponge BaseBs KeyLo KeyHi Arr Rows.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(ToM:reached tx_body en(transaction_after_fresh false)m)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]).
pose proof(reached_trans _ _ _ _ _ _ ToM(cut_path_reaches _ _ _ _ _ Path))as ToE.
pose proof(reached_trans _ _ _ _ _ _ ToE(cut_path_reaches _ _ _ _ _ Au))as ToU.
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Au))as Tu.
destruct(guarded_beneficiary_environment_reach input ctxt s0 k first en m e lower bs pl rows n bo arr ws
D U P Init Prior Input At Fresh Path ltac:(lia) Mf Seed Low Sponge BaseBs KeyLo KeyHi Arr Rows)
as(_ & _ & be & he & Ke & _ & Before & He & HeCap & Loc).
destruct(raised_transaction_cut _ _ _ U P)as(Up & Spair).
destruct(entry_beneficiary_word_k input ctxt s0 k (lower+1) en D Up Spair Ret KW At
ltac:(pose proof(fresh_call_strict_clock _ _ Fresh);pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path));lia))
as(env & output0 & ben & Word0 & BenLo & BenHi & _ & Names).
destruct(Names _ _ ToU)as(En & Out & _);destruct(Loc _ _ ToU)as(En0 & Out0 & _).
rewrite En0 in En;injection En as <-;rewrite Out0 in Out;injection Out as <-.
set(a:=(be+n2w 32)%w)in *.
pose proof(environment_to_array_cell start e u a he M (reached_trans _ _ _ _ _ _ At ToE) Au He Before HeCap)as Ku.
destruct(block_record_above_sponge _ _ start u lower address_allocation_after_record M (declaration_base _ _ _ D) U P (reached_trans _ _ _ _ _ _ At ToU) Time)
as(output & top & BoU & Htop & _ & Limit).
destruct(Loc _ _ ToU)as(BeU & Output & _);rewrite Output in BoU;injection BoU as <-.
unfold heap_ptr_at in Hp;rewrite Hp in Htop;injection Htop as <-.
exists be,ben;split;[exact BeU|split;[change(memory u a=Word ben);rewrite Ku,Ke;exact Word0|split;[exact BenLo|lia]]].
Qed.

Theorem guarded_warm_k input ctxt s0 k(first:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let guard:=guarded_transaction_state first bo arr pl rows n bs ws in
let inv:=transaction_request_invariant bo arr pl rows n bs(fun c=>c=ws)(F:=HostMemory.HostMemory) in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
returning_environment_word start(lower+1) ->kloop_word start(lower+1) ->
(forall init,reached Qz1e.entry_call start(Seq tx_loop tx_loop_tail)init ->guard init) ->
(forall u v r,reached Qz1e.entry_call start tx_body u ->evaluate(tx_body,u)=(Some(panSem.Return r),v) ->lower+1<=clock v ->guard u ->guard v) ->
(forall iter,lower<=clock iter ->reached Qz1e.entry_call start tx_iteration iter ->iteration_input_bounded iter) ->
mapped first ->encoded_descriptor_seed start first bo arr ->w2n ws+8<=w2n bs ->w2n sponge_frontier<=w2n bs ->88<=w2n bs ->
w2n bs+80<=w2n(block_key_address bs) ->w2n(block_key_address bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo<=w2n arr ->
w2n(block_key_address bs)+64<=w2n arr+128 ->
(forall pre,reached Qz1e.entry_call start tx_body pre ->lower+1<=clock pre ->inv pre ->block_environment_rows pre bs bo) ->
forall pre mid e a mv,reached Qz1e.entry_call start tx_body pre ->inv pre ->evaluate(Qz8c7.fresh_tx_call,pre)=(None,mid) ->
caller_path environment_mark environment_allocation e(transaction_after_fresh false)mid ->lower<=clock e ->
caller_path mark_msg msg_node a environment_allocation e ->caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->
lower<=clock a ->heap_ptr_at a mv ->w2n mv<=w2n heap_limit ->warming_anchor_inputs a /\environment_recipient_seed e.
Proof.
intros D start guard inv U P RetAt KW Init Body Input Mf Seed Low Sponge Bs88 BeforeKey KeyBound BsBo BoArr Code EnvRows
pre mid e a mv At Ipre Fresh Path TimeE Msg MsgMid TimeA Ha Limit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Path))as Tm.
pose proof(evaluate_clock _ _ _ _ Fresh)as Tf.
destruct(guarded_environment_layout_reach input ctxt s0 k first pre mid e lower bs pl rows n bo arr ws
D U P Init Body Input At Fresh Path TimeE Mf Seed Low Sponge BsBo BoArr Code)
as(Gap & RowsE & Kept & RecipientSeed & tx & ts & Name & Ne & H & Ts & Keep & Keys & Band).
split;[|exact RecipientSeed].
assert(Mid:reached Qz1e.entry_call start(transaction_after_fresh false)mid)
by(eapply reached_child;[exact At|apply seq_right_run;exact Fresh]).
pose proof(EnvRows pre At ltac:(pose proof(fresh_call_strict_clock _ _ Fresh);lia) Ipre)as GapPre.
refine(initialized_warming_anchor input ctxt s0 k pre e a lower tx ts mv D U P Input At ltac:(lia) Name H
(reached_trans _ _ _ _ _ _ Mid(cut_path_reaches _ _ _ _ _ Path))Ne Keys Band Keep Msg TimeA Ha Limit _).
intros u array Ou Hp.
destruct(split_caller_path _ _ _ _ _ _ _ Msg(proj1 lr_checks))as(other & Early & Tail).
pose proof(caller_path_deterministic _ _ other u _ _ Early Ou)as ->.
exact(guarded_beneficiary_allocation_reach_k input ctxt s0 k first pre mid e u lower bs pl rows n bo arr ws array
D U P RetAt KW Init Body Input At Fresh Path Ou
ltac:(pose proof(path_clock_bound _ _ _ _ (cut_path_reaches _ _ _ _ _ Tail));lia)
Hp Mf Seed Low Sponge Bs88 BeforeKey KeyBound BoArr GapPre).
Qed.
End Qz2e61.

Module Qz2e62.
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
Import Qz5 Qz3 Qz81 Qz18 Qz1e Qz2ac Qzf7 Qze3 Qz4a6 Qzc5c Qz1050 Qz1c7 Qz1c2 Qz3b8 Qze0 Qz55 Qz4fa Qz56.
Import alignment.
Import SourceSemantics.
Import Qz176b Qz1400 Qzcc1 Qzcb8 Qz176c Qz1768 Qz1656 Qz1767 Qz1615 Qzd50 Qzd1b Qz1617 Qzd68 Qzce0 Qz8c7 Qz1613 Qz1393 Qz1616 Qz2326 Qz31b Qz5d5 Qzfc Qz54 Qze3 Qze1 Qz159 Qz1c6 Qz679 Qz8f Qz890.
Import SourceSemantics Parameters.
Import Qz1768 Qz383 Qz1769 Qz1767 Qz1766 Qz1393 Qz13a3 Qz670 Qzc08 Qzd4 Qz159 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz5d5 Qz173 Qzc57 Qz1c2 Qz4f Qz1614 Qz1615.
Import Qz176a Qzcc1 Qzd59 Qzcb8 Qz1656 Qz8f2 Qzc0b Qz1620 Qzf7 Qz1402 Qz5 Qz3.
Import Qz176b Qz1050 Qz176c Qzd68 Qzce0 Qz8c7 Qz1613 Qzd1b Qz1617 Qz4fa Qz3b8 Qz1400 Qz890 Qz164a Qz1e Qz31b Qz8f Qz679 Qz8f5.
Import Qz176e Qz8b8 Qze50 Qz450 Qz23.
Import Qz54.
Import Qzfc.
Import Qze0.
Import Parameters SourceSemantics.
Import Qz4ff Qz176b Qz2326 Qz1940 Qz4fa Qzc5c Qz1050 Qz1c2 Qz3b8 Qz31b Qzfda.
Import Qz40 Qz67 Qz56 Qz2ef Qz50 Qz154 Qz384 Qz629 Qz74 Qz150 Qz51.
Import Qz1c7 Qz62f Qz5ff.
Import Qz628 Qz317.
Import Qzd4 Qz6f9 Qz6f8 Qzfe3 Qz42 Qz316 Qz323 Qz2e0.
Import Qzae5 Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz477 Qz17b Qz17a.
Import Qzfe7 Qz5be Qz3ae Qz3ab Qz631.
Import Qz327.
Import Qzfea Qz1d0.
Import Qz1057 Qzef.
Import Qzfec Qz1058 Qz1059 Qzfed Qz1c5 Qz8c Qzfeb.
Import Qz105a Qz105c.
Import Qz1068 Qz105d Qz473.
Import Qz15f3 Qz15f2 Qz105f Qz15f4 Qz15f5 Qz6ac.
Import Qz1609.
Import Qz3 Qz5 Qz81 Qze1 Qz31e Qz329 Qz6ad Qz45a Qz318 Qz31f Qzaac Qzcf0 Qzab6 Qz8e9 Qz159 Qz1e Qz4a Qze3 Qz18 Qz3b3 Qz1 Qz9d Qz378 Qz62d.
Import Qzcf1 Qz3de Qzd03 Qzbcc Qz5d5 Qz330 Qzbce Qz630 Qzab1.
Import Qzfdb Qz1061 Qzf7 Qz63 Qzfe4 Qze0 Qzfc Qz5f7 Qz2ac Qz5bf Qzfe8 Qz600.
Import Qzbcf Qz1064 Qz106c Qz106a Qz1060 Qz15f6 Qz1062 Qzfe2 Qz64f Qz4f Qzcfc Qz2e9 Qz32b Qz5fb.
Import Qzfde Qz1069 Qzfe5 Qz382 Qzfe6 Qz8e8 Qz17c ProtectedGlobal Qz3ac Qz3ad Qz333 Qz5c0 Qz173.
Import words alignment.
Import Qz3 Qz5 Qz81 Qz318 Qz31f Qzab2 Qzcf0 Qz4f Qzab1 Qzfdc Qzcef Qz7 Qz697 Qz414 Qz416 Qz41a Qz44f Qz159 Qz1e Qz4a Qz329 Qze3 Qz18 Qz1 Qz378 Qz62d Qz32b.
Import Qzfdd Qz1062 Qz44e Qz333 Qz3ac Qz3ad.
Import Qzfe5 Qzf7 Qzae5 Qze0 Qz2e9 Qzfc Qz4f5 Qz55 Qz479 Qz615 Qz60c Qz31e Qz477 Qz17b Qz17a.
Import Qzfe6 Qz382 Qz173 Qz5c0 Qz895.
Import Qzfe8 Qz5fb Qz5fa Qz3b3 Qz2ac.
Import Qzfed Qz105e.
Import Qzfda Qz876 Qz6ad Qz8e6 Qz32a Qz6ac Qz17c Qz16a Qz9d Qze1.
Import alist.
Import option.

Import Qz1c6 Qz3 Qzdd1 Qz10a4 Qz378 Qz18 Qz2ac Qz81 Qz54 Qzbfc Qz5 Qz159 Qz173 Qz4f.
Import Qz106a Qz106c Qz1064 Qz15f5 Qz15f2.
Import Qz160b Qz160c Qzfe0 Qzab6 Qz6ad Qzfda Qz5fa Qzfed Qze3 Qz17c.
Import Qzd54 Qz160d.
Import Qz385 Qz376 Qz679 Qz5f7 Qz63 Qz3ad Qz1c3 Qz4a.
Import Qzce3 Qz160e Qz1255 Qzd1b.
Import Qz1940 Qz2326.
Import Qz176f Qz2328.
Import Qzcc1 Qzcc3 Qzcc2 Qz1941 Qze1 Qz56.
Import Qz2dfd.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Local Lemma open_declaration {F} mark target (u s:state 64 F)k sh e q:
mark(Dec k sh e q)=false ->caller_path mark target u (Dec k sh e q)s ->
exists v,eval s e=Some v /\sh=shape_of v /\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.

(* history_tail_effects with a state_frame-invariant predicate (as loop_prefix_frames). *)
Lemma history_tail_effects_sf {F} root(start fin:state 64 F) target p s (P:state 64 F->Prop):
(forall a b,state_frame b=state_frame a ->P a ->P b) ->
(forall a u v,history_tail_effect a=true ->reached root start a u ->evaluate(a,u)=(None,v) ->clock fin<=clock v ->P u ->P v) ->
caller_path block_tx_spine target fin p s ->history_tail_check p=true ->code s=guest_table ->
reached root start p s ->clock fin<=clock s /\(P s ->P fin).
Proof.
intros Same Effect Way;induction Way;intros Check Code Root.
- split;auto using N.le_refl.
- cbn [history_tail_check]in Check;rewrite H in Check.
destruct(IHWay Check Code (reached_child _ _ _ _ _ _ Root (dec_run _ _ _ _ _ _ H0 H1)))as(Time & Keep).
split;[exact Time|intro Init;apply Keep;exact(Same s (set_var k v s) eq_refl Init)].
- cbn [history_tail_check]in Check;rewrite H in Check;apply andb_true_iff in Check as(Left & Tail).
destruct(IHWay Tail (eq_trans(evaluate_code_invariant _ _ _ _ H0)Code) (reached_child _ _ _ _ _ _ Root (seq_right_run _ _ _ _ H0)))as(Time & Keep).
split;[eapply N.le_trans;[exact Time|exact(evaluate_clock _ _ _ _ H0)]|intro Init;apply Keep].
apply orb_true_iff in Left as[Read|Allowed].
+ eapply Same;[exact(read_only_observation (fun x:state 64 F=>x) no_reads ltac:(intros f Bad;discriminate Bad) _ Read _ _ _ Code H0)|exact Init].
+ eapply Effect;[exact Allowed|eapply reached_child;[exact Root|apply seq_left_run]|exact H0|exact Time|exact Init].
- cbn [history_tail_check]in Check;rewrite H in Check;discriminate Check.
Qed.

(* The joint invariant across the actual system prefix: only the completed beacon and history calls need premises. *)
Theorem joint_prefix_actual input ctxt s0 k b(first initial:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs ws(x:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let J:=fun s=>guarded_transaction_state first bo arr pl rows n bs ws s /\block_environment_rows s bs bo /\memory s x=memory first x in
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1e.entry_call start lower ->
saved_pair_words Qz1e.entry_call start lower ->88<=w2n bo ->w2n bs<=w2n bo ->w2n x+8<=w2n bo ->w2n bs+72<=w2n x ->
reached Qz1e.entry_call start beacon_call_site b ->state_frame first=state_frame b ->J first ->
(forall bret,evaluate(beacon_call,b)=(None,bret) ->lower<=clock bret ->J b ->J bret) ->
(forall h hret,reached first_system_site b history_call_site h ->evaluate(history_call,h)=(None,hret) ->lower<=clock hret ->J h ->J hret) ->
reached Qz1e.entry_call start(Seq tx_loop tx_loop_tail)initial ->lower<=clock initial ->J initial.
Proof.
intros D start J M B U P Low Before XBo XBs R Fm Initial BeaconJ HistJ Site Time.
assert(Same:forall u v,state_frame v=state_frame u ->J u ->J v).
{ intros u v E(G & Gap & W);split;[exact(guarded_transaction_frame first bo arr pl rows n bs ws u v E G)|split].
- change(block_environment_rows(state_frame v)bs bo);rewrite E;exact Gap.
- change(memory(state_frame v)x=memory first x);rewrite E;exact W. }
destruct(systems_before_loop start initial M Site)as(b0 & At & Path).
assert(E0:b0=b)by(exact(unique_beacon_call_state start b0 b(proj1 M)At R));subst b0.
pose proof(proj1(path_mapped _ _ _ _ M At))as CodeD.
pose proof(lexical_prefix _ _ _ _ _ b initial systems_loop_route(proj1 system_effects_checked)CodeD Path)as Way.
change(caller_path block_tx_spine(Seq tx_loop tx_loop_tail)initial(Seq beacon_call after_beacon)b)in Way.
destruct(after_seq_path block_tx_spine _ initial b beacon_call after_beacon eq_refl Way)as(bret & Beacon & NextB).
pose proof(proj1 history_prefix_shape)as Shape;rewrite Shape in NextB.
destruct(open_declaration block_tx_spine _ initial bret(strlit "lasth")One history_hash_init(Seq choose_history_hash history_call_site)eq_refl NextB)as(val & Arg & Valid & More).
destruct(after_seq_path block_tx_spine _ initial _ choose_history_hash history_call_site eq_refl More)as(h & Hash & History).
change(caller_path block_tx_spine(Seq tx_loop tx_loop_tail)initial(Seq history_call after_history)h)in History.
destruct(after_seq_path block_tx_spine _ initial h history_call after_history eq_refl History)as(hret & Run & Tail).
assert(Rb:reached first_system_site b after_beacon bret)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Beacon)]).
assert(Rh:reached first_system_site b history_call_site h).
{ rewrite Shape in Rb;eapply reached_child;[eapply reached_child;[exact Rb|apply dec_run;eassumption]|apply seq_right_run;exact Hash]. }
assert(Rt:reached first_system_site b after_history hret)by(eapply reached_child;[exact Rh|apply seq_right_run;exact Run]).
pose proof(path_clock_bound _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Ti.
pose proof(evaluate_clock _ _ _ _ Run)as Th.
pose proof(evaluate_clock _ _ _ _ Hash)as Thash.
assert(Cset:clock(set_var(strlit "lasth")val bret)=clock bret)by reflexivity.
assert(SF:state_frame h=state_frame(set_var(strlit "lasth")val bret)).
{ exact(read_only_observation(fun x0:state 64 HostMemory.HostMemory=>x0)no_reads ltac:(intros f Bad;discriminate Bad)_(proj2(proj2 history_prefix_shape))
(set_var(strlit "lasth")val bret)h None(eq_trans(evaluate_code_invariant _ _ _ _ Beacon)CodeD)Hash). }
pose proof(Same first b(eq_sym Fm)Initial)as Jb.
pose proof(BeaconJ bret Beacon ltac:(lia) Jb)as Jbret.
pose proof(Same _ h SF(Same bret(set_var(strlit "lasth")val bret)eq_refl Jbret))as Jh.
pose proof(HistJ h hret Rh Run ltac:(lia) Jh)as Jhret.
refine(proj2(history_tail_effects_sf _ b initial _ _ _ J Same _ Tail history_tail_checked(path_code _ _ CodeD _ _ Rt)Rt)Jhret).
intros p u v Mark Reach Run0 Time0 Old.
apply andb_true_iff in Mark as[Class No];apply negb_true_iff in No.
pose proof(reached_trans _ _ _ _ _ _ At Reach)as Visit;pose proof(evaluate_clock _ _ _ _ Run0)as Step.
rename Run0 into Run1.
destruct(classify_loop_effect p Class)as[->|[->|Bad]];[| |congruence].
- destruct Old as((Mu & [Out Cat] & Word & Rows) & Gap & W).
destruct(fresh_call_block_frame start u v lower M B Visit U P ltac:(lia) Run1)as(hf & H & _ & _ & Dom & Byte & Older).
destruct(older_receipt_rows u v bs pl rows n bo arr ws hf(Cat ws eq_refl)H Dom Byte Older Rows)as(Eq & Next).
assert(BoU:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo)).
{ destruct Out as(h0 & key & owner & tab & _ & _ & _ & _ & (N & _) & _);exact N. }
split;[split;[exact(mapped_preserved _ _ _ _ Run1 Mu)|split;[split|exact(conj(eq_trans Eq Word)Next)]]|split].
+ exact(fresh_transaction_request_output start u v lower bo arr(n2w 0)M B Visit U P ltac:(lia)Run1 Low Out).
+ intros c C;exact(fresh_call_prior_withdrawal_catalog start u v lower bo arr pl rows n bs c M B U P ltac:(lia)Visit Run1(Cat c C)).
+ exact(proj2(older_block_rows u v bs pl rows n bo arr ws hf _(Cat ws eq_refl)H Dom Byte Older Gap)).
+ rewrite(block_fresh_preserves_older start u v lower bo x M B U P Visit ltac:(lia)BoU XBo Run1);exact W.
- destruct Old as((Mu & [Out Cat] & Word & Rows) & Gap & W).
pose proof(Cat ws eq_refl)as C;pose proof(proj1(proj1 C))as Bs.
assert(Bo:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo)).
{ destruct Out as(h0 & key & owner & tab & _ & _ & _ & _ & (N & _) & _);exact N. }
split;[split;[exact(mapped_preserved _ _ _ _ Run1 Mu)|split;[split|split]]|split].
+ apply(history_ancestor_output u v bo arr(n2w 0));[|exact Mu|exact Run1|exact Out].
intros q Bq;rewrite Bs in Bq;injection Bq as <-;exact Before.
+ intros c Wc;exact(history_ancestor_preserves_catalog u v bo arr pl rows n bs c Mu Run1(Cat c Wc)).
+ exact(eq_trans(history_ancestor_preserves_block input ctxt s0 k u v lower bo 24 D M B U P Visit ltac:(lia)Bo ltac:(lia)Run1)Word).
+ exact(ancestor_receipt_rows u v bo arr pl rows n bs ws Mu Run1 C Rows).
+ exact(ancestor_block_rows u v bo arr pl rows n bs ws _ Mu Run1 C Gap).
+ rewrite(history_ancestor_preserves_older input ctxt s0 k u v lower x D M B U P Visit ltac:(lia)
ltac:(intros bs' Hb;rewrite Bs in Hb;injection Hb as <-;exact XBs)Run1);exact W.
Qed.
End Qz2e62.

Module Qz2e63.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz81 Qze1 Qze0 Qz5bf Qz17c Qz3ad Qz5c0 Qz317 Qz600 Qz5fa Qz5ff Qz382 Qz3b3 Qz1 Qz3ab Qz333 Qz3ac ProtectedGlobal Qz6ac Qz628 Qz318.
Import Parameters.
Import Qz6ad Qz876 Qz877 Qz32b Qz330 Qz88f Qz8f Qz173 Qz7 Qz55 Qz8c Qz18.
Import Qze3 Qz4ff Qz32a Qz890 Qz8b9 Qz8d0 Qz4a6 Qz4a5 Qz4f9 Qz3b8 Qz1e Qzf7 Qz159 Qz4f Qz31e Qz2db.
Import SourceSemantics.
Import Qz2ac Qz23 Qz453 Qz8d4 Qz6aa Qz6a4 Qz6a6 Qz6a5 Qz184 Qz64a Qz4a Qz44a Qz1e Qz874.
Import Qz8cb Qz8dd Qz676.
Import Qz8de.
Import lemmas.
Import Qz450 Qzd4 Qz1 Qz67 Qz8c Qz4a Qz8ec Qz44f Qz8eb.
Import Qz8f3 Qz8ea Qz32a Qz876 Qz8e6 Qz32b Qz7c5 Qz8f4 Qz362 Qz883 Qz44a Qz2ac Qz173 Qze6 Qz55.
Import Qz1c6 Qzc75 Qz3b8 Qzc72.
Import Qzcaf Qzcb8 Qz8f5.
Import Qzcc2 Qz54.
Import Qzcc1 Qzcc3.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Example history_call_is_system:exists args,history_call=panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args.
Proof. eexists;reflexivity. Qed.

(* A completed call of the system body: its entry state, body run and caller-side result. *)
End Qz2e63.

Module Qz2e64.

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

Import Qz1e Qz5d5 Qz17c Qz81 Qze1 Qz3 Qz5 Qz23 Qz450 Qz18 Qze3 Qz54.

Import Qz60b.

Import Qz173 Qz18 Qz2ac.

Import Qz8f.

Import Qz31b.

Import Qz1.

Import Qz18 Qz1e Qze1 Qz81 Qz54 Qz5 Qz3 Qze3.

Import Qz17c.

Import Qz5d5 Qz1ecd Qz173 Qz54.



Import Qz3 Qz5d5 Qz1ecd Qze1 Qz81 Qz54 Qz5 Qz1e.

Import Qz60b Qz18b3 Qz18 Qz23 Qz2ac.


Import Base.
Import SourceSemantics.

Import Qz3 Qz1 Qz44f Qz23 Qz18 Qz2ac Qz5d5 Qze1 Qz81 Qze3 Qz5 Qz1e Qz8f2 Qz173.

Import Parameters.
Import extra.

Import Qz54.

Import Qz1ecd Qz60b Qz18b3.

Import Qze3 Qz17c Qz450.



Import Qz1fe6.

Import Qz17c Qz81 Qze1 Qze3 Qz1e Qz54 Qz5 Qz3 Qz5d5 Qz60b.

Import Qz54.


Import Qz1e Qze1 Qz81 Qze3 Qz5 Qz3 Qz18.


Import Qz1e Qz81 Qze1 Qz5 Qz3 Qze3 Qz17c.



Import list.

Import Qz17c Qz1e Qz81 Qze1 Qz5 Qz3 Qze3.



Import Qz1f3e.


Import Qz18b3.


Import Qz1e Qz3 Qz5 Qz18 Qz81 Qze1 Qze3 Qz54 Qz1c6 Qz8f Qz173 Qz1.


Import Qz2ac.







Import Qz5d5.

Import Qz18b3 Qz1959 Qz60b Qz23 Qz450 Qz31b.


Import Qz1959 Qz18b3 Qz1e Qz5d5 Qz23 Qz450 Qz18 Qz3 Qz5.

Import Qz3 Qz5 Qz1 Qz81 Qz54.

Import Qz18 Qz17c Qze3.



Import Qz173 Qz2ac Qze1.










Import Qz5d5 Qz1e Qze1 Qz450 Qz23.


Import Qz60b Qz1959 Qz8ad.





Import Qz31b.




Import Qz1ff3 Qz1f3e Qz1ff4.

Import Qz18b3 Qz5d5.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
Import Ast GasLimit.
Import Submission.

Import Qz1fc3 Qz1fbc Qz1ecd Qz60b Qz1fcd Qz1959 Qz1f7 Qz1f0 Qz1f1 Qz1e Qz208 Qz19fb Qz1454 Qzcb8 Qz8ad Qz450 Qz23 Qz18 Qz3 Qz5 Qz81.


Import Qz1fe6 Qze3.


Import Qz18b3 Qz1e Qz18 Qz3 Qz5 Qz81 Qz450 Qz23 Qz1 Qze3 Qz54 Qz5d5 Qze1 Qz17c.


Import Qz1f3e.

Import Relations.

Import Qz5d5 Qz31b Qz1 Qze3 Qz2ac.
Import Qz1ff3.

Import Qz60b.
Import panSem.

Import Qz54.

Import lemmas.

Import Qz3 Qz5 Qz1 Qz18.
Import asm.









Import alignment.




Import Qz81 Qz8f.

Import Qz54.


Import Qze3 Qze1 Qz2ac.


Import Qz17c.

Import Qz2ac.

Import Qz17c.






Import Qz5d5.

Import Qz3 Qz5.

Import Qz1 Qz18.


Import Qz8f Qz81.

Import Qz173.


Import Qze1 Qz2ac Qze3 Qz23 Qz1e Qz81.



Import Qz17c.





Import Qz54.










Import Qz1959.



Import Qz1959.
Import finite_map alist.
Import Qz5 Qz3 Qz81 Qze1 Qz1.






Import Qz1e.




Import Qz173.


Import Qz18.





Import Qze3.

Import Qz2ac.
Import Challenge SourceSemantics NatE SubmissionModel Observations.

Import Qz208 Qz1e Qz3 Qz18 Qz81.

Import Qz1c2 Qz5.





Import Qz173.


Import Qz81.






Import Qz60b.



Import Qz5 Qz3 Qz81 Qze1 Qz1 Qz8f.

Import Qze3 Qz31b.

Import Qz5 Qz1.

Import Qz18.
Import Qz3.


Import Qz81.

Import Qz8f.

Import alist.
Import panProps.
















Import Qz44f Qz1e Qz23 Qz450.


Import Qz31b.

Import Qze3 Qz17c.

Import Qz31b.

Import Qze1.

Import Qz5d5.


Import Qz3 Qz5 Qz1 Qz8f.







Import Qz18.


Import Qz5 Qz3 Qz81 Qze1.



Import Qz1e Qzcc1 Qzcb8.




Import Qz3 Qz1 Qz8f Qz5 Qz18.





Import Qz54.



Import Qz81 Qze3.


Import Qz5d5.



Import Qz1959.






























Import Qz81 Qze1 Qz5 Qz3 Qz18 Qz17c Qz1454 Qze3.


Import Qz2ac Qz5 Qz3 Qz54 Qze3 Qz1e Qz18 Qz81.

Import Qz2ac Qze3 Qze1.

Import Qz1 Qz5 Qz3 Qz81 Qze1 Qz2ac Qz18 Qz17c Qz54.


Import Qz17c Qz81.

Import Qze3.

Import Qz3 Qz5 Qz1 Qz81 Qz54.


Import Qz17c Qz173 Qz1c6.

Import Qze3.

Import Qz17c.



Import Qz2ac.







Import Qz18 Qz5 Qz3 Qz81 Qz1.
Import Qz2ac Qze3.

Import Qz18 Qz5 Qz3 Qz81 Qz1 Qz2ac Qze3 Qz54 Qz17c Qz8f.




Import Qz3 Qz5 Qz1.

Import Qz81 Qz54.

Import Qz18 Qz17c Qze3.


Import Qz173 Qz2ac Qze1.








Import Qz1c6.

Import Qz1e.



Import Qz44f.

Import Qz23 Qz31b Qz6ad.


Import Qz5d5.


Import Qz8f.





Import Qz450.


Import Qz8f2.

Import Qzcca.




Import Qz890.






Import Qz1c2 Qzcb8.

Import Qzcc1 Qzcc3 Qzcc2.




Import words alignment.




















Import Parameters SourceSemantics.
Import option.




Import Qz6ad.












Import ZArith.











Import Classical.


Import Qz5 Qz18 Qz81 Qz1.


Import Qz44f.

Import Qz8f.


Import Qz5.

Import Qz8f Qz54.


Import Qz2ac.

Import Qz54.




Import Qz17c.

Import Qz6ad Qz17c Qz18 Qz1c6.
























Import Qz18.



Import Qze1.



Import Qz17c.


Import Qz3 Qz5 Qz1 Qz8f Qz173 Qz18 Qz17c.







Import Qz173 Qz1c6 Qz17c.



Import Qz1 Qz81 Qz18 Qz3 Qz5 Qze3 Qz2ac Qz17c.













Import Qz17c.


Import Qz8ad Qz23 Qz450 Qz5d5.








Import Qz1e Qz81 Qze1 Qz2ac Qz18 Qz5 Qz3 Qz1 Qz54 Qz23 Qz17c Qze3.

Import Qz5d5.



Import Qz8f Qz54 Qz81 Qz5 Qz1e Qz3 Qze1.



Import Qz3 Qz5 Qze3 Qz81.



Import Qze1.

Import Qz18.




Import Qz31b Qz5d5.

Import Qz44f Qz81.

Import Qz17c Qz54 Qz81 Qze1 Qz1e Qz18 Qz5 Qz3 Qze3 Qz173 Qz1 Qz2ac.











Import Qz18 Qz5 Qz3 Qz81 Qz1 Qz2ac Qze3.

Import Qz8f.

Import Qz54.

Import Qz23 Qz8ad Qz1959 Qz1e.

Import Qz450.


Import Qz8ad.

Import Qz1e Qz5d5 Qz81 Qze1 Qze3 Qz23 Qz450 Qz54 Qz18 Qz2ac Qz5 Qz3 Qz31b Qz1 Qz17c.


Import Qz1959.


Import Qz18.





Import Qz18.

Import Qz3 Qz5 Qz1 Qz18.

Import Qz54.




Import Qz5 Qz3 Qz1 Qz54.

Import Qz81 Qz18.




Import Qz81 Qz18.



Import Qz18.

Import Qz54.


Import Qz8f Qze1 Qz1e.
Import Qz23 Qz173.

Import Qz17c.

Import Qz60b.

















Import Qz173.






Import Qz450.


Import Qz3 Qz5 Qz1 Qz54.







Import Qz18.

Import Qz81.


Import Qz8f.


Import Qz1 Qz8f Qz5 Qz3 Qz18.


Import Qz18 Qz54.

Import Qz2ac.
Import SourceAllocation.























Import Qz18 Qz8f.

Import Qz2ac Qze3.

Import Qz54.




Import Qz1c6.















Import Qz173 Qz1 Qz81 Qz3 Qz5 Qz18 Qz54 Qze3.


Import Qz206a.


Import Qz8f.






Import Qz17c.


Import Qz54.



Import Qz54.





Import Qz1959.




Import Qz31b.



Import Qz3 Qz18 Qz5 Qz81 Qz1.





Import Qz8f.




Import Qz31b.


Import Qz5 Qz3 Qz81 Qz17c Qze3 Qz18 Qz2ac.

Import Qz18.

Import Qz1959.








Import Qz18.

Import Qz1959.








Import Qz1c6.



Import Qz1959 Qz5d5 Qz1e Qze3 Qz23 Qz18.


Import Qz31b.






Import Qz1959.







Import Qz8f2.








Import Qz54.




Import Qz54.



Import Qz17c.




















Import Qz1c6.



Import Qz3 Qz18.

Import Qz5 Qz81.










Import Qz5 Qz3 Qz81 Qz1e Qz18 Qz54 Qz1.



Import Qz1c6.

Import Qz17c.



Import Qz173 Qze1 Qz2ac.





Import Qz8f2.















Import Qz17c Qz450 Qz44f Qz23 Qz31b Qz18 Qz5d5 Qze1 Qz81 Qz5 Qz1e.


Import Qz3 Qz17c Qz6ad Qze1 Qz81 Qz5 Qz1e.



Import Qz8f2.


Import Qz5d5.

Import Qz5 Qz3 Qz81 Qze1 Qz17c Qz1.

Import Qz6ad Qz1e Qz8f Qz173 Qz18.

Import Qze3 Qz890 Qz1e.

Import Qz2ac Qz23 Qz1e.



Import Qz450 Qz1 Qz44f.

Import Qz2ac Qz173.

Import Qz44f.



Import Qz44f.


Import Qz31b.

Import Qz1c6.

Import Qz8f.

Import Qz17c.

Import Qz1c2.

Import Qzcb8.



Import Qzcc1 Qzcc3 Qzcc2 Qz54.

Import Qz8f2.

Import Qzcca.






Import Ast HostMemory.

Import Qz1c6 Qz3 Qz1 Qz450 Qz44f Qz23 Qz18 Qz2ac Qz54 Qz81 Qze3 Qz5 Qz1e Qz173.









Import Qz3 Qz1 Qz18 Qz54 Qz5.


Import Qz1c6 Qz3 Qz1 Qz18 Qz2ac Qz81 Qz54 Qz5.
















Import Qzcca.




Import Qz8f2.








Import Qz5 Qz3.





Import Qz5 Qz3 Qz1 Qz18.

Import Qz81 Qze1 Qz5d5 Qz1e.


Import Qze3.

Import Qz54.















Import Qz1c6 Qz17c.




Import Qz2ac.

Import Qz6ad Qz44f Qz2ac.















Import Qz5 Qz3 Qz18 Qz1 Qz173.

Import Qz1c6.

Import Qz17c.


Import Qze1 Qz1e Qz450 Qz81 Qz18 Qz54.

Import Qz81 Qz54 Qz1.

Import Qz5 Qz3.


Import Qz3 Qz18 Qz5.


Import Qz5 Qz81 Qze1.

Import Qz17c.

Import Qz31b.


Import Qze3.

Import Qz44f.

Import Qz173.








Import Qz2ac Qze3.


Import Qz17c.






Import Qz450 Qz23.
















Import Qz5 Qz3 Qz1 Qz18.



Import Qz81 Qze1 Qz2ac.


Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.

Import Qz18 Qz1e Qz3 Qz5 Qz81 Qz23 Qz1f0 Qz1f1 Qz1f7 Qz8ad Qz208.

Import Qz19fb Qz1454 Qzcb8.






Import Qz23 Qz450 Qz18.








Import Qz3 Qz5 Qz81 Qz1 Qz18.







Import Qz8f2.












Import Qz5 Qz3 Qz1.

Import Qz8f Qz18.




Import Qz3 Qz1 Qz18 Qz2ac Qz54 Qz81 Qz5.










Import Qz1 Qz5 Qz3.

Import Qz18 Qz81.

Import Qz18 Qz17c.





Import Qz3 Qz1 Qz5 Qz18.

Import Qz8f Qz5 Qz3.









Import Qz54.


























Import Qz23 Qz450 Qz17c.





Import Qz18 Qz1e Qz5 Qz3 Qz23 Qz450 Qz81.

Import Qz2ac Qze3 Qz54 Qz173 Qz1 Qz17c Qze1.







Import Qz2ac.



Import Qze3 Qz5d5 Qz450 Qz8ad.




Import Qz18b3.


Import Qz1959 Qz60b.




Import Qz5d5 Qz5 Qz3.

Import Qz81 Qze1 Qz17c.

Import Qz1 Qz6ad.

Import Qz1e Qz8f Qz18 Qz173 Qze3.

Import Qz890.

Import Qz2ac Qz23.

Import Qz450 Qz44f.



Import Qz31b.

Import Qz1c6.

Import Qz1c2 Qzcb8.


Import Qzcc1 Qzcc3 Qzcc2 Qz54 Qz8f2 Qzcca.









































Import Qze1 Qze3.






Import Qz450.

Import Qz1959.











Import Qz54.




Import Qz23 Qz1e.

Import Qz44f Qz5d5.









Import Qz1c6.





Import Qz8f2.







Import Qz17c.






Import Qz5.

Import Qz81.

Import Qz81 Qz5.



Import Qze3.







Import Qz5 Qz3 Qz18.


Import Qz5d5 Qz450.

Import Qz5 Qz81 Qze1.


Import Qz5 Qz3 Qz81.

Import Qz54.


Import Qz1.


Import Qz2ac.







Import Qz81.


Import Qz18.



Import Qz5 Qz3 Qz81 Qze1.

Import Qz1.


Import Qz5 Qz18 Qz81 Qz1e Qze3 Qze1.

Import Qz3 Qz1.

Import Qz8f Qz173.



Import Qz81.







Import Qz54.


Import Qz5 Qz18.













Import Qz450 Qz23.


Import Qz54 Qz5 Qz3 Qz81 Qze1 Qz1e Qz173.


Import Qz31b Qze1 Qz81 Qz5 Qz1e.

Import Qz207e Qz207a Qz2079 Qz2078.


Import Qz5 Qz3 Qz81 Qz1.

Import Qz1e Qz18.

Import Qz2ac Qz23.

Import Qz44f.












Import Qz8ad.



Import Qz17c Qz31b Qze1.





Import Qz1e Qz23 Qz18 Qz2ac Qz3 Qz5 Qz8f Qz54 Qz8ad Qz81 Qz450 Qz1c6.

Import Qz1fe6 Qz18b3.



Import Qz8f2.

Import Qz5 Qz3 Qz81 Qze1 Qz17c Qz1.

Import Qz6ad Qz1e Qz8f Qz173 Qz18.

Import Qze3 Qz890.

Import Qz2ac Qz23.

Import Qz450 Qz44f.






Import Qz1c2.















Import Qz1393.












Import Qzcca.




Import Qz2ac.











































































Import Qz60b.





































Import Qz1e Qz18.

Import Qz5 Qz3 Qz81 Qz1e.

Import Qz1.

Import Qz23 Qz18 Qz2ac Qz8ad.


Import Qz5 Qz81 Qz1e.


Import Qze1.


















Import Qze3.


Import Qz5 Qz3 Qz81 Qze1 Qz17c Qz1.

Import Qz1e Qz18.

Import Qze3.

Import Qz2ac Qz23.


Import Qz450 Qz44f.
Import Qz31b.

Import Qzcb8.
Import Qzcc1 Qzcc3 Qz54.

Import Qzcca.


























Import Qzcc3 Qz31b.










Import Qz5 Qz3 Qz81 Qze1 Qz17c Qz1.

Import Qz6ad Qz1e Qz18.
Import Qz2ac.

Import Qz44f.
Import Qzcc1 Qzcc3 Qzcc2.


Import Qz1393.




Import Qz5 Qz3 Qz81 Qze1 Qz1e Qz173.

Import Qze1 Qz1.



Import Qz31b.

Import Qz1e.


Import Qz31b.


Import Qz207e.

Import Qz17c Qz5d5 Qz81 Qze1 Qz1e Qz18 Qz5 Qz3 Qz2ac Qz23 Qz1.

Import Qz450.

Import Qze3 Qz31b.




Import Qz31b.



Import Qze3 Qz1fe6.

Import Qz450.





Import Qz2d05.

Import Qz54 Qze3 Qz1 Qz17c Qz81 Qze1 Qz2ac Qz18 Qz1e Qz5 Qz3 Qz173.




Import Qz1 Qz17c Qz81 Qze1 Qz2ac Qz18 Qz1e Qz5 Qz3 Qz173.

Import Qz23 Qz450 Qze3 Qz31b Qz5d5.

Import Qz18b3 Qz81 Qz450.





Import Qze3.

Import Qz23 Qz450.







Import Qz5d5.


Import Qz31b Qz1c6 Qze3.





Import Qz17c Qz5 Qz18 Qz1e Qze3 Qz81 Qz1.



Import Qz18 Qz1 Qz54 Qz81 Qz5 Qz3 Qz8f.


Import Qz18.


Import Qz54.





Import Qz8f.

Import Qz5 Qz3 Qz17c.




Import Qz450 Qze3 Qz54 Qz81 Qze1 Qz1e Qz18 Qz5 Qz3 Qz2ac Qz1 Qz23 Qz5d5 Qz17c.



Import Qz44f Qz8f2 Qz173.



Import Qz2ac Qz18 Qz1e Qze1 Qz81 Qze3.

Import Qz5 Qz3 Qz173.



Import Qz18 Qz1e Qz81 Qze1 Qze3 Qz54 Qz2ac Qz1 Qz3 Qz5 Qz17c.




Import Qz17c Qz54.




Import Qz1c6.








Import Qz18.


Import Qz17c.

Import Qz2ac.

Import Qz1e Qz81 Qze1 Qz18 Qz2ac Qz3 Qz5 Qz8f Qz890.

Import Qze3 Qz1 Qz173 Qz17c.


Import Qz17c.


Import Qz17c.






Import Qz1 Qz1c6 Qz18 Qz81 Qz5 Qz3.

Import Qz5 Qz3 Qz18 Qz54 Qz81 Qz1c6 Qz1.







Import Qz1623 Qz3 Qz17c Qz1 Qz1393 Qz44f Qz31b Qz18 Qz2ac Qz81 Qze3 Qz5 Qz173 Qz1615 Qz8f.

Import Qz8f Qz54.








Import Qz17c Qz18 Qz1e Qz5 Qz3 Qz81 Qze1 Qz1 Qz2ac Qze3.




Import Qz81 Qze3 Qz54 Qz18 Qz1e Qz5 Qz3 Qz1.











Import pan_commonProps.

Import Qz8f2 Qz1393 Qz44f.



Import Qz1 Qze3 Qz18 Qz5 Qz3 Qze1 Qz81.










Import Qz1.





Import Qz1e Qz17c Qz173 Qz81.












Import Qze3 Qz2ac Qz173 Qz17c.



Import Qz2d0f.

Import Qz17c.







Import Qz81.

Import Qz2ac.

Import Qz17c Qz1e Qz1 Qz54 Qz18 Qz23 Qze1.

Import Qz5 Qz3 Qz173 Qz1c6 Qze3 Qz81.


Import Qz18 Qz8f.

Import Qz1c6.






Import Qz81 Qz54.






Import Qze3 Qz17c.










Import Qz17c.












Import Qz44f.











Import Qz1e Qze3 Qze1 Qz81 Qz1 Qz18 Qz5 Qz3 Qz2ac Qz450 Qz23.

Import Qz8f.


Import Qz54.

Import Qz17c.



Import Qz44f.


Import Qz1e Qz81 Qze1 Qz5 Qz3 Qz8f Qz1 Qz2ac Qz173.

Import Qz18 Qz1e.

Import Qze3.







Import Qz5 Qz3 Qz81 Qze1 Qze3 Qz2ac Qz18 Qz1e Qz173 Qz1.

Import Qz18.


Import Qz1e Qz44f Qz23.





Import Qz1 Qz1c6 Qz18 Qz81 Qz5 Qz3.

Import Qz54 Qz5 Qz81 Qze1.


Import Qz31b Qz2ac Qze3 Qz81.

Import Qz5 Qz3 Qz81 Qz18.

Import Qz5 Qz3 Qz17c Qz6ad Qz18 Qze1 Qz81 Qze3 Qz1e.

Import Qz450 Qz23 Qz8f2 Qzcca Qz18.

Import Qz1.

Import Qz1c6.


Import Qz1 Qz81 Qze1.

Import Qz173.

Import Qz3 Qz18 Qz2ac Qz5 Qz54.


Import Qze3 Qz1e.






Import Qz3 Qz1 Qz81 Qz18 Qz1e Qze1 Qz2ac.


Import Qz5 Qz3 Qz81 Qze1 Qz18 Qz173 Qz2ac Qze3 Qz54 Qz17c Qz1 Qz23.




Import Qz1e Qz1c6.








Import Qz81 Qz18 Qz1 Qz2ac Qz23 Qz5 Qz3.

Import Qz54 Qz17c Qz31b Qz173.



Import Qz60b Qz81 Qze1 Qz5 Qz17c.

Import Qz5 Qz1.

Import Qz3.





Import Qz31b Qz1e Qze3.

Import HostMemory.

Import Qze1.


Import Qz3 Qz5 Qz1.

Import Qz1c6 Qz18.

Import Qz8f.




Import Qz5.

Import Qz173.


Import Qz44f.


Import Qz8f.


Import Qz8f.
Import Qz173.


Import Qz2ac Qze3.



















Import Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz8f2 Qz54 Qz1 Qz2ac.




Import Qz3.
























Import Qz3 Qz5 Qz81 Qze1 Qz6ad Qz1e Qze3 Qz18 Qz1.

Import Qz17c Qz173.

Import Qz8f.

Import Qz44f.

Import Qz3 Qz5 Qz81 Qze1 Qz1e Qz18 Qze3 Qz1.


Import Qz44f.

Import Qz17c.












Import Qz173.

Import Qz5d5.

Import Qz23 Qz450.

Import Qz17c Qze3 Qz2ac.


Import Qz3 Qz5 Qz81 Qze1 Qz1e Qz18 Qze3 Qz1.


Import Qz81.



Import Qz5 Qz81 Qze1 Qze3 Qz31b.







Import Qze1 Qz17c.




Import Qz173 Qz6ad Qz2ac.

Import Qz17c.

Import Qz31b Qz5d5 Qz17c Qz18 Qz1e Qz81 Qze1 Qz5 Qz3 Qz2ac Qze3 Qz23 Qz450 Qz44f.




Import Qz17c Qz450 Qz23 Qz18 Qz5d5 Qze1 Qz81 Qze3 Qz5 Qz1e Qz173.







Import Qz2ac Qz18 Qz81 Qze1 Qze3 Qz1 Qz5 Qz3 Qz173.


Import Qz5 Qz1 Qz81 Qz3.



Import Qz54 Qze3 Qz81 Qz18 Qz1e Qze1 Qz2ac Qz1 Qz5 Qz3 Qz173 Qz17c.






Import Qz81 Qze3 Qz17c Qz173.


Import Classical_Prop FunctionalExtensionality PropExtensionality.


Import Qz173.



Import Qz81 Qze3.














Import Qz8f Qz81.



Import Qz54.


Import Qz1e Qz3 Qz5 Qz81 Qze1 Qze3 Qz18 Qz1 Qz8f.


Import Qz54 Qz1 Qz2ac.
Import Parameters.




Import Qz81.



Import Qz2ac Qz54.








Import Qz1e Qz54 Qz2ac.

Import Qz17c.






Import Qz1 Qz18 Qz81 Qz54 Qz5.


Import Qz18 Qze1 Qz3 Qz5 Qz1.

Import Qz81 Qz1e Qze3 Qz54 Qz8f.

Import Qz890 Qz173 Qz1c6.







Import Qz890.





Import Qz17c Qz173 Qz1c6.




Import list rich_list.

Import Qz81 Qz5 Qz3 Qz1.







Import Qz44f.

Import Qz3.

Import Qze3 Qz173.


Import Qz1.

Import Qz3 Qz5 Qz81 Qz44f Qz1e Qze3 Qz18.

Import Qz450.

Import Qz5d5.


Import Qz1c6 Qz3 Qz1 Qz18 Qz2ac Qz54 Qze1 Qz81 Qze3 Qz173 Qz8f.
Import Qz5.








Import FunctionalExtensionality PropExtensionality.


Import Qz450.


Import Qz1e Qz3 Qz5 Qz81 Qze1 Qz2ac Qz18 Qz23 Qz450 Qz5d5 Qz1.





Import Qzcc1 Qzcb8.
Import Qzcc2 Qzcc3 Qz54.

Import Qzcca Qz8f2.



Import Qz5 Qz3 Qze3.

Import Qz5 Qz3 Qz1 Qz1c6 Qz18.


Import Qz8f Qz1c6 Qz81 Qz1.

Import Qz173 Qz1e Qz81 Qze1 Qz8f Qz890 Qz2ac.


Import Qz8f2 Qzcca.






Import Qzcca Qz6ad Qz17c Qz1e Qze1 Qz81 Qz18 Qz3 Qz5 Qze3 Qz8f2 Qz450 Qz23.

Import Qz8f2.

Import Qz3 Qz17c Qz6ad Qz18 Qze1 Qz81 Qze3 Qz5 Qz1e Qz890 Qz173 Qz8f.





Import Qz2d0f.

Import Qz2d0f.


Import Qz1 Qz54.


Import Qz2d0f.




Import Qz2d79 Qz2d78.


Import Qz44f Qz23 Qz5d5 Qz18 Qz1e Qz5 Qz81 Qze1 Qze3 Qz8f2 Qz54 Qz1 Qz2ac.

Import Qz450 Qz3.

Import Qz31b.

Import Qz173.

Import Qz1623.

Import Qz1615 Qz1655.



Import Qz1454 Qz1c6.



Import Qz1652 Qz1393.

Import Qz17c Qz6ad Qz1615.

Import Qzcca.

Import Qzcc3 Qzcb8.









Import Qzcca.


Import Qz1e Qz81 Qz5 Qz3 Qz1 Qz18 Qz2ac Qze3 Qz450 Qz23 Qze1 Qz5d5 Qz31b Qz173 Qzcc3 Qz1c2 Qz1393.

Import Qz54.

Import Qz1615 Qz1c6.

Import Qz1393 Qz173 Qz1e Qz5 Qz3 Qz81 Qze1 Qz18 Qz2ac Qze3 Qz5d5 Qz1c6.







Import Qz1393 Qz44f Qz1e Qz81 Qze3 Qz31b Qz5d5 Qz1 Qz5 Qz3 Qz18 Qz23 Qze1 Qz2ac.









Import Qz1615 Qz1393.

Import Qz3 Qz5 Qz81 Qz1c2 Qz2ac Qz18 Qz5d5 Qz173 Qze3 Qz1e.

Import Qz31b Qz17c.



Import Qz173.


Import Qz5 Qz3 Qz1 Qz18 Qz2ac Qz1e Qz81 Qz173 Qz8f.

Import Qz1c2.

Import Qze3 Qz54 Qz31b.

Import Qz5d5 Qz1615 Qz1393.

Import Qz281d Qz1768.



Import Qz1768 Qz1c2 Qz174a Qz8f.





Import Qz1768 Qz174a Qz1c2 Qz1393.

Import Qz17c Qz6ad.



Import Qz173 Qz1393 Qz1c6 Qz8f Qz890 Qz5d5.





Import Qz1768 Qz174a Qz1c2.

Import Qz176e Qz1652.



Import Qz2df0.

Import Qz176f.




Import Qz1393 Qz1e Qzcc1 Qzcb8 Qzcc3 Qzcca Qz6ad Qz17c Qz18 Qz23 Qze1 Qz81 Qz5 Qz3 Qz2ac Qz54 Qze3 Qz1 Qz450 Qz5d5 Qz44f Qz8f2.

Import Qz1400.



Import Qz17c Qz1050 Qz1c2 Qz1e Qz18 Qz5 Qz3 Qz81 Qz31b Qz5d5 Qz2ac Qze3.

Import Qzcc1 Qzcc3 Qzcc2 Qze1.

Import Qz1c6.

Import Qzcb8.

Import Qz1400 Qz1050.

Import Qz281d.

Import Qzcc1 Qz281d.
Import Qz2dfe Qz2dff Qz176e.


Import Qz1400 Qz31b Qz1617.


Import Qz1393 Qz1652.


Import Qzcc1 Qzcc2 Qz54.

Import Qzcc3 Qz31b Qz5d5.


Import Qz1393.
Import Qz1652 Qz1655 Qz176a Qz2e00 Qz1617.





Import Qz1776.


Import Qz176a Qz2e00 Qz1617.


Import Qzcca Qz8f2.


Import Qz2df0.

Import Qz1776.

Import Qz176f Qz176a Qz1768.

Import Qz1768 Qz1776 Qz176f Qz1655 Qz81 Qze1 Qz1e Qz1 Qz5 Qz3 Qz18 Qz2ac Qze3 Qz23 Qz450 Qz1623 Qz8f2 Qz173 Qz5d5 Qz44f Qz1c2 Qzcca.

Import Qz31b Qz174a.

Import List.

Import Qz1768 Qz1393 Qz81 Qze1 Qz1e Qz18 Qz2ac Qze3 Qz5d5 Qz173 Qz1c2 Qz54 Qz1615.

Import Qz176a Qzcc1 Qzcb8 Qz8f2 Qz1617 Qz5 Qz3.

Import Qz1050 Qz1617 Qz1400 Qz890 Qz1e Qz31b Qz8f.

Import Qz8f2 Qz1 Qz54 Qz5 Qz3 Qz81 Qze1 Qz18 Qz1e.

Import Qz1c6.

Import Qz3 Qz1 Qz81 Qz18 Qz23 Qz2ac.

Import Qz8f2.


Import Qz176f.



Import Qz1e Qz81 Qze3 Qz1 Qz173 Qz1623 Qz44f Qz31b Qz5d5 Qz18 Qz5 Qz3 Qz450 Qz23 Qz2ac.


Import Qz31b Qz174a Qz1c2.

Import Qze1.



Import Qz2e5f Qzcca.

Import Qz176e Qz450 Qz23.


Import Qz17c Qz31b.



Import Qz6ad Qz17c Qze3 Qzcca.

Import Qz176f Qz1776.

Import Qz1c6 Qz2329 Qz17c Qz450 Qz232d Qz1776 Qz44f Qz23 Qz31b Qz6ad Qz18 Qz2ac Qz5d5 Qz81 Qz1050 Qze3 Qz1e Qz173.

Import Qz176e.

Import Qz1c2.

Import Qz2e60.

Import Qz5 Qz3 Qz81 Qz18 Qz1e Qz2ac Qze3 Qz1050 Qz1c2.

Import Qz1400 Qzcc1 Qzcb8 Qz1768 Qz1615 Qz1617 Qz1393 Qz31b Qz5d5 Qz54 Qze3 Qze1 Qz1c6 Qz8f Qz890.




Import Qz2ac Qz173.









Import Qz2ac.


Import Qz3 Qz5 Qz81 Qze1 Qz44f Qz1e Qze3 Qz18 Qz1.

Import Qz17c.


Import Qz173.

Import Qz2ac.


Import Qz6ad Qz17c Qze1.

Import Qz1c6 Qz3 Qz18 Qz2ac Qze1 Qz81 Qz54 Qz5 Qz173.


Import Qz6ad Qze3 Qz17c.





Import Qz176f.

Import Qz8ad Qz173.

Import Qz1c2 Qz2ac Qz1.


Import Qz8f.

Import Qz1050 Qz17c.


Import Qz1c2.

Import Qz1c6.

Import Qz1c2 Qz31b.


Import Qz8ad.


Import Qz5 Qz3 Qze1 Qz81 Qz1e Qz6ad.



Import Qz5d5 Qz18 Qz2ac Qz31b Qz1.

Import Qz17c.

Import Qze3 Qz1c6.

Import Qz8f.

Import Qz1050.

Import Qz5 Qz3 Qz81 Qze1 Qz1e Qz18 Qz173 Qz8f Qz8ad.

Import Qz1c6 Qz1c2 Qze3 Qz1 Qz23 Qz450 Qz44f Qz3 Qz5.

Import Qz1c6.


Import Qz3 Qz5 Qz1c6 Qz18.


Import Qz81 Qz17c Qz173 Qz8f.

Import Qz1e Qz173.

Import Qze1.

Import Qz6ad Qze3 Qz81 Qze1 Qz1e Qz3 Qz5 Qz1.


Import Qz44f Qz23.

Import Qzcca Qz17c Qz6ad.

Import Qz2e61 Qz2e60 Qz2329 Qz232d.

Import Qz2e62.

Import Qzcc1 Qzcc3 Qzcc2 Qz8ad Qz5d5.












Import Qz8f.












Import Qz173 Qz1617 Qz890 Qz54.

Import Qzcc3 Qzcc1 Qzcb8 Qz1 Qz1c6 Qz54 Qz5d5 Qz23 Qz2ac Qze3 Qz1e Qz18 Qz5 Qz3 Qze1 Qz81.

Import Qz1393 Qz450.

Import Qz8f.






Import Qz176f.

Import Qz81.

Import Qz8f.

Import Qz1768.


Import Qz2e63.
Import Qzcc3 Qz8f.
Import Qzcc1 Qz31b Qzcb8.
Import Qz1f4c.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).

(* open_system_call also exporting the canonical call entry. *)
Lemma open_system_call2 {F}(u v:state 64 F)args:
panSem.code u=guest_table ->
evaluate(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args,u)=(None,v) ->
exists ls rv z,evaluate(body,set_locals ls(dec_clock u))=(Some(panSem.Return rv),z) /\
v=set_locals(locals u)z /\
reached(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)u body(set_locals ls(dec_clock u)) /\
system_call_entry args u(set_locals ls(dec_clock u)).
Proof.
intros Code Run.
assert(Fn:FLOOKUP guest_table(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(body,One)))by(vm_compute;reflexivity).
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ Code Fn Look)as Eq;subst pc.
exists ls,rv,mid;split;[exact Body|split;[reflexivity|split]].
- eapply reached_child;[apply reached_root|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Run)]].
- exists vs,body,ls,rt;split;[exact Args|split;[exact Look|reflexivity]].
Qed.

(* Writers requested only for the actual call entry, with its reach, guard, gap and word. *)



(* A completed system call preserves the joint invariant, given the writers of its body run. *)



(* bb59: writers scoped to the actual call entries. *)
End Qz2e64.

Module Qz2e65.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2510 Qz2cfc Qz2cef Qz2ab0 Qzcc1 Qzcb8 Qz2329 Qz6f8 Qz3 Qz1 Qz1393 Qz450 Qz232d Qz23 Qz1fc1 Qz2b40 Qz8ad Qz18 Qz2ac Qz81 Qze3 Qz5 Qz1e Qz2e64.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import panLang.
(* The first call in withdrawal_catalog_history is now a consequence of
   the checked arena invariants alone. *)
Theorem beacon_returned_catalog input ctxt s0 k b t bo arr pl rows n bs cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
checked_live_saved_pairs start ->reached Qz1e.entry_call start beacon_call_site b ->
evaluate(beacon_call,b)=(None,t) ->FLOOKUP(globals b)(strlit "ws")=Some(ValWord cell) ->
has_word b(strlit "pl")pl ->w2n cell+8<=w2n bs ->
prior_withdrawal_catalog b bo arr pl rows n bs cell ->
prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros D start Checked Rb Run Ws Pl Low Cat.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz23.declaration_domain guestAst _ s0 D)).
destruct(checked_pair_order start M (declaration_base _ _ _ D)(live_saved_pairs_sound _ (proj1 M) Checked))as[U P].
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
rewrite(proj2 beacon_call_shape)in Run.
destruct(open_system_call2 b t beacon_args (proj1 Mb) Run)as(ls & rv & z & Body & -> & Rs & Entry).
set(sys:=set_locals ls(dec_clock b))in *.
assert(Site:reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)sys).
{ rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape);eapply reached_trans;[|exact Rs].
eapply reached_child;[apply reached_root|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ Rb Site)as Root.
destruct(initialized_beacon_witness_catalog input ctxt s0 k b sys D Rb Site U P)
as(_ & _ & _ & _ & _ & _ & ws & Wh & _ & Sw & _).
rewrite Ws in Wh;injection Wh as <-.
destruct(block_entry_word start b 0 M (declaration_base _ _ _ D) U P Rb (N.le_0_l _))as(before & Rbefore & ToB & BeB & _).
destruct(environment_locations_cut input ctxt s0 k 0 D U P before Rbefore (N.le_0_l _))as(be & hp & Be & _).
rewrite Be in BeB.
pose proof(beacon_env_room input ctxt s0 k b 0 bo arr pl rows n bs cell be D U P Rb (N.le_0_l _) Cat BeB)as Room.
pose proof(beacon_env_band beacon_args sys input ctxt s0 k b 0 bo arr pl rows n bs cell be D U P Rb (N.le_0_l _) Cat BeB Entry Root)as Band.
destruct(beacon_join_from_storage input ctxt s0 k b sys z 0 bs pl rows n bo arr cell (be+n2w 32)%w rv
D Rb Pl Entry Root U P (N.le_0_l _) Body Cat Sw Low Band Room
(fun j=>beacon_journal_band beacon_args sys j input ctxt s0 k b 0 bo arr pl rows n bs cell be D U P Rb (N.le_0_l _) Cat BeB Entry Root))
as(Early & Join & _).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(prior_withdrawal_catalog_frame b sys bo arr pl rows n bs cell Mb eq_refl Cat)as C.
destruct(joined_system_return input ctxt s0 k b sys z rv 0 bs pl rows n bo arr cell D Rb Pl Root Body (N.le_0_l _) U P Low Early Join C)as(Final & _).
exact(prior_withdrawal_catalog_frame z (set_locals(locals b)z) bo arr pl rows n bs cell
(mapped_preserved _ _ _ _ Body Ms) eq_refl Final).
Qed.
End Qz2e65.

Module Qz2e66.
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
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qz4f5 Qz220d Qz229a Qz182f Qz24c6 Qz22f6 Qz3 Qz1 Qz44f Qz23 Qz12bc Qz24eb Qz18 Qz186f Qz2c Qz2ac Qz5d5 Qz81 Qz54 Qze3 Qz5 Qz1e Qz8f2.
Import Qz24fe.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.

Import alignment.

Theorem created_alive_post input ctxt s0 k(en z:state 64 HostMemory.HostMemory) ret lower bs pl rows n bo arr tx log builder msg fence first key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
w2n sponge_frontier<=w2n bs ->w2n bs<=w2n(block_key_address bs) ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
created_key en bs tx msg fence first key ->has_word en(strlit "addr")key ->
lookup_indexes z bs pl rows n bo arr tx log builder msg fence first /\
preserves_reservations en z bs tx msg fence first /\
(forall sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord sp)).
Proof.
intros D start At0 U P Run Low Floor Order Ix Created Ka.
assert(C0:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz81.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz81.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached (function_body guestFn_is_account_alive) en(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Whole B)as Tl.

lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> Out.
assert(Ez:state_frame z=state_frame last)by(rewrite <-Out;reflexivity).
pose proof(mapped_preserved _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.

pose proof(reached_trans _ _ _ _ _ _ At0 At)as Site.
pose proof(lookup_indexes_frame en x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(created_key_keep en x bs tx msg fence first key (preserve_reservations_frame en x _ _ _ _ _ eq_refl)Created)as Cx.
destruct(created_key_reads x bs tx msg fence first key Cx(proj2(proj2 Index)))as(Tx & Bl).
assert(Arg:has_word x(strlit "addr")key)by reflexivity.
pose proof(local_resident_indexes input ctxt s0 k x y _ key lower bs pl rows n bo arr tx log builder msg fence first
D Site U P ltac:(lia) Floor Order Index Tx Bl Arg B)as Post.
pose proof(resident_reservations input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D Site U P B ltac:(lia) Floor key Tx Bl Arg (proj1 Index))as Pass.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
split;[apply(lookup_indexes_frame last z _ _ _ _ _ _ _ _ _ _ _ _ Ez);exact(lookup_indexes_data y last _ _ _ _ _ _ _ _ _ _ _ _ Post Data Dom Byte)|].
split.
- intros X R.
pose proof(Pass X(preserve_reservations_frame en x _ _ _ _ _ eq_refl X R))as Ry.
exact(preserve_reservations_frame last z _ _ _ _ _ Ez X(owning_data_same y last bs tx msg fence first X Ry Data Dom Byte)).
- intros sp Sp.
rewrite(f_equal globals Ez:globals z=globals last),(f_equal snd Data:globals last=globals y).
exact(get_account_optional_returns_scratch x y sp _ Me Sp B).
Qed.
End Qz2e66.

Module Qz2e67.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qzcc9 Qz8d7 Qz3 Qz17c Qz32a Qz6ad Qzd13 Qz876 Qz8e9 Qze78 Qze1 Qz81 Qz8e8 Qz5 Qz1e Qzc74 Qzab6.

Open Scope N_scope.

Local Fixpoint preceding_calls(p:prog 64):list funname:=
if tail_marker p then [] else
match p with
| Seq a b|If _ a b=>preceding_calls a++preceding_calls b
| While _ b|Dec _ _ _ b=>preceding_calls b
| DecCall _ _ f _ b|Call(Some(_,Some(_,(_,b))))f _=>f::preceding_calls b
| Call _ f _=>[f]
| _=>[]
end.

Local Fixpoint preceding_functions fuel seen pending:=
match fuel,pending with
| S k,f::tail=>
if existsb(fun g=>bool_decide(g=f))seen then preceding_functions k seen tail
else preceding_functions k(f::seen)(preceding_calls(body_named f)++tail)
| _,_=>seen
end.
Local Definition before_names:=Eval vm_compute in preceding_functions 5000 [](preceding_calls Qz1e.entry_call).
Local Definition before_name f:=existsb(fun k=>bool_decide(k=f))before_names.
Local Definition witness_read_suffix(p:prog 64):bool:=
match p with DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_account_optional")|_=>false end.

Local Example witness_after_initialization:
forallb(cut_entry tail_marker witness_read_suffix before_name)(functions guestAst)=true /\
before_cut tail_marker witness_read_suffix before_name Qz1e.entry_call=true /\
before_cut tail_marker witness_read_suffix before_name (function_body guestFn_ws_storage_root_of)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example nibble_stable:keeps_key nibble_key after_mpt_calls initialized_attempt_tail=true.
Proof. vm_compute;reflexivity. Qed.

Local Opaque functions keeps_key Qz17c.entry_ok forallb.

Theorem create_root_nibble input ctxt initial k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached Qz1e.entry_call start (function_body guestFn_ws_storage_root_of) s ->
allocated_before_block s nibble_key 64.
Proof.
intros D start Visit.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ _ _ D).
destruct witness_after_initialization as(Closed & Init & Bad).
destruct(reached_cut _ _ _ Closed _ _ _ _ C Init Bad Visit)as(q & st & K & Before & After).
pose proof(reached_selected tail_marker _ _ _ _ C Before K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_nibble input ctxt initial k st D Before)as(bs & ptr & B & P & Fit).
pose proof(path_code _ _ C _ _ Before)as Code.
exists bs,ptr;split;[|split;[|exact Fit]].
- rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Code
(proj2 block_pointer_after_init)After));exact B.
- rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ Code nibble_stable After));exact P.
Qed.
End Qz2e67.

Module Qz2e68.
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
Import panSem.
Import alist.
Import panProps.
Import asm.
Import Parameters.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import Qz76 Qz2415 Qz2416 Qz2f2 Qz3 Qz2b5 Qz450 Qz12c7 Qz44f Qz334 Qz23 Qz197 Qz455 Qz18 Qz8e9 Qz2ac Qz5d5 Qz36e Qze1 Qz31e Qz81 Qzc54 Qz12c5 Qz5 Qz1e Qz17e9 Qz159 Qz4f.

Import Qz2417 Qz2e67 Qz241b Qz240c Qz185d Qz1c55 Qzf79 Qze97 Qz1c2d Qz1c23 Qz1c2b Qz1bef Qz1cf9 Qze3 Qz54 Qzde Qz1f22 Qz1 Qz186f Qzf19 Qz479 Qzcc9.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(function_body guestFn_ws_storage_root_of).

Theorem deploy_storage_light input ctxt s0 k (s t o:S) ev rec key ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start deploy_checks s ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
frame_record ev ->w2n rec+104<=w2n ev ->has_word s(strlit "addr")key ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
qbb o ev rec s ->qbb o ev rec t.
Proof.
intros D start At U P Run Low Fr Gap Key RM I.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(deploy_writers _ _ _ _ _ _ (reached_root _ _) (proj1 Ms) Key Run)
as[Eq|(x & y & a & b & r & q & Rx & Ex & Kx & Mark & Ra & Ea & Read & Et)].
{ exact(qbb_frame o s t ev rec Eq I). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(runtime_msg_state_frame s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(block_read_mark_layout x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)
as(G & hp & H & Fit).
pose proof(qbb_frame o s x ev rec Ex I)as Ix.
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix)))as(sp & Sp & Floor & Cap).
assert(Iy:qbb o ev rec y).
{ refine(high_keys_banks o x y ev rec Fr Gap _ _ (proj1 Ix)(proj2 Ix)).
- intros name In;apply G;unfold setter_layout_keys,frame_keys in *;cbn[List.map List.In]in In|-*;tauto.
- intros addr Hi;apply(block_read_mark_high x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark).
change(w2n heap_limit)with scratchStart;lia. }
pose proof(qbb_frame o y a ev rec Ea Iy)as Ia.
apply(qbb_frame o b t ev rec Et).
pose proof(reached_trans _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(create_root_nibble input ctxt s0 k a D Root)as(owner & nib & Bs & Nib & Nlo).
pose proof R as(h & old & fresh & warm & Ptr & Al & Lim & Room & Tx & Fm & Mf & End & BG & _).
assert(Ka:forall name,List.In name setter_layout_keys ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite (Ka _ (or_introl eq_refl)),BG in Bs;injection Bs as <-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[exact Sp|unfold setter_layout_keys;cbn[List.map List.In];tauto]. }
assert(Ha:heap_ptr_at a hp)by(change(heap_ptr_at(state_frame a)hp);rewrite Ea;exact H).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Ra Run Read)as Time.
refine(high_keys_banks o a b ev rec Fr Gap _ _ (proj1 Ia)(proj2 Ia)).
- intros name In;assert(Cases:List.In name root_keys \/name=strlit "scratch_ptr").
{ unfold frame_keys in In;unfold root_keys;cbn[List.map List.In]in In|-*;intuition congruence. }
destruct Cases as[InK| ->].
+ pose proof root_keys_check as All;rewrite List.forallb_forall in All.
exact(full_globals_sound _ _ (@checked_keys_sound _ name) root_read (All name InK) a b _ (proj1 Ma) Read).
+ rewrite Spa;exact(sr_returns_scratch a b sp q Ma Spa Read).
- intros addr Hi;refine(root_high_cell input ctxt s0 k a b q nib addr hp sp lower D Root ltac:(lia) Ha Fit Spa ltac:(lia) U P ltac:(lia) Nib _ Read).
change(w2n heap_limit)with scratchStart in Lim;lia.
Qed.
End Qz2e68.

Module Qz2e69.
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
Import Qz2ef Qz21bf Qz2299 Qz2409 Qz240a Qz2243 Qz2362 Qz2403 Qz1f39 Qz8b7 Qz3 Qz1 Qz450 Qz44f Qzde Qz23 Qzd52 Qz18 Qzdf7 Qze7 Qz2ac Qz5d5 Qze3e Qz81 Qz55 Qzbfc Qze3 Qz1828 Qzf0d Qz5 Qz1cf9 Qzab5 Qz1e.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Import Qz23fd Qze97 Qzf19 Qz203d Qz23b0 Qz1321 Qz1c74 Qz186f.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation optional_body := (function_body guestFn_get_account_optional).
Local Abbreviation final_account := (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test := (If empty_sender_test empty_sender_call panLang.Skip).

Local Example optional_decl:
FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem resident_account_tables input ctxt s0 k (en z:S) ret lower bs pl rows n bo arr tx log builder msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_get_account)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock z ->w2n sponge_frontier<=w2n bs ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
table_resident_key_at en tx 8 20 target ->table_resident_key_at en bs 72 20 target ->
has_word en(strlit "addr")target ->
evaluate(function_body guestFn_get_account,en)=(Some(panSem.Return ret),z) ->
runtime_message_tables z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Root U P Time Sponge RM Tk Bk Addr Run.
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
pose proof(proj1(resident_paid_effect input ctxt s0 k e y result lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Root ReadSite) U P Get0 ltac:(lia) Sponge target
(table_resident_key_frame en e _ _ _ _ eq_refl Tk)
(table_resident_key_frame en e _ _ _ _ eq_refl Bk) K
(runtime_msg_state_frame en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)))as Ry.
destruct Ry as(hp & old & fresh & warm & L).
pose proof L as(Ptr & Align & Lim & Bt & Tf & Fm & Mf & Fh & _).
destruct(empty_fresh start en y (set_var(strlit "a")result(set_locals(locals en)y)) last z _ hp ret
M0 (Qz450.declaration_base _ _ _ D) Root Post Ptr Align Lim ltac:(lia) eq_refl Tail Frame HighK)as(stop & Out).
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
End Qz2e69.

Module Qz2e6a.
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
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qz1c5b Qz8c3 Qz2ef Qz1c6 Qz3 Qz1 Qze05 Qzde Qz1c5a Qz1c59 Qz1c23 Qzfc Qz23 Qz1c2d Qz206d Qz1c2b Qz1bee Qz18 Qz186f Qz2c Qz12bf Qze1c Qze7 Qz2ac Qz5d5 Qze1 Qz31e Qze3e Qz81 Qzf19 Qz54 Qz679 Qz906 Qz203d Qze3 Qze97 Qz5 Qz1cf9 Qzab5 Qzf79 Qz1e Qz6a5 Qz173 Qz1288 Qz12be.

Import Qz24ff Qz24f9 Qz1f22 Qz1c2c Qz1bef Qz1a9 Qz1010 Qz1483 Qz473 Qz479.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


Import Qz2500 Qz2e68 Qz2e69 Qz240c Qze89 Qzbfc Qz186f Qzf19 Qze3 Qz203d Qz44f Qze97 Qz1 Qz1c2b.
Local Lemma deploy_entry:function_body guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.


Definition deploy_seed(en:S):=exists bs pl rows n bo arr tx log builder msg fence first target,
w2n sponge_frontier<=w2n bs /\
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first /\
table_resident_key_at en tx 8 20 target /\table_resident_key_at en bs 72 20 target /\
has_word en(strlit "addr")target.

Theorem deploy_light input ctxt s0 k (en z o:S) ev rec ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_account_deployable)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
frame_record ev ->w2n rec+104<=w2n ev ->deploy_seed en ->qbb o ev rec en ->qbb o ev rec z.
Proof.
intros D start Visit U P Run Low Fr Gap
(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & target & Sponge & RM & Tk & Bk & Addr) I.
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ _) Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in * end.

pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(runtime_msg_state_frame en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)as Re.
pose proof(table_resident_key_frame en e _ _ _ _ eq_refl Tk)as Te.
pose proof(resident_account_tables input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first target
D Root U P ltac:(lia) Sponge Re Te (table_resident_key_frame en e _ _ _ _ eq_refl Bk)eq_refl Get)as Rm.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 I)))as(sp & Sp & Floor & Cap).
pose proof(readable_account_light input ctxt s0 k e mid o ev rec value sp lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia) Fr Gap Re target (or_intror Te)eq_refl Sp Floor Cap(qbb_frame o en e ev rec eq_refl I))as Im.
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:has_word x(strlit "addr")target)by(unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
apply(qbb_frame o last z ev rec Frame).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
exact(deploy_storage_light input ctxt s0 k x last o ev rec target ret lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Visit Post) U P Tail ltac:(lia) Fr Gap Key
(runtime_msg_state_frame mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rm)(qbb_frame o mid x ev rec eq_refl Im)).
Qed.

Lemma direct_account_deployable input ctxt s0 k lower (a u h o:S) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "account_deployable")args ->
direct_seed (before_mark mark body) h(strlit "account_deployable") deploy_seed ->
preserves_lexical_invocation(before_mark mark body)h(qbb o ev rec)site(strlit "account_deployable")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "account_deployable")=Some([(strlit "addr",One)],(function_body guestFn_account_deployable,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.

pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Re.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
- exact(deploy_light input ctxt s0 k _ z o ev rec rv lower D Re U P Body Low Fe Gap
(Seeds site args x _ ls rt Here Route Enter)(qbb_data o x _ ev rec eq_refl Ix)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(function_body guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)
ltac:(vm_compute;reflexivity) _ _ Body ex eq_refl).
Qed.
End Qz2e6a.

Module Qz2e6b.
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
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qz24fe Qz458 Qz4f5 Qz3 Qz32d Qz2df Qz1 Qze05 Qz1a9 Qzde Qz1c59 Qz1c23 Qz456 Qzfc Qz23 Qz1c2d Qz206d Qz1bef Qz1c2b Qz1bee Qz1f22 Qz18 Qz186f Qz2c Qz2ac Qz5d5 Qz31e Qz81 Qz479 Qze3 Qz128a Qze97 Qz5 Qz1c57 Qz1cf9 Qz1e Qz173.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.


Import Qz24ff Qz24f9 Qz1483 Qz1010 Qz2500 Qz2e6a Qz44f Qz2299 Qzf0d Qz12bc Qz203d.
Import alignment.
Theorem is_alive_readable input ctxt s0 k(en z o:state 64 HostMemory.HostMemory) ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
frame_record ev ->w2n rec+104<=w2n ev ->
runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first ->
forall key,readable_phase true en tx key ->has_word en(strlit "addr")key ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->
qbb o ev rec en ->qbb o ev rec z.
Proof.
intros D start At0 U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs & Ps).
assert(C0:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz81.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz81.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached (function_body guestFn_is_account_alive) en(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ At Whole B)as Tl.

pose proof(runtime_tables_data en x _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl)as Rx.
pose proof(readable_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(get_account_optional_returns_scratch x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.

assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite (f_equal fst Data:memory last=memory u).
exact(readable_optional_high input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D
(reached_trans _ _ _ _ _ _ At0 At) Rx Phase eq_refl Sp ltac:(lia) ltac:(lia) U P B ltac:(lia)). }
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals last)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+ exact(is_account_alive_frame_keys en _ _ (proj1 Men) Whole _ (or_introl eq_refl)).
+ exact(is_account_alive_frame_keys en _ _ (proj1 Men) Whole _ (or_intror(or_introl eq_refl))).
+ exact(is_account_alive_frame_keys en _ _ (proj1 Men) Whole _ (or_intror(or_intror(or_introl eq_refl)))).
+ exact(is_account_alive_frame_keys en _ _ (proj1 Men) Whole _ (or_intror(or_intror(or_intror eq_refl)))).
+ rewrite(f_equal snd Data:globals last=globals u);transitivity(Some(ValWord sp));[exact Sy|symmetry;exact Sp]. }
exact(qbb_data o last _ ev rec eq_refl (high_keys_banks o en last ev rec Fe Gap Gk High Bs Ps)).
Qed.
Lemma direct_alive_readable input ctxt s0 k lower (a u h o:state 64 HostMemory.HostMemory) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "is_account_alive")args ->
direct_seed (before_mark mark body) h(strlit "is_account_alive") readable_rt ->
preserves_lexical_invocation(before_mark mark body)h(qbb o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Re.
destruct(Seeds site args x _ ls rt Here Route Enter)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Kp & Ka).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(qbb_data o x _ ev rec eq_refl Ix).
destruct(executing_scratch_ptr _ ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(is_alive_readable input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "is_account_alive")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.


Definition owned_creation_address (s:state 64 HostMemory.HostMemory):=exists bs pl rows n bo arr tx log builder msg fence first addr owns,
w2n sponge_frontier<=w2n bs /\lookup_indexes s bs pl rows n bo arr tx log builder msg fence first /\
runtime_tables_owning s bs tx msg fence first owns /\owns addr 24 /\aligned 3 addr /\has_word s(strlit "addr")addr.

Lemma owned_deploy_seed s:owned_creation_address s ->deploy_seed s.
Proof.
intros(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & addr & owns & Floor & (RM & Cache & Read) & Own & Room & Al & Addr).
destruct(address_queries s bs tx msg fence first addr (ex_intro _ owns(conj Own Room)) Al Read)as(Tk & Bk).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
exact(conj Floor(conj RM(conj Tk(conj Bk Addr)))).
Qed.

Lemma deploy_readable s:deploy_seed s ->readable_rt s.
Proof.
intros(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & addr & _ & RM & Tk & _ & Addr).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
exact(conj RM(conj(or_intror Tk)Addr)).
Qed.
End Qz2e6b.

Module Qz2e6c.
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
Import Qzd65 Qz229a Qz184f Qz1837 Qz1d0a Qz6aa Qz1787 Qzf7a Qz6a8 Qzd4 Qz3 Qz1 Qz1386 Qzed5 Qz18 Qz19a8 Qzed2 Qzf7c Qz1378 Qz1379 Qzefe Qz11a9 Qz1829 Qze99 Qze97 Qzf0d Qz5 Qz670 Qzc08 Qzf79 Qz6a5 Qz159 Qzd60 Qz8c5 Qzebc.
Open Scope N_scope.

Local Abbreviation setter := (function_body guestFn_htab_set).

Local Opaque evaluate guest_table guestAst.

(* The two message tables have different key widths. The record
   binding identifies the owner even after an array relocation. *)
Lemma created_access_key {F}(x:state 64 F)bs tx msg fence first ca hp row:
let spec:=Build_record_table 152 20 24 4 in
created_key x bs tx msg fence first ca ->
gas_cell x msg 152=panSem.Word(table_address row) ->
heap_ptr_at x hp ->reusable_instance_ready x hp row ->resident_read_key hp row ca.
Proof.
intros spec(Al & _ & owns & (top & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & T & Group & _ & Bounds) & Own)
Slot H Ready.
pose proof(heap_fold x hp top H Ptr)as Eq;subst top.
destruct(row_binding_member x msg message_access_rows warm spec T (or_introl eq_refl))as(pre & actual & post & Ord & (Field & Bytes & _)).
assert(I:List.In actual((old++fresh)++warm))by(apply in_or_app;right;rewrite Ord;apply in_elt).
destruct(proj1 Group actual I)as(R & Apart).
assert(Eq:row=actual)by(apply(reusable_address_unique x hp hp row actual Ready R);
pose proof(proj2 Field)as B;change(gas_cell x msg 152=panSem.Word(table_address actual))in B;rewrite Slot in B;now injection B).
subst actual;destruct(Bounds ca 24 Own)as(_ & _ & End).
change(table_bytes row=20)in Bytes.
refine(allocated_region_supplies_resident_query hp row ca 3 Al ltac:(lia) End _).
intros b len c n [-> ->] Seg;exact(Apart ca 24 c n Own Seg).
Qed.
Theorem resident_warm_owned {F}(s t:state 64 F)bs tx msg fence first r hp key value ret (owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->runtime_tables_owning s bs tx msg fence first owns ->
warm_binding s msg r ->truncate_row s hp r ->heap_ptr_at s hp ->
resident_read_key hp r key ->
has_word s(strlit "t")(table_address r) ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
mutable_cells s t tx hp /\exists top,heap_ptr_at t top /\w2n hp<=w2n top.
Proof.
intros BsOwn TxOwn FenceOwn M (h0 & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Slot Row H Q ArgD Key Val Run.
pose proof(heap_fold s hp h0 H Ptr)as E;subst h0.
destruct(warm_binding_spec s msg r Slot)as(spec & Member & AtSlot).
destruct(row_binding_member s msg _ _ spec Warm Member)as(pre & target & post & WarmEq & ((_ & Dptr) & _)).
rewrite AtSlot in Dptr;injection Dptr as Di.
set(front:=(old++fresh)++pre).
assert(Eq:(old++fresh)++warm=front++target::post)by(unfold front;rewrite WarmEq;repeat rewrite <-app_assoc;reflexivity).
assert(Iw:List.In target warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In target((old++fresh)++warm))by(apply in_or_app;now right).
assert(target=r)by exact(reusable_address_unique s hp hp target r(proj1(proj1 Gr target It))(proj1 Row)(eq_sym Di)).
subst target.
pose proof(reusable_set_segment s t hp r key value ret (proj1 Row) H Max M ArgD Key Val Run)as Keep.
assert(Mutable:mutable_cells s t tx hp).
{ intros off q I SlotQ Tr b len a Seg Cell.
destruct(journal_mutable_spec off I)as(specQ & InSpec & Mut & E);subst off.
destruct(row_binding_member s tx tx_rows fresh specQ Tx InSpec)as(preR & row & postR & Parts & (Sq & _)).
assert(Iq:List.In row(old++fresh))by(apply in_or_app;right;rewrite Parts;apply in_elt).
assert(Im:List.In row((old++fresh)++warm))by(apply in_or_app;now left).
assert(row=q)by(apply(reusable_address_unique s hp hp row q(proj1(proj1 Gr row Im))(proj1 Tr));pose proof(proj2 Sq);congruence).
subst row.
assert(Ne:table_address r<>table_address q)by(intro Bad;exact(nodup_app_distinct (old++fresh) warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1 Tr)as(Base & _ & Str & Rep).
destruct(reusable_table_contents_segments s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
exact(Keep b len a Low Size End (proj1(apart_as_segments _ _)Peer b len Seg) Cell). }
rewrite Eq in Gr,ND.
destruct(setter_layout_globals s t hp ret M H A Max Run)as(_ & top & P & Al & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Next:exists arrays,reusable_instance_group t top owns(front++replace_arrays r arrays::post) /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a).
{ destruct(resident_query_truncate_result s t hp r key value ret Row H A Max Q M ArgD Key Val Run)
as[Same|(ns & ord & stop & Ps & _ & Grown)].
- exists(table_arrays_at r);replace(replace_arrays r(table_arrays_at r))with r by(destruct r;reflexivity).
pose proof(raise_row_bound _ _ _ _ Same(proj1 Span))as New.
exact(bounded_segment_member s t hp top owns front r post Gr ND(proj1 Span)Bounds Dom Byte
(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound))) (proj2(proj2(proj2(proj1 New))))).
- pose proof(heap_fold t top stop P Ps)as E;subst stop.
exists(table_arrays_at(relocated_row r hp ns ord)).
exact(relocated_segment_member s t hp top owns front r post ns ord Gr ND(proj1 Span)Bounds Dom Byte
(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound))) (proj1 Grown)). }
destruct Next as(arrays & Group & W).
split;[|split;[exact W|split;[exact Mutable|exists top;exact(conj P(proj1 Span))]]].
pose proof(block_set_names s t ret M Run)as Gl.
exists top,old,fresh,(pre++replace_arrays r arrays::post).
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(updated_row_bindings t msg _ pre r post arrays);rewrite <-WarmEq.
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold contained_word;lia]]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
*
replace ((old++fresh)++(pre++replace_arrays r arrays::post))with(front++replace_arrays r arrays::post)by(unfold front;repeat rewrite <-app_assoc;reflexivity).
split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End Qz2e6c.

Module Qz2e6d.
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
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qz127f Qzd65 Qz1c6 Qz23f9 Qz229a Qz182f Qz26ec Qzd4 Qz3 Qz1 Qz2e6c Qz16fc Qzde Qz12bc Qz184 Qz24eb Qz18 Qzdf2 Qz1c4d Qz3d2 Qz54 Qz679 Qzf0d Qz5 Qzc08 Qz8f2 Qz6a5 Qz149 Qzd3 Qz159 Qzebc Qze0c Qz12e5.
Import Qz21bc Qz22eb.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma creation_setter_view {F}(s t:state 64 F) child tab key:
mapped s ->has_word s(strlit "contract_address")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->evaluate(warm_call,s)=(None,t) ->
exists setter_entry fin rv,
state_frame setter_entry=state_frame s /\state_frame t=state_frame fin /\locals t=locals s /\
has_word setter_entry(strlit "t")tab /\has_word setter_entry(strlit "key")key /\
has_word setter_entry(strlit "value")(n2w 1) /\
evaluate(function_body guestFn_htab_set,setter_entry)=(Some(panSem.Return rv),fin).
Proof.
intros M K Ev (D & Slot) Run.
destruct(returning_local_call s t None _ _ Run)as(b & ls & sh & ret & z & (vs & Args & Look & _) & Call & Outer & Names).
cbn[Qz23f9.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
change(evaluate(Seq warm_mark (panLang.Return(panLang.Const(n2w 0))),entry)=(Some(panSem.Return ret),z))in Call;destruct(returning_sequence warm_mark _ entry z ret eq_refl Call)as(mid & Write & End).
assert(EndFrame:state_frame z=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call entry mid None _ _ Write)as(pc & l & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval entry)[frame_slot 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read entry child 168 tab Ev D Slot)in Read.
change(eval entry(Var Local(strlit "addr")))with(Some(ValWord key))in Read;injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(panSem.code entry)with(panSem.code s)in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(setter_entry:=st)in * end.
exists setter_entry,fin,rv.
split;[reflexivity|split;[now rewrite Outer,EndFrame,Inner|split;[exact Names|]]].
exact(conj eq_refl(conj eq_refl(conj eq_refl SetCall))).
Qed.

Theorem creation_warm_lookup {F}(s t:state 64 F) ev bs pl rows n bo arr tx log builder msg fence first ca:
mapped s ->frame_record ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
gas_cell s ev 168=gas_cell s msg 152 ->linked_slot s msg 152 ->
has_word s(strlit "contract_address")ca ->created_key s bs tx msg fence first ca ->
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(warm_call,s)=(None,t) ->
locals t=locals s /\created_key t bs tx msg fence first ca /\
lookup_indexes t bs pl rows n bo arr tx log builder msg fence first /\
preserves_regions s t bs tx msg fence first.
Proof.
intros M Fr Ev Link Tr K Created I Run.
destruct(proj1 I)as(hp & old & fresh & warm & Ptr & _).
destruct(Tr hp Ptr)as(r & Slot & Row).
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(scalar_frame_access s ev 168 M Fr);[lia|reflexivity]).
destruct(creation_setter_view s t ev (table_address r) ca M K Ev (conj D(eq_trans Link Slot)) Run)
as(en & fin & rv & Entry & Exit & Names & Tab & Key & V & SetCall).
pose proof(lookup_indexes_frame s en _ _ _ _ _ _ _ _ _ _ _ _ Entry I)as(Rm & Cache & Idx).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(SlotE:gas_cell en msg 152=Word(table_address r))by(rewrite(f_equal(fun x=>gas_cell x msg 152)Entry:gas_cell en msg 152=gas_cell s msg 152);exact Slot).
assert(H:heap_ptr_at en hp)by(change(heap_ptr_at(state_frame en)hp);rewrite Entry;exact Ptr).
pose proof(truncate_row_data s en hp r (f_equal memory Entry)(f_equal memaddrs Entry)(f_equal be Entry) Row)as Re.
pose proof(created_key_keep s en bs tx msg fence first ca(preserve_reservations_frame s en _ _ _ _ _ Entry)Created)as Ce.
pose proof(created_access_key en bs tx msg fence first ca hp r Ce SlotE H (proj1 Re))as Query.
set(O:=message_table_regions bs pl rows n bo arr tx log builder fence first).
assert(Pass:preserves_regions s t bs tx msg fence first).
{ intros X Old.
set(Both:=fun b len=>O b len \/X b len).
pose proof(join_reservations en bs tx msg fence first O X Rm
(preserve_reservations_frame s en _ _ _ _ _ Entry X Old))as Joined.
exists Both;split;[|intros;now right].
refine(owning_state_frame fin t bs tx msg fence first Both Exit _).
refine(proj1(resident_warm_owned en fin bs tx msg fence first r hp ca (n2w 1) rv Both _ _ _
Me Joined (or_introl SlotE) Re H Query Tab Key V SetCall)).
- left;left;left;left;split;reflexivity.
- left;left;right;split;reflexivity.
- left;right;split;reflexivity. }
split;[exact Names|split;[exact(created_key_regions s t bs tx msg fence first ca Pass Created)|]].
split;[|exact Pass].
destruct(Pass O(proj1 I))as(Y & Rt & Inc).
refine(lookup_indexes_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ Exit (conj _ (conj _ _))).
+ exact(runtime_subset fin bs tx msg fence first O Y
(owning_state_frame t fin bs tx msg fence first Y(eq_sym Exit)Rt)Inc).
+ exact(runtime_account_set_keeps_code_cache en fin bs pl rows n bo arr tx log builder msg fence first
(block_key_address bs) warm_fields (Build_record_table 152 20 24 4) (table_address r) ca (n2w 1) rv
Rm Cache (or_introl eq_refl) eq_refl SlotE Me Tab Key V SetCall).
+ exact(warm_set_keeps_read_indexes en fin bs pl rows n bo arr tx log builder msg fence first
(table_address r) ca (n2w 1) rv Rm Idx SlotE Me Tab Key V SetCall).
Qed.
End Qz2e6d.

Module Qz2e6e.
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
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qz1e46 Qzd65 Qz2ef Qz1c6 Qzd4 Qz3 Qz1 Qz1c1f Qzd7b Qzde Qzfc Qz1c2d Qz1bef Qz1c2b Qz1f22 Qz18 Qz3d2 Qz11fd Qz31e Qz54 Qz6f5 Qz1483 Qz679 Qzeff Qz11fb Qze97 Qz5 Qz1cf9 Qzc08 Qz1010 Qz6a5 Qz149 Qzd3 Qz159 Qzd60 Qze0c Qz4f.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

(* The CREATE prefix never truncates the warm table. Its setter can
   protect the stack using just the ordinary reusable row invariant. *)
Theorem warm_reusable_light {F}(s t o:state 64 F) ev rec r hp addr ret:
frame_record ev ->w2n rec+104<=w2n ev ->w2n heap_limit<=w2n rec ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->gas_cell s ev 168=Word(table_address r) ->
reusable_instance_ready s hp r ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->has_word s(strlit "addr")addr ->
qbb o ev rec s ->evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->qbb o ev rec t.
Proof.
intros Fr Gap HL M Ev S168 Row Hp Lim Addr(Bs & Ps) Run.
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
pose proof(reusable_set_high en fin hp r addr(n2w 1)rv(reusable_ready_frame s en hp r eq_refl Row)Hp Lim Men eq_refl eq_refl eq_refl SetCall)as High.
pose proof(htab_set_frame_keys en fin _(proj1 Men)SetCall)as G.
assert(FrT:state_frame t=state_frame fin)by(now rewrite EndFrame,Inner).
destruct(high_keys_banks o s fin ev rec Fr Gap G(fun a A=>High a ltac:(lia))Bs Ps)as(Bf & Pf).
exact(qbb_frame o fin t ev rec FrT(conj Bf Pf)).
Qed.

Definition creation_warm_row (s:S) ev:=exists hp r,
gas_cell s ev 168=Word(table_address r) /\ reusable_instance_ready s hp r /\
heap_ptr_at s hp /\ w2n hp<=w2n heap_limit.

Lemma creation_runtime_row (s:S) ev bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
gas_cell s ev 168=gas_cell s msg 152 ->creation_warm_row s ev.
Proof.
intros(hp & old & fresh & warm & Hp & _ & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & Warm & Group & _) Link.
destruct(row_binding_member s msg message_access_rows warm (Build_record_table 152 20 24 4)
Warm (or_introl eq_refl))as(pre & r & post & -> & (_ & Cell) & _).
exists hp,r;split;[rewrite Link;exact Cell|].
split;[|exact(conj Hp Lim)].
refine (proj1(proj1 Group r _));apply in_or_app;right;apply in_or_app;right;now left.
Qed.

Definition after_create_warm:=match before_mark gc_m2 gc_rest1 with Seq _ b=>b|_=>panLang.Skip end.

Lemma creation_warm_invocation (s o:S) ev rec site args:
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->creation_warm_row s ev ->
calls_here site(strlit "warm_address")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s(qbb o ev rec)site(strlit "warm_address")args.
Proof.
intros M Fe Gap (hp & row & Cell & Ready & Hp & Lim) Here x p ls rt r z Route Ix Enter Body Fl.
change(lreach (Seq(panLang.Call(Some(None,None))(strlit "warm_address")
[Var Local(strlit "contract_address")])after_create_warm)s site x)in Route.
assert(E:x=s).
{ destruct(lreach_seq_inv _ _ _ _ _ Route)as[[_ E]|[L|(u & _ & L)]];[exact E| |].
- destruct(lreach_call_inv _ _ _ _ _ _ L)as[[_ E]|(dst & tag & key & h & body & ls' & rt' & exn & u & sh & Eq & _)];[exact E|discriminate Eq].
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
subst x.
destruct Enter as(vs & _ & Look & _).
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & _ & Addr & ->).
set(en:=set_locals ls(dec_clock s))in *.
pose proof(proj1(proj1 Ix))as Ex.
destruct(executing_scratch_ptr s ev rec Ex)as(sp & _ & Low & High).
assert(HL:w2n heap_limit<=w2n rec)by(change(w2n heap_limit)with scratchStart;lia).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(warm_reusable_light en z o ev rec row hp addr rv Fe Gap HL M (proj1(proj1 Ex)) Cell
(reusable_ready_frame s en hp row eq_refl Ready) Hp Lim Addr (qbb_data o s en ev rec eq_refl Ix) Body).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(warm_address_no_evm en z ex(proj1 M)Body).
Qed.
End Qz2e6e.

Module Qz2e6f.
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
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qz2ef Qz23f9 Qz229a Qz182f Qzd4 Qz3 Qz1 Qz1c1f Qz2e6b Qz2500 Qz2e6d Qz2e6e Qz16fc Qz44f Qzd7b Qzde Qzfc Qz8b1 Qz12bc Qz24eb Qz1f22 Qz18 Qz2ac Qz24f9 Qz3d2 Qz11fd Qz81 Qz54 Qz6f5 Qz11fb Qz5 Qz1010 Qz8f2.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate guest_table guestAst.

Import Qzdf7 Qz22eb.
Definition creation_read_entry (s:S) ev:=exists bs pl rows n bo arr tx log builder msg fence first ca,
frame_record ev /\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\
gas_cell s ev 168=gas_cell s msg 152 /\linked_slot s msg 152 /\
has_word s(strlit "contract_address")ca /\created_key s bs tx msg fence first ca /\
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first /\w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\
exists sp sender,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\scratchStart<=w2n sp /\
has_word s(strlit "sender_address")sender /\readable_key bs tx msg fence first s sender.

Definition warmed_address (t:S):=exists bs pl rows n bo arr tx log builder msg fence first ca,
w2n sponge_frontier<=w2n bs /\lookup_indexes t bs pl rows n bo arr tx log builder msg fence first /\
created_key t bs tx msg fence first ca /\has_word t(strlit "contract_address")ca /\
w2n bs<=w2n(block_key_address bs) /\exists ev,frame_record ev /\active_child t ev.

Lemma warmed_post (s t:S) ev:mapped s ->creation_read_entry s ev ->
evaluate(warm_call,s)=(None,t) ->warmed_address t.
Proof.
intros M (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca &
Fr & Ev & Link & Tr & K & Key & I & Floor & Order & _) Run.
destruct(creation_warm_lookup s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Key I Run)
as(Names & KeyT & It & _).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
refine(conj Floor(conj It(conj KeyT(conj _(conj _ _)))));[unfold has_word;rewrite Names;exact K|pose proof(proj1 Order);lia|].
exists ev;split;[exact Fr|].
destruct(creation_setter_view s t ev (load_table(memory s)ev 168) ca M K Ev
(conj(scalar_frame_access s ev 168 M Fr ltac:(lia) eq_refl)(load_cell_word s ev 168)) Run)
as(en & fin & rv & Entry & Exit & _ & _ & _ & _ & Call).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
unfold active_child;rewrite(f_equal globals Exit:globals t=globals fin),
(htab_set_frame_keys en fin _ (proj1 Me) Call _ (or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
Qed.

Lemma warmed_entry (s:S) f p ls rt expected:
mapped s ->warmed_address s ->
FLOOKUP guest_table f=Some([(strlit "addr",One)],(expected,One)) ->
Qz81.entry_call s f Qz23f9.warm_args p ls rt ->
owned_creation_address(set_locals ls(dec_clock s)).
Proof.
intros M (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca &
Floor & Ix & Created & K & _) Fn (vs & Args & Look & _).
rewrite(proj1 M)in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & _).
cbn[Qz23f9.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock s)).
destruct(created_key_keep s en bs tx msg fence first ca(preserve_reservations_frame s en _ _ _ _ _ eq_refl)Created)
as(Al & _ & X & R & Own).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,X.
exact(conj Floor(conj(lookup_indexes_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(conj R(conj Own(conj Al Addr))))).
Qed.

Definition after_alive_cut:=match after_create_warm with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.

Lemma creation_alive_seed (s:S) ev:
mapped s ->creation_read_entry s ev ->
direct_seed (before_mark gc_m2 gc_rest1) s(strlit "is_account_alive") readable_rt.
Proof.
intros M Seed site args x p ls rt Here Route Enter.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Route))as Mx.
change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(u & Warm & L)]].
- contradiction.
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")Qz23f9.warm_args after_alive_cut)u site x)in L.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b & l & ty & val & z & _ & _ & _ & _ & Rest)].
+ pose proof(proj2 Here)as Eq;subst args.
apply deploy_readable;apply owned_deploy_seed.
exact(warmed_entry u (strlit "is_account_alive") p ls rt (function_body guestFn_is_account_alive) Mx (warmed_post s u ev M Seed Warm)
ltac:(vm_compute;reflexivity) Enter).
+ exfalso;exact(no_call_reach _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)).
Qed.
End Qz2e6f.

Module Qz2e70.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import Qz8f2 Qz3 Qz5 Qz18 Qzde Qze97 Qz63 Qz4f Qz456 Qz2df.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import Qz206d Qz1bef Qz1c2d Qz1c23 Qz2b5 Qz491 Qz12c2 Qz1cf9 Qz458 Qz32d.

Import SourceSemantics.
Import Qz24ea Qz1c2b Qz1f22 Qz1e Qz5d5 Qz44f Qz129a Qzdf7 Qz1 Qz23 Qz2ac Qze3 Qz81 Qz1cfc Qz54 Qzf19 Qz1c5b Qz186f Qz221a Qz173 Qz1d01 Qz906 Qz12de.


Import Qzf6f Qz1f21 Qzf0c Qz6f5 Qz4a Qzd7b Qzd4 Qz1cfb Qz16fc Qzc08 Qz1345 Qz1848 Qz12bc.

Lemma setup_linked_rows {F}(s:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first:
message_setup_state s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
linked_slot s msg 152 /\linked_slot s msg 160.
Proof.
intros(_ & _ & _ & (L & H) & a & b & RM & (floor & Rows) & _).
split;intros hp Ptr;
destruct(rebase_child_rows_to_runtime s bs tx hp msg fence first _ ev floor a b RM Ptr Rows L H)
as(A & B & _ & _ & Ra & Rb & _).
- exists a;split;[rewrite A,L;apply load_cell_word|exact Ra].
- exists b;split;[rewrite B,H;apply load_cell_word|exact Rb].
Qed.

Lemma setup_frame_above {F}(s t:state 64 F) ev rec bs pl rows n bo arr tx log builder msg fence first:
frame_record ev ->w2n rec<=w2n ev ->
message_setup_state s ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
guest_arenas t ->
(forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->
(forall off,off=152 \/off=160 ->gas_cell t msg off=gas_cell s msg off) ->
runtime_message_tables t bs pl rows n bo arr tx log builder msg fence first ->
warm_link_at t msg 152 ->warm_link_at t msg 160 ->
message_setup_state t ev rec ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fe Gap (_ & (fp & sp & Fp & Sp & Bound) & St & (L & H) & _) Arena Keys Hi Slots RM W1 W2.
assert(Links:child_message_links t ev msg).
{ pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof.
unfold child_message_links,load_table in *;unfold gas_cell in Slots.
split;rewrite Hi by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia);
rewrite Slots by auto;assumption. }
split;[exact Arena|split].
- exists fp,sp;rewrite !Keys by(cbn;tauto);auto.
- exact(conj(startup_stack_above s t ev rec (w2n rec) Fe Gap Keys Hi St)
(conj Links(warm_links_root_memory t ev bs pl rows n bo arr tx log builder msg fence first RM Fe Links W1 W2))).
Qed.
End Qz2e70.

Module Qz2e71.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import Qz8f2 Qz3 Qz5 Qz18 Qzde Qze97 Qz63 Qz4f Qz456 Qz2df.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import Qz206d Qz1bef Qz1c2d Qz1c23 Qz2b5 Qz491 Qz12c2 Qz1cf9 Qz458 Qz32d.

Import SourceSemantics.
Import Qz24ea Qz1c2b Qz1f22 Qz1e Qz5d5 Qz44f Qz129a Qzdf7 Qz1 Qz23 Qz2ac Qze3 Qz81 Qz1cfc Qz54 Qzf19 Qz1c5b Qz186f Qz221a Qz173 Qz1d01 Qz906 Qz12de.


Import Qzf6f Qz1f21 Qzf0c Qz6f5 Qz4a Qzd7b Qzd4 Qz1cfb Qz16fc Qzc08 Qz1345 Qz1848 Qz12bc.


Import Qz2e70 Qz12c9 Qz1cbd Qz128a Qz12b7.

Local Abbreviation gc:=(function_body guestFn_get_code).

Theorem inner_code_setup input ctxt s0 k(en z:state 64 HostMemory.HostMemory) ev rec ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start gc en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(gc,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
frame_record ev ->w2n rec<=w2n ev ->storage_key_order bs tx ->
message_setup_state en ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord(block_key_address bs)) ->
message_setup_state z ev rec ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Run Low Fe Gap (Lo & Hi) Live (RM & Cache & Ix) Sk.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Men.
pose proof Live as(Arena & (fp & sp & Fp & Sp & _ & SpRec) & _ & Links & a & b & _ & (floor & Rows) & _).
pose proof Arena as(hp & f & top & (_ & _ & Top) & _ & _ & Bot & Bound & _).
rewrite Sp in Top;injection Top as <-.
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory en addr).
{ intros q H;apply(runtime_get_code_high en z bs pl rows n bo arr tx log builder msg fence first ret RM Lo Hi Men Sk Run).
change(scratchStart<=w2n q);lia. }
assert(Slots:forall off,off=152 \/off=160 ->gas_cell z msg off=gas_cell en msg off).
{ pose proof RM as(h & old & fresh & warm & _ & _ & Limit & _ & _ & Fence & End & First & _).
intros off I;unfold gas_cell;apply(runtime_get_code_fenced en z bs pl rows n bo arr tx log builder msg fence first ret RM Lo Hi Men Sk Run);
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;change(w2n heap_limit)with 2952790016 in Limit;lia);lia. }
destruct(runtime_code_child_rows en z bs pl rows n bo arr tx log builder msg fence first ret floor ev a b
Men RM Sk Lo Hi Fe Rows Links Run)as(next & A & B & _ & _ & Ra & Rb & _).
pose proof(proj1(runtime_get_code_tables en z bs pl rows n bo arr tx log builder msg fence first ret RM Cache Lo Hi Men Sk Run))as Rz.
refine(setup_frame_above en z ev rec bs pl rows n bo arr tx log builder msg fence first Fe Gap Live
(arenas_after input ctxt s0 k lower en z gc _ D U P At gc_safe gc_complete Run Logic.I Low Arena)
(code_read_frame_keys en z _ (proj1 Men)Run) High Slots Rz _ _).
pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof.
- exists next,a;split;[|exact Ra].
rewrite Slots by auto;rewrite A,load_cell_word,<- (proj1 Links);unfold load_table;rewrite High by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity.
- pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof.
exists next,b;split;[|exact Rb].
rewrite Slots by auto;rewrite B,load_cell_word,<- (proj2 Links);unfold load_table;rewrite High by(rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity.
Qed.
End Qz2e71.

Module Qz2e72.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import Qz8f2 Qz3 Qz5 Qz18 Qzde Qze97 Qz63 Qz4f Qz456 Qz2df.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import Qz206d Qz1bef Qz1c2d Qz1c23 Qz2b5 Qz491 Qz12c2 Qz1cf9 Qz458 Qz32d.

Import SourceSemantics.
Import Qz24ea Qz1c2b Qz1f22 Qz1e Qz5d5 Qz44f Qz129a Qzdf7 Qz1 Qz23 Qz2ac Qze3 Qz81 Qz1cfc Qz54 Qzf19 Qz1c5b Qz186f Qz221a Qz173 Qz1d01 Qz906 Qz12de.


Import Qzf6f Qz1f21 Qzf0c Qz6f5 Qz4a Qzd7b Qzd4 Qz1cfb Qz16fc Qzc08 Qz1345 Qz1848 Qz12bc.


Import Qz2e70 Qz27c4 Qz1c5a Qz27ae Qz159.
Local Abbreviation ga:=(function_body guestFn_get_account).

Theorem inner_account_setup input ctxt s0 k(en z:state 64 HostMemory.HostMemory) ev rec ret lower bs pl rows n bo arr tx log builder msg fence first key:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start ga en ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
evaluate(ga,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
frame_record ev ->w2n rec<=w2n ev ->w2n sponge_frontier<=w2n bs ->
message_setup_state en ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
has_word en(strlit "addr")key ->w2n heap_limit<=w2n key ->w2n key+20<=dimword 64 ->
message_setup_state z ev rec ev bs pl rows n bo arr tx log builder msg fence first /\
lookup_indexes z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Run Low Fe Gap Floor Live (RM & Cache & Ix) Ka HighKey Fit.
pose proof Live as(Arena & (fp & sp & Fp & Sp & _ & SpRec) & _).
pose proof Arena as(hp & f & top & (_ & _ & Top) & _ & _ & Lo & Bound & _).
rewrite Sp in Top;injection Top as <-.
assert(SpLo:scratchStart<=w2n sp)by lia.
pose proof(key_facts_of_lookup en bs tx key Ix (or_introl(conj HighKey Fit)))as(Kp & _).
assert(C0:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Men.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory en a)
by(intros a A;exact(get_account_high_k input ctxt s0 k en z ret a sp lower bs pl rows n bo arr tx log builder msg fence first D At RM key Kp Ka Sp ltac:(lia) ltac:(lia) U P Run Low)).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+ exact(get_account_frame_keys en z _ (proj1 Men) Run _ (or_introl eq_refl)).
+ exact(get_account_frame_keys en z _ (proj1 Men) Run _ (or_intror(or_introl eq_refl))).
+ exact(get_account_frame_keys en z _ (proj1 Men) Run _ (or_intror(or_intror(or_introl eq_refl)))).
+ exact(get_account_frame_keys en z _ (proj1 Men) Run _ (or_intror(or_intror(or_intror eq_refl)))).
+ pose proof(get_account_returns_scratch en z sp ret Men Sp Run)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }

assert(Pin:pinned_reads en en bs tx msg).
{ split;[exact(conj Cache(conj Ix(setup_linked_rows en ev rec bs pl rows n bo arr tx log builder msg fence first Live)))|auto]. }
destruct(getter_pinned_reads en input ctxt s0 k en z key lower bs pl rows n bo arr tx log builder msg fence first ret
D At U P RM Ka (or_introl(or_intror(conj HighKey Fit))) Floor Run Low Pin)as(Rz & (Cz & Iz & A & B) & Slots).
split;[|exact(conj Rz(conj Cz Iz))].
refine(setup_frame_above en z ev rec bs pl rows n bo arr tx log builder msg fence first Fe Gap Live
(arenas_after input ctxt s0 k lower en z ga _ D U P At ga_safe ga_complete Run Logic.I Low Arena)
Gk High Slots Rz _ _).
all:destruct Rz as(h & old & fresh & warm & Ptr & _);exists h;auto.
Qed.
End Qz2e72.

Module Qz2e73.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import Qz8f2 Qz3 Qz5 Qz18 Qzde Qze97 Qz63 Qz4f Qz456 Qz2df.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Import Qz206d Qz1bef Qz1c2d Qz1c23 Qz2b5 Qz491 Qz12c2 Qz1cf9 Qz458 Qz32d.

Import SourceSemantics.
Import Qz24ea Qz1c2b Qz1f22 Qz1e Qz5d5 Qz44f Qz129a Qzdf7 Qz1 Qz12bc Qz23 Qz2ac Qze3 Qz81 Qz1cfc Qz54 Qzf19 Qz1c5b Qz186f Qz221a Qz173 Qz1d01 Qz906 Qz12de.


Import Qz2e71 Qz2e72 Qz24eb Qzf6f Qz55.
Theorem inner_ext_setup input ctxt s0 k ex ef v lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qz8b7.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1e.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
frame_record ev ->w2n rec<=w2n ev ->message_setup_state ex ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
lookup_indexes ex bs pl rows n bo arr tx log builder msg fence first ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->w2n heap_limit<=w2n target ->w2n target+20<=dimword 64 ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
message_setup_state ef ev rec ev bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Time Sponge Fe Gap Ix Ready Order Addr High Fit Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,function_body guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q & Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(dec_step _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd & ls & rt & r0 & z & Entry & In & Body & Fl0 & Cases).
destruct Cases as[(v1 & -> & Next & last1 & Tail & Ft1)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.

let T:=constr:(fun u:state 64 HostMemory.HostMemory=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first)in
assert(Same:forall x y,state_frame y=state_frame x -> T x -> T y)
by(intros x y E;exact(message_setup_same x y ev rec ev bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals _) E)(f_equal (@memaddrs _ _) E)(f_equal (@be _ _) E))).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
destruct(inner_account_setup input ctxt s0 k en z ev rec v1 lower bs pl rows n bo arr tx log builder msg fence first target
D (Qze3.reached_trans _ _ _ _ _ _ At In) U P Body ltac:(lia) Fe Gap Sponge (Same ex en eq_refl Ix)
(lookup_indexes_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ready) eq_refl High Fit)as(Iz & Rz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Same last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:function_body guestFn_ext_code_of=function_body guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2 & ->).
destruct(dec_step _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2 & ls2 & rt2 & r02 & z2 & Entry2 & In2 & Body2 & Fl2 & Cases2).
destruct Cases2 as[(v2 & -> & Next2 & last2 & Tail2 & Ft2)|(tag & ex' & E0 & E1 & _)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2 & A2 & L2 & _).
assert(Fn2:exists ps,FLOOKUP guest_table(strlit "get_code")=Some(ps,(function_body guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps & Fn2).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in * end.
assert(Me2:mapped en2)by exact M1.

pose proof(lookup_indexes_frame z en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rz)as Ready2.
pose proof(proj1 Ready2)as RM2.
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.


pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In2 Run0 Body2)as Tz2.
pose proof(inner_code_setup input ctxt s0 k en2 z2 ev rec v2 lower bs pl rows n bo arr tx log builder msg fence first
D (Qze3.reached_trans _ _ _ _ _ _ At In2) U P Body2 ltac:(lia) Fe Gap Order (Same z en2 eq_refl Iz) Ready2 Sk)as Iz2.
apply(Same last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
exact(Same u2 last2 (direct_return_frame _ _ _ _ Tail2)(Same z2 u2 eq_refl Iz2)).
Qed.
End Qz2e73.

Module Qz2e74.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235c Qz2238 Qzf97 Qz8b7 Qz3 Qz1 Qzf94 Qzf93 Qzf90 Qz150 Qz318 Qzde Qz12fd Qz12bc Qz12e9 Qz44a Qz4f9 Qz12de Qz18 Qz12fe Qzf8b Qzf92 Qzf96 Qz1cc7 Qz12e7 Qz31e Qz81 Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz235d Qz679 Qz2ac Qze3 Qze1 Qz872 Qzf8c Qz54 Qz55 Qz24e9 Qz24e8 Qz173 Qzf6f Qzf73 Qz1c63 Qz235b.




Example price_setup_route op:(op=244 \/op=250) ->
route_to price_site price_leaf price_leaf_safe(setup_prefix op)=Some(actual_price op).
Proof. intros[->| ->];reflexivity. Qed.
End Qz2e74.

Module Qz2e75.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz3 Qzf94 Qz318 Qz18 Qz2071 Qz31e Qz81 Qz1cc Qz5 Qzf73 Qz2072 Qz2070.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.

Import Qz2ac Qz1 Qzf97 ReachKey Qzf8a Qz872 Qzf6f Qzf8c Qz206f Qz1f22 Qz55 Qz54 Qzde Qz4f Qze3 Qze1.

Import Qz1c63 Qz4f5 Qzf75 Qzf71 Qzf6e Qz2c8.
Definition early_allow f:=bool_decide(strlit "charge_gas"=f) ||bool_decide(strlit "extend_memory_cost2"=f) ||arithmetic_reader 12 f.
Definition warm_prefix_allow f:=early_allow f ||bool_decide(f=strlit "calculate_delegation_cost").

Example early_warm_check op:(op=244 \/op=250) ->
rrk_check wcall wcx (wlf op) warm_prefix_allow (masked_operand_name op)(setup_prefix op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.


Example early_price_check op:(op=244 \/op=250) ->
rrk_check Qz1c63.price_site Qz1c63.price_descendants (wlf op) warm_prefix_allow (masked_operand_name op)(setup_prefix op)=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.

Theorem early_invocation {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in

forall site f args,early_allow f=true ->calls_here site f args ->returned_invocation(setup_prefix op)s P site f args.
Proof.
intros M Fr Root Sep P site f args Check Here;unfold early_allow in Check;apply orb_true_iff in Check as[Effect|Pure].
+ apply orb_true_iff in Effect as[X|X];apply bool_decide_spec in X;intros x b ls rt rv t At Px Enter Run;
eapply(gas_setup_invocation op s ev rec root bs pl rows n bo arr tx log builder msg fence first site f args M Fr Root Sep ltac:(intuition congruence) x b ls rt (Some(panSem.Return rv)) t At Px Enter Run Logic.I);intuition congruence.
+ intros x p ls rt rv t At Px Enter Run;destruct Enter as(vs & A & Look & _);pose proof(path_code _ _ (proj1 M) _ _ At)as C;rewrite C in Look.
pose proof(arithmetic_reader_sound 12 f Pure vs p ls rt Look (set_locals ls(dec_clock x)) t _ C Run)as E.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _);exact(message_setup_same x t ev rec root bs pl rows n bo arr tx log builder msg fence first E D B Px).
Qed.

Theorem early_at_marker {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->mapped s ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in

(forall site args,calls_here site(strlit "calculate_delegation_cost")args ->
operand_invocation(setup_prefix op)s P(masked_operand_name op)(ev+n2w 240)%w site(strlit "calculate_delegation_cost")args) ->
P s ->has_word s(masked_operand_name op)(ev+n2w 240)%w ->
forall mark allow,forallb(excluded_entry mark allow)(functions guestAst)=true ->
rrk_check mark allow(wlf op)warm_prefix_allow(masked_operand_name op)(setup_prefix op)=true ->
forall site t,reached(setup_prefix op)s site t ->mark site=true ->P t /\has_word t(masked_operand_name op)(ev+n2w 240)%w.
Proof.
intros Op M Fr Root Geo P CD Ps Key mark allow Closed Check site t R Mk.
assert(Tr:forall x y:state 64 F,state_frame y=state_frame x ->P x ->P y).
{ intros x y E;apply(message_setup_same x y ev rec root bs pl rows n bo arr tx log builder msg fence first);
[exact(f_equal(@memory_globals _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(early_invocation op s ev rec root bs pl rows n bo arr tx log builder msg fence first M Fr Root Geo)as Call.
assert(Leaves:forall q,wlf op q=true ->forall x y,reached(setup_prefix op)s q x ->P x ->has_word x(masked_operand_name op)(ev+n2w 240)%w ->
evaluate(q,x)=(None,y) ->P y).
{ intros q L x y Rq Px Kx E;unfold wlf in L;apply orb_true_iff in L as[L|L].
- exact(ordinary_setup_leaf op s ev rec root bs pl rows n bo arr tx log builder msg fence first q M Fr Root Geo L x y Rq Px E).
- apply wmark_shape in L;subst q.
exact(original_warm_returns x y _ ev rec root bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M Rq)Fr Root Px Kx E). }
assert(Calls:forall site' f args,warm_prefix_allow f=true ->calls_here site' f args ->
operand_invocation(setup_prefix op)s P(masked_operand_name op)(ev+n2w 240)%w site' f args).
{ intros site' f args A Here;unfold warm_prefix_allow in A;apply orb_true_iff in A as[A|A].
- intros x b ls' rt' rv y Rx Px _ En E;exact(Call site' f args A Here x b ls' rt' rv y Rx Px En E).
- apply bool_decide_spec in A;subst f;exact(CD site' args Here). }
destruct(rrk_sound mark allow(wlf op)warm_prefix_allow(masked_operand_name op)(setup_prefix op)s P(ev+n2w 240)%w
Tr Leaves Calls Closed(setup_prefix op)Check s site t(proj1 M)(reached_root _ _)Ps Key R Mk)as(Pt & Kt).
exact(conj Pt Kt).
Qed.
End Qz2e75.

Module Qz2e76.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235c Qz2238 Qzf97 Qz8b7 Qz3 Qz1 Qzf94 Qzf93 Qzf90 Qz150 Qz318 Qzde Qz12fd Qz12bc Qz12e9 Qz44a Qz4f9 Qz12de Qz18 Qz12fe Qzf8b Qzf92 Qzf96 Qz1cc7 Qz12e7 Qz31e Qz81 Qz5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz235d Qz679 Qz2ac Qze3 Qze1 Qz872 Qzf8c Qz54 Qz55 Qz24e9 Qz24e8 Qz173 Qzf6f Qzf73 Qz1c63 Qz235b.


Import Qz23 Qz4f Qz24eb Qz5d5 Qz44f Qzdf7 Qz12e1 Qz1e Qz186f.
Import SourceSemantics Parameters.
Import extra.


Import Qze97 Qz24ee Qz24ef.


Import Qz24f0 Qz4a Qz1f22 Qz31b.

Import Qzf95 Qz2e75 Qzf8a.
(* Only the read inside the cost computation can precede the second warm. *)
Definition inner_read_setup {F} main(start:state 64 F)(P:state 64 F->Prop):=
forall site x args ls rt,reached main start site x ->calls_here site(strlit "calculate_delegation_cost")args ->
Qz81.entry_call x(strlit "calculate_delegation_cost")args cost_program ls rt ->
let en:=set_locals ls(dec_clock x)in P en ->
forall pc l sh v y,Qz81.entry_call en(strlit "ext_code_of")[Var Local(strlit "addr")]pc l sh ->
evaluate(pc,set_locals l(dec_clock en))=(Some(panSem.Return v),y) ->P y.

Lemma early_cost {F} op(s:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first:
mapped s ->frame_record ev ->frame_record root ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (setup_prefix op)s P ->
forall site args,calls_here site(strlit "calculate_delegation_cost")args ->
operand_invocation(setup_prefix op)s P(masked_operand_name op)(ev+n2w 240)%w site(strlit "calculate_delegation_cost")args.
Proof.
intros M Ev Root P Code site args Here x p ls rt rv t R Px _ Entry Run.
pose proof(path_mapped _ _ _ _ M R)as Mx.
set(en:=set_locals ls(dec_clock x))in *.
assert(Pen:P en)by(exact(message_setup_same x en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Px)).
pose proof Entry as(vs & _ & L & _).
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fd L)as ->.
apply(delegation_from_code en t ev rec root bs pl rows n bo arr tx log builder msg fence first rv Mx Ev Root Pen Run).
exact(Code site x args ls rt R Here Entry Pen).
Qed.

Lemma early_priced_word op main(start s x:S)name ev rec root bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->
mapped start ->frame_record ev ->frame_record root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>message_setup_state u ev rec root bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup main start P ->
reached main start(price_and_warm name(lookup_tail op))s ->P s ->
reached(price_and_warm name(lookup_tail op))s delegated_warm x ->
exists key,has_word x(strlit "code_address")key.
Proof.
intros Op M Fr Root Geo P Code At Live R.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & u & Edge & Tail)];[discriminate Bad|].
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold price_and_warm in Edge;inversion Edge;subst;
match goal with E:Qz81.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
pose proof Enter as(vs & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;
set(en:=set_locals ls(dec_clock s))in *.
- destruct(only_binding _ _ _ _ (proj1(binding_checks op Op)) (Ms:mapped en) Tail eq_refl)as(Bad & _);discriminate Bad.
- match goal with R:evaluate(cost_program,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,state_frame y=state_frame x ->P x ->P y).
{ intros x0 y E;apply(message_setup_same x0 y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal (@memory_globals _) E)|exact(f_equal (@memaddrs _ _) E)|exact(f_equal (@be _ _) E)]. }
pose proof(Code _ s _ ls _ At (conj eq_refl eq_refl) Enter (Same s en eq_refl Live))as Inner.

match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?z)=>
pose proof(delegation_returns_placed_address en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Root (Same s en eq_refl Live)Call Inner)as Placed;
lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in * end;
refine(delegated_binding_word op mid x rv ev Op (mapped_preserved _ _ _ _ Call Ms)(priced_address_data z mid ev rv eq_refl Placed) _ Tail)
end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Lemma early_pricing_sites input ctxt s0 k lower op z (s x:S) ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(op=244 \/op=250) ->mapped s ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
P s ->lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
has_word s(masked_operand_name op)(ev+n2w 240)%w ->
inner_read_setup (setup_prefix op)z P ->
reached(setup_prefix op)z(actual_price op)s ->
(forall ls rt,Qz81.entry_call s(strlit "calculate_delegation_cost")[Var Local(masked_operand_name op)]cost_program ls rt ->
reached Qz1e.entry_call start cost_program(set_locals ls(dec_clock s))) ->
reached(actual_price op)s site x ->lower<=clock x ->
calls_here site(strlit "ext_code_of")args ->Qz81.entry_call x(strlit "ext_code_of")args p ls0 rt0 ->
fixed_read_seed(set_locals ls0(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start U Saved Op Ms Fr Floor Order P Live Ix Orig Code At Real R Low Here Ex.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
set(orig:=(ev+n2w 240)%w)in *.
assert(Range:w2n heap_limit<=w2n orig /\w2n orig+20<=dimword 64).
{ pose proof Fr as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(reach_first _ _ _ _ R)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold actual_price,price_and_warm in Edge;inversion Edge;subst;
match goal with E:Qz81.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
pose proof Enter as(vs & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;
set(en:=set_locals ls(dec_clock s))in *;

assert(Aen:has_word en(strlit "addr")orig)by(
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as <-;
unfold lookup_code in Lookup;rewrite(proj1 Ms),Fd in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as Ls _;subst ls|discriminate Lookup];reflexivity);
pose proof(lookup_indexes_data s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
- destruct(only_binding _ _ _ _ (proj1(binding_checks op Op)) (Ms:mapped en) Tail Mark)as(-> & ->).
destruct Here as(_ & <-).
exact(fixed_read_seed_var en bs pl rows n bo arr tx log builder msg fence first _ orig p ls0 rt0 Ms Floor Order Ien Aen(or_introl Range)Ex).
- match goal with R:evaluate(cost_program,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,state_frame y=state_frame x ->P x ->P y).
{ intros x0 y E;apply(message_setup_same x0 y ev rec ev bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal (@memory_globals _) E)|exact(f_equal (@memaddrs _ _) E)|exact(f_equal (@be _ _) E)]. }
pose proof(Code _ s _ ls _ At (conj eq_refl eq_refl) Enter (Same s en eq_refl Live))as Inner.


pose proof(path_clock_bound _ _ _ _ Tail)as Time.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?y)=>
change(clock x<=clock y)in Time;
pose proof(delegation_returns_placed_address en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr (Same s en eq_refl Live)Call Inner)as Placed;
pose proof(delegation_from_code en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr (Same s en eq_refl Live)Call Inner)as Py;
destruct(local_price_indexes input ctxt s0 k en y lower orig rv bs pl rows n bo arr tx log builder msg fence first
D (Real _ _ Enter) U Saved ltac:(lia) Floor Ien Order Aen (proj1 Range)(proj2 Range) Call)as(Iy & Ky);
lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in * end;
refine(fixed_light_after_price op mid x rv ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0
Op (mapped_preserved _ _ _ _ Call Ms) Fr Floor Order (Same y mid eq_refl Py)
(lookup_indexes_data y mid _ _ _ _ _ _ _ _ _ _ _ _ Iy eq_refl eq_refl eq_refl)
(priced_address_data y mid ev rv eq_refl Placed)(priced_lookup_key_data y mid _ _ _ Ky eq_refl eq_refl eq_refl)
_ Tail Here Ex)
end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz2e76.

Module Qz2e77.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235c Qz2238 Qzf97 Qz8b7 Qz3 Qz1 Qzf94 Qzf93 Qzf90 Qz150 Qz318 Qzde Qz12fd Qz12bc Qz12e9 Qz44a Qz4f9 Qz12de Qz18 Qz12fe Qzf8b Qzf92 Qzf96 Qz1cc7 Qz12e7 Qz31e Qz81 Qz5.
Import Qz2e73.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz235d Qz679 Qz2ac Qze3 Qze1 Qz872 Qzf8c Qz54 Qz55 Qz24e9 Qz24e8 Qz173 Qzf6f Qzf73 Qz1c63 Qz235b.


Import Qz23 Qz4f Qz24eb Qz5d5 Qz44f Qzdf7 Qz12e1 Qz1e Qz186f.
Import SourceSemantics Parameters.
Import extra.


Import Qze97 Qz24ee Qz24ef.


Import Qz24f0 Qz4a Qz31b.

Import Qz24f1 Qz2072 Qz1cc Qz2073 Qz12fd Qz1197.

Import Qz24f2 Qz1bee Qz479 Qz1a9 Qz207b Qz188a Qz63 Qzf0c Qz1345 Qz2c8 Qz186f.


Import Qz2e74 Qz24f3 Qz2e76 Qz2e75 Qz2237 Qz2071 Qz2070 Qz206f Qz1f22 ReachKey Qzf8a.
Import Qz2386 Qz223b Qz1b56 Qz480.
Example paid_shapes op:(op=241 \/op=242) ->
forallb(excluded_entry(wrong_price op)outside_price)(functions guestAst)=true /\
excludes_site(wrong_price op)outside_price(funds_setup op)=true.
Proof. intros[->| ->];split;vm_compute;reflexivity. Qed.

Lemma paid_dispatch_read input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
(op=241 \/op=242) ->opcode_decl op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P site x args ls rt At Here Enter en Pen pc l sh v y Ex Body.
subst f0.

assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
destruct(paid_shapes op Op)as(Closed & Scan).
pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 M)Scan At)as No.
assert(Shape:price_site site=true /\args=[Var Local(masked_operand_name op)]).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[wrong_price]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No. }
destruct Shape as(Mark & ->).
destruct(paid_price_reached op e x _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J At Mark)as((_ & IxX & _) & Orig).
pose proof(path_mapped _ _ _ _ M At)as Mx.

destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Rd At Here)as(q & Rq & Hq).
pose proof(reached_child _ _ _ _ _ _ Rq(call_site_child x q _ _ _ ls rt Hq Enter))as Cost.
assert(Rx:reached frame_dispatch_call a pc(set_locals l(dec_clock en)))by(eapply reached_child;[exact Cost|eapply bound_run;exact Ex]).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Rx DRun Body)as T.
set(orig:=(ev+n2w 240)%w).
assert(Aen:has_word en(strlit "addr")orig).
{ destruct Enter as(vs & Args & Look & _).
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Mx),Fd in Look;destruct(_ && _)%bool in Look;[injection Look as Ls _;subst ls|discriminate Look].
reflexivity. }
assert(Range:w2n heap_limit<=w2n orig /\w2n orig+20<=dimword 64).
{ unfold orig.
pose proof Fe as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
pose proof Ex as(ws & Arg & Look & _).
assert(Fc:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx:code en=guest_table) Fc Look)as ->.
cbn[extra.OPT_MMAP eval]in Arg;rewrite Aen in Arg;injection Arg as <-.
unfold lookup_code in Look;rewrite(proj1 Mx:code en=guest_table),Fc in Look;destruct(_ && _)%bool in Look;[injection Look as Loc _|discriminate Look].
assert(Arg0:has_word(set_locals l(dec_clock en))(strlit "addr")orig)by(subst l;reflexivity).

set(inner:=set_locals l(dec_clock en))in *.
exact(inner_ext_setup input ctxt s0 k inner y v lower ev rec bs pl rows n bo arr tx log builder msg fence first orig D
(reached_trans _ _ _ _ _ _ Site Rx) U Saved ltac:(lia) Floor Fe ltac:(lia)
(message_setup_same en inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Pen)
(lookup_indexes_data x inner _ _ _ _ _ _ _ _ _ _ _ _ IxX eq_refl eq_refl eq_refl) Order Arg0 (proj1 Range)(proj2 Range) Body).
Qed.
End Qz2e77.

Module Qz2e78.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235c Qz2238 Qzf97 Qz8b7 Qz3 Qz1 Qzf94 Qzf93 Qzf90 Qz150 Qz318 Qzde Qz12fd Qz12bc Qz12e9 Qz44a Qz4f9 Qz12de Qz18 Qz12fe Qzf8b Qzf92 Qzf96 Qz1cc7 Qz12e7 Qz31e Qz81 Qz5.
Import Qz2e73.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz235d Qz679 Qz2ac Qze3 Qze1 Qz872 Qzf8c Qz54 Qz55 Qz24e9 Qz24e8 Qz173 Qzf6f Qzf73 Qz1c63 Qz235b.


Import Qz23 Qz4f Qz24eb Qz5d5 Qz44f Qzdf7 Qz12e1 Qz1e Qz186f.
Import SourceSemantics Parameters.
Import extra.


Import Qze97 Qz24ee Qz24ef.


Import Qz24f0 Qz4a Qz31b.

Import Qz24f1 Qz2072 Qz1cc Qz2073 Qz12fd Qz1197.

Import Qz24f2 Qz1bee Qz479 Qz1a9 Qz207b Qz188a Qz63 Qzf0c Qz1345 Qz2c8 Qz186f.


Import Qz2e74 Qz24f3 Qz2e76 Qz2e75 Qz2237 Qz2071 Qz2070 Qz206f Qz1f22 ReachKey Qzf8a.
Import Qz2386 Qz223b Qz1b56 Qz480.
Import Qzfc Qz2e77 Qz2385.

Definition exact_code_seed bs pl rows n bo arr tx log builder msg fence first(en:S):=
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first /\
exists key,has_word en(strlit "addr")key /\lookup_key en bs tx key.
Lemma exact_seed_var (x:S) bs pl rows n bo arr tx log builder msg fence first name key p ls rt:
mapped x ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first ->
has_word x name key ->lookup_key x bs tx key ->
Qz81.entry_call x(strlit "ext_code_of")[Var Local name]p ls rt ->
exact_code_seed bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
Proof.
intros M Floor Order Ix Word Key (vs & Args & Look & _).
assert(Fc:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite Word in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Fc in Look;destruct(_ && _)%bool in Look;[injection Look as _ Ls _;subst ls|discriminate Look].
match goal with |-exact_code_seed _ _ _ _ _ _ _ _ _ _ _ _ ?en =>
split;[exact(lookup_indexes_data x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)|];
exists key;exact(conj eq_refl (lookup_key_data x en _ _ _ Key eq_refl eq_refl eq_refl)) end.
Qed.
Lemma exact_after_price op (mid x:S) val ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=241 \/op=242) ->mapped mid ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
message_setup_state mid ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
lookup_indexes mid bs pl rows n bo arr tx log builder msg fence first ->
priced_address mid ev val ->priced_lookup_key mid bs tx val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached (after_price(paid_tail op)) mid site x ->calls_here site(strlit "ext_code_of")args ->
Qz81.entry_call x(strlit "ext_code_of")args p ls rt ->exact_code_seed bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
Proof.
intros Op M Fr Floor Order Live Ix Placed Pr Dl At Here En.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct(reach_first _ _ _ _ At)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in * end.
assert(Project:forall flag key fee,val=panSem.RStruct[ValWord(n2w flag);ValWord key;ValWord(n2w fee)] ->has_word g(strlit "code_address")key).
{ intros flag key fee R;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,R in H;injection H as <- end;apply bind_same. }
destruct(reach_first _ _ _ _ Tail)as[(<- & _)|(q & u & E & R)];[discriminate Mark|].
inversion E;subst.
- pose proof(excluded_reach _ _ ext_closed _ _ _ _ (proj1(M:mapped g)) gate_no_ext R)as No.
destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No.
- match goal with Run:evaluate(delegation_gate,g)=(None,u)|-_=>rename Run into Gate end.
pose proof(mapped_preserved _ _ _ _ Gate (M:mapped g))as Mu.
destruct(only_binding _ _ _ _ (proj1(proj2(paid_route op Op))) Mu R Mark)as(-> & ->).
destruct(priced_gate_lookup_indexes g u ev rec ev bs pl rows n bo arr tx log builder msg fence first val M Fr Fr (or_introl eq_refl)
(message_setup_same mid g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live)
(lookup_indexes_data mid g _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)
(priced_lookup_key_data mid g _ _ _ Pr eq_refl eq_refl eq_refl)(priced_address_data mid g _ _ eq_refl Placed) Dl (Project 1) Gate)
as(Iu & (flag & key & fee & Form & Ku) & Loc).
destruct(proj2(proj2(paid_route op Op)))as(rest & Eq);rewrite Eq in Here;destruct Here as(_ & <-).
refine(exact_seed_var u bs pl rows n bo arr tx log builder msg fence first _ key p ls rt Mu Floor Order Iu _ Ku En).
unfold has_word;rewrite Loc;exact(Project flag key fee Form).
Qed.
Lemma exact_pricing_sites input ctxt s0 k lower op z (s x:S) ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(op=241 \/op=242) ->mapped s ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
P s ->lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->
has_word s(masked_operand_name op)(ev+n2w 240)%w ->
inner_read_setup (funds_setup op)z P ->
reached(funds_setup op)z(paid_price op)s ->
(forall ls rt,Qz81.entry_call s(strlit "calculate_delegation_cost")[Var Local(masked_operand_name op)]cost_program ls rt ->
reached Qz1e.entry_call start cost_program(set_locals ls(dec_clock s))) ->
reached(paid_price op)s site x ->lower<=clock x ->
calls_here site(strlit "ext_code_of")args ->Qz81.entry_call x(strlit "ext_code_of")args p ls0 rt0 ->
exact_code_seed bs pl rows n bo arr tx log builder msg fence first(set_locals ls0(dec_clock x)).
Proof.
intros D start U Saved Op Ms Fr Floor Order P Live Ix Orig Code At Real R Low Here Ex.
assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
set(orig:=(ev+n2w 240)%w)in *.
assert(Range:w2n heap_limit<=w2n orig /\w2n orig+20<=dimword 64).
{ pose proof Fr as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
unfold orig;rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(reach_first _ _ _ _ R)as[(<- & _)|(q & u & Edge & Tail)];[discriminate Mark|].
assert(Fd:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold paid_price,price_and_warm in Edge;inversion Edge;subst;
match goal with E:Qz81.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
pose proof Enter as(vs & Args & Lookup & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;
set(en:=set_locals ls(dec_clock s))in *;

assert(Aen:has_word en(strlit "addr")orig)by(
cbn[extra.OPT_MMAP eval]in Args;rewrite Orig in Args;injection Args as <-;
unfold lookup_code in Lookup;rewrite(proj1 Ms),Fd in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as Ls _;subst ls|discriminate Lookup];reflexivity);
pose proof(lookup_indexes_data s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
- destruct(only_binding _ _ _ _ (proj1(binding_checks 244 (or_introl eq_refl))) (Ms:mapped en) Tail Mark)as(-> & ->).
destruct Here as(_ & <-).
exact(exact_seed_var en bs pl rows n bo arr tx log builder msg fence first _ orig p ls0 rt0 Ms Floor Order Ien Aen(or_introl Range)Ex).
- match goal with R:evaluate(cost_program,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,state_frame y=state_frame x ->P x ->P y).
{ intros x0 y E;apply(message_setup_same x0 y ev rec ev bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal (@memory_globals _) E)|exact(f_equal (@memaddrs _ _) E)|exact(f_equal (@be _ _) E)]. }
pose proof(Code _ s _ ls _ At (conj eq_refl eq_refl) Enter (Same s en eq_refl Live))as Inner.


pose proof(path_clock_bound _ _ _ _ Tail)as Time.
match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?y)=>
change(clock x<=clock y)in Time;
pose proof(delegation_returns_placed_address en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr (Same s en eq_refl Live)Call Inner)as Placed;
pose proof(delegation_from_code en y ev rec ev bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Fr (Same s en eq_refl Live)Call Inner)as Py;
destruct(local_price_indexes input ctxt s0 k en y lower orig rv bs pl rows n bo arr tx log builder msg fence first
D (Real _ _ Enter) U Saved ltac:(lia) Floor Ien Order Aen (proj1 Range)(proj2 Range) Call)as(Iy & Ky);
lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in * end;
refine(exact_after_price op mid x rv ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls0 rt0
Op (mapped_preserved _ _ _ _ Call Ms) Fr Floor Order (Same y mid eq_refl Py)
(lookup_indexes_data y mid _ _ _ _ _ _ _ _ _ _ _ _ Iy eq_refl eq_refl eq_refl)
(priced_address_data y mid ev rv eq_refl Placed)(priced_lookup_key_data y mid _ _ _ Ky eq_refl eq_refl eq_refl)
_ Tail Here Ex)
end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma exact_handler_seed input ctxt s0 k lower op (e x:S) ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
(op=241 \/op=242) ->mapped e ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
let P:=fun u=>message_setup_state u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
reached Qz1e.entry_call start(function_body(opcode_decl op))e ->
reached(funds_setup op)e site x ->lower<=clock x ->
calls_here site(strlit "ext_code_of")args ->Qz81.entry_call x(strlit "ext_code_of")args p ls rt ->exact_code_seed bs pl rows n bo arr tx log builder msg fence first(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Op M Fr Floor Order J P Cb Reach At Low Here En.
- assert(Mark:price_leaf site=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity. }
destruct(route_to_sound price_site price_leaf price_leaf_safe price_leaf_closed _ _ (proj1(paid_route op Op))
e x site (proj1 M) At Mark)as(s & Price & Tail).
destruct(paid_price_reached op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr J Price eq_refl)as((Live & Ix & _) & Orig).
refine(exact_pricing_sites input ctxt s0 k lower op e s x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
D U Saved Op (path_mapped _ _ _ _ M Price) Fr Floor Order Live Ix Orig Cb Price _ Tail Low Here En).
intros l ty Enter.
destruct(reached_cut_call funds_mark _ _ _ _ _ _ (strlit "calculate_delegation_cost") [Var Local(masked_operand_name op)] Reach Price (conj eq_refl eq_refl))as(a & R & Call).
exact(reached_child _ _ _ _ _ _ R(call_site_child s a _ _ _ l ty Call Enter)).
Qed.
End Qz2e78.

Module Qz2e79.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235c Qz2238 Qzf97 Qz8b7 Qz3 Qz1 Qzf94 Qzf93 Qzf90 Qz150 Qz318 Qzde Qz12fd Qz12bc Qz12e9 Qz44a Qz4f9 Qz12de Qz18 Qz12fe Qzf8b Qzf92 Qzf96 Qz1cc7 Qz12e7 Qz31e Qz81 Qz5.
Import Qz2e73.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.


Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import Qz235d Qz679 Qz2ac Qze3 Qze1 Qz872 Qzf8c Qz54 Qz55 Qz24e9 Qz24e8 Qz173 Qzf6f Qzf73 Qz1c63 Qz235b.


Import Qz23 Qz4f Qz24eb Qz5d5 Qz44f Qzdf7 Qz12e1 Qz1e Qz186f.
Import SourceSemantics Parameters.
Import extra.


Import Qze97 Qz24ee Qz24ef.


Import Qz24f0 Qz4a Qz31b.

Import Qz24f1 Qz2072 Qz1cc Qz2073 Qz12fd Qz1197.

Import Qz24f2 Qz1bee Qz479 Qz1a9 Qz207b Qz188a Qz63 Qzf0c Qz1345 Qz2c8 Qz186f.


Import Qz2e74 Qz24f3 Qz2e76 Qz2e75 Qz2237 Qz2071 Qz2070 Qz206f Qz1f22 ReachKey Qzf8a.
Import Qz2386 Qz223b Qz1b56 Qz480.
Import Qzfc Qz2e77 Qz2385.

Import Qz2e78 Qz2240 Qz2377.

Import Qz159 Qzdde Qze99 Qz1302 Qz50 Qz51 Qz1c19 Qz498 Qzf74 Qz17b Qz17a Qz1b51 Qz4f5 Qzf6e.
Definition sender_indexes {F}(x:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first:=
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first.
Section Sender.
Context {F:Type}(ev bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation P:=(fun x:state 64 F=>sender_indexes x ev bs pl rows n bo arr tx log builder msg fence first).
Lemma sender_index_frame (x y:state 64 F):state_frame y=state_frame x ->P x ->P y.
Proof.
intros E (V & I);split;[rewrite(f_equal (@globals _ _) E:globals y=globals x);exact V|exact(lookup_indexes_frame x y _ _ _ _ _ _ _ _ _ _ _ _ E I)].
Qed.
Lemma sender_index_heap (s t:state 64 F):P s ->
(forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->P t.
Proof.
intros(V & Rt & Cache & Idx) Keys Ev D B Keep.
split;[now rewrite Ev|].
pose proof Rt as(hp & _ & _ & _ & H & Al & Lim & _ & _ & _ & Top & End & _).
assert(Hp:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;auto);exact H).
assert(W:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros;apply Keep;change(w2n hp<=scratchStart)in Lim;lia).
split;[apply(runtime_message_frame s t bs pl rows n bo arr tx log builder msg fence first hp hp Rt H Hp Al (conj(N.le_refl _)Lim));try assumption;apply Keys;cbn;auto|eapply(bounded_message_indexes s t bs pl rows n bo arr tx log builder msg fence first hp hp);try eassumption;[apply N.le_refl|intros;now apply W]].
Qed.
Hypothesis Fe:frame_record ev.
Lemma sender_slot_disjoint a i:w2n a+8<=scratchStart ->i<=280 ->a<>(ev+n2w i)%w.
Proof.
intros L H ->;pose proof Fe as(Floor & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset in L by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma sender_store_step x y a e:slot_write[72;184]a e=true ->P x ->evaluate(panLang.Store a e,x)=(None,y) ->P y.
Proof.
intros Sq I Run;pose proof(proj1 I)as Ev.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(sender_index_heap x y I);try assumption;try solve[rewrite(proj2(store_keeps_bindings _ _ _ _ Run));auto].
intros addr Low.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try discriminate E.
destruct(checked_slot_word _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run))).
apply(sender_slot_disjoint addr i Low);cbn in In;intuition lia.
Qed.
Lemma sender_charge_step x y f args p ls rt rv:
(f=strlit "charge_gas" \/f=strlit "charge_state_gas") ->
mapped x ->P x ->Qz81.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->P y.
Proof.
intros K M I Enter Run;pose proof(proj1 I)as Ev;pose proof Enter as(vs & _ & Found & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
set(en:=set_locals ls(dec_clock x))in *.
destruct K as[->| ->].
- assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M)Fn Found)as ->.
pose proof(setup_helper_globals en y _ _ (or_intror eq_refl)(proj1 M)Run)as G.
apply(sender_index_heap x y I);try solve[exact D|exact B|rewrite G;auto].
intros addr Low.
assert(Safe:table_writes_separate (function_body guestFn_charge_gas) en addr).
{ apply(frame_slots_separate (function_body guestFn_charge_gas) en ev (member_name []) [64;184] addr (proj1 M) Ev (slot_globals_checked [] 0 eq_refl) (slot_calls_checked [] _ eq_refl) eq_refl).
intros i In;apply(sender_slot_disjoint addr i Low);cbn in In;intuition lia. }
exact(run_memory_cell (function_body guestFn_charge_gas) en addr (proj1 M) Safe (_,en)(reached_root _ _) (Qz17b.checked_callee _ _ _ _ _ _ (proj1 M) Enter) _ y Run).
- pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Qz1c19.charge_lookup Found)as ->.
pose proof(charge_globals en y _ (proj1 M) Run)as G.
apply(sender_index_heap x y I);try solve[exact D|exact B|rewrite G;auto].
intros addr Low;destruct state_charge_writes_checked as(A & K & W).
apply(slot3_body_keep en y ev _ _ _ (proj1 M) Ev A K W charge_cw Run addr).
intros i In;apply(sender_slot_disjoint addr i Low);cbn in In;intuition lia.
Qed.
End Sender.
End Qz2e79.

Module Qz2e7a.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzf64 Qz21bc Qz21c2 Qzd4 Qz3 Qz4a Qzde Qz51 Qz50 Qz2c8 Qz17b Qz1c19 Qz18 Qz2e79 Qz498 Qz81 Qz55 Qze97 Qz1828 Qzf0d Qz5 Qzf74 Qzdde Qz159 Qz173 Qz8c5 Qz17a Qz4f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

(* Only the current frame and the space below it in the scratch arena
   may change during gas charging and expansion. *)
Definition outer_frame {F}(s t:state 64 F) (ev:word 64):=
memaddrs t=memaddrs s /\be t=be s /\
(forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
(forall a,w2n a+8<=scratchStart \/w2n ev+280<=w2n a ->memory t a=memory s a).

Lemma outer_data {F}(s t:state 64 F) ev:
memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->outer_frame s t ev.
Proof.
intros E D B;refine(conj D(conj B(conj _ _))).
- intros;now rewrite(f_equal snd E:globals t=globals s).
- intros;now rewrite(f_equal fst E:memory t=memory s).
Qed.
Lemma outer_trans {F}(s t u:state 64 F) ev:
outer_frame s t ev ->outer_frame t u ev ->outer_frame s u ev.
Proof.
intros(D & B & K & W)(D' & B' & K' & W').
refine(conj(eq_trans D' D)(conj(eq_trans B' B)(conj _ _))).
- intros k In;exact(eq_trans(K' k In)(K k In)).
- intros k In;exact(eq_trans(W' k In)(W k In)).
Qed.
Theorem outer_tables {F}(s t:state 64 F)bs tx msg fence first owns:
runtime_tables_owning s bs tx msg fence first owns ->memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
runtime_tables_owning t bs tx msg fence first owns.
Proof.
intros(hp & old & fresh & warm & Hp & Al & Lim & O1 & O2 & O3 & O4 & O5 & Bs & Ts & Rb & Rt & Rm & G & Nd & Own) Dom Be Keys Keep.
assert(SS:w2n heap_limit=scratchStart)by(reflexivity).
assert(KeepH:forall a,w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a A;apply Keep;lia).
pose proof(w2n_lt hp) as Hd.
exists hp,old,fresh,warm;split;[unfold heap_ptr_at;rewrite Keys by(cbn;auto);exact Hp|].
split;[exact Al|split;[exact Lim|split;[exact O1|split;[exact O2|split;[exact O3|split;[exact O4|split;[exact O5|]]]]]]].
split;[rewrite Keys by(cbn;auto);exact Bs|split;[rewrite Keys by(cbn;auto);exact Ts|]].
split;[|split;[|split;[|split;[exact(group_heap_frame s t hp owns _ G Dom Be KeepH)|split;[exact Nd|exact Own]]]]].
- apply(rows_heap_frame s t bs _ _ 80);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rb].
intros row In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
- apply(rows_heap_frame s t tx _ _ 72);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rt].
intros row In;unfold tx_rows in In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
- apply(rows_heap_frame s t msg _ _ 176);[|lia|exact Dom|intros a A B;apply KeepH;lia|exact Rm].
intros row In;cbn in In;repeat destruct In as[<-|In];cbn;lia||contradiction.
Qed.

Lemma outer_effect (s t:S) ev bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
outer_frame s t ev ->
target_cells s t ev msg /\preserves_regions s t bs tx msg fence first.
Proof.
intros(hp & _ & _ & _ & _ & _ & Hi & _ & _ & _ & Msg & Fit & _)(D & B & K & W).
split.
- split;[unfold gas_cell;apply W;left|intros a A;exact(W a(or_intror A))].
refine(N.le_trans _ _ _ _ Hi);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros owns R;exists owns;split;[exact(outer_tables s t bs tx msg fence first owns R D B K (fun a A=>W a(or_introl A)))|auto].
Qed.

Section Writes.
Context {F:Type}(ev:word 64).
Hypothesis Fe:frame_record ev.
Lemma outer_disjoint a i:w2n a+8<=scratchStart \/w2n ev+280<=w2n a ->i<280 ->a<>(ev+n2w i)%w.
Proof. intros[L|H] Fit;[apply(sender_slot_disjoint ev Fe a i L);lia|exact(above_field_disjoint ev a i H Fit)]. Qed.
Lemma outer_store (x y:state 64 F) a e:slot_write[72;184]a e=true ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->evaluate(panLang.Store a e,x)=(None,y) ->outer_frame x y ev.
Proof.
intros Sq Ev Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(conj D(conj B(conj _ _)));try assumption;try solve[rewrite(proj2(store_keeps_bindings _ _ _ _ Run));auto].
intros addr Low.
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;try discriminate E.
destruct(checked_slot_word _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
apply(proj2(proj2(stored_word _ _ _ _ _ _ A V Run))).
apply(outer_disjoint addr i Low);cbn in In;intuition lia.
Qed.
Lemma outer_charge (x y:state 64 F) f args p ls rt rv:
(f=strlit "charge_gas" \/f=strlit "charge_state_gas") ->
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->Qz81.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return rv),y) ->outer_frame x y ev.
Proof.
intros K M Ev Enter Run;pose proof Enter as(vs & _ & Found & _).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
set(en:=set_locals ls(dec_clock x))in *.
destruct K as[->| ->].
- assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 M)Fn Found)as ->.
pose proof(setup_helper_globals en y _ _ (or_intror eq_refl)(proj1 M)Run)as G.
refine(conj D(conj B(conj _ _)));try solve[exact D|exact B|rewrite G;auto].
intros addr Low.
assert(Safe:table_writes_separate (function_body guestFn_charge_gas) en addr).
{ apply(frame_slots_separate (function_body guestFn_charge_gas) en ev (member_name []) [64;184] addr (proj1 M) Ev (slot_globals_checked [] 0 eq_refl) (slot_calls_checked [] _ eq_refl) eq_refl).
intros i In;apply(outer_disjoint addr i Low);cbn in In;intuition lia. }
exact(run_memory_cell (function_body guestFn_charge_gas) en addr (proj1 M) Safe (_,en)(reached_root _ _) (Qz17b.checked_callee _ _ _ _ _ _ (proj1 M) Enter) _ y Run).
- pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 M)Qz1c19.charge_lookup Found)as ->.
pose proof(charge_globals en y _ (proj1 M) Run)as G.
refine(conj D(conj B(conj _ _)));try solve[exact D|exact B|rewrite G;auto].
intros addr Low;destruct state_charge_writes_checked as(A & K & W).
apply(slot3_body_keep en y ev _ _ _ (proj1 M) Ev A K W charge_cw Run addr).
intros i In;apply(outer_disjoint addr i Low);cbn in In;intuition lia.
Qed.
End Writes.
End Qz2e7a.

Module Qz2e7b.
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
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qz24fe Qz2ef Qz2406 Qz23f9 Qz229a Qz2407 Qz182f Qz3 Qz1 Qz2e66 Qz2e6f Qz4a Qz8b1 Qz24eb Qz18 Qz2e7a Qz2e79 Qz5d5 Qz81 Qz5 Qz1e.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate guest_table guestAst.

Lemma alive_pass input ctxt s0 k lower (s z:S) b ls rt val:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start b(set_locals ls(dec_clock s)) ->
mapped s ->warmed_address s ->
Qz81.entry_call s(strlit "is_account_alive")Qz23f9.warm_args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->
warmed_address(set_var(strlit "alive")val(set_locals(locals s)z)).
Proof.
intros D start U P At M (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca &
Floor & Ix & Created & K & Order & ev & Fr & Ev) (vs & Args & Look & _) Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Qz23f9.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock s))in *.
destruct(created_alive_post input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca
D At U P Run Time Floor Order (lookup_indexes_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(created_key_keep s en bs tx msg fence first ca(preserve_reservations_frame s en _ _ _ _ _ eq_refl)Created)Addr)
as(Post & Pass & _).
pose proof(created_key_keep en z bs tx msg fence first ca Pass
(created_key_keep s en bs tx msg fence first ca(preserve_reservations_frame s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
refine(conj Floor(conj(lookup_indexes_frame z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)
(conj(created_key_keep z q bs tx msg fence first ca(preserve_reservations_frame z q _ _ _ _ _ eq_refl)Cz)
(conj _(conj Order _))))).
- unfold q,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
- exists ev;split;[exact Fr|].
change(active_child z ev);unfold active_child.
rewrite(is_account_alive_frame_keys en z _ (proj1 M) Run _ (or_introl eq_refl));exact Ev.
Qed.

Lemma gas_pass (s t:S) ev:
warmed_address s ->active_child s ev ->gas_step s t ev ->gas_locals s t ->warmed_address t.
Proof.
intros(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & ca &
Floor & Ix & Created & K & Order & child & Fr & Ev) Act (G & D & B & W) Names.
unfold active_child in Act,Ev;rewrite Act in Ev;injection Ev as <-.
assert(Outer:outer_frame s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo & Hi & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite frame_slot_offset in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(outer_effect s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_ & Pass).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
refine(conj Floor(conj _(conj(created_key_regions s t bs tx msg fence first ca Pass Created)(conj _(conj Order _))))).
- exact(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first s t
(conj Act Ix)(proj1(proj2(proj2 Outer))) ltac:(rewrite G;reflexivity) D B(fun a A=>proj2(proj2(proj2 Outer))a(or_introl A)))).
- unfold has_word;rewrite Names by(left;reflexivity);exact K.
- exists ev;split;[exact Fr|unfold active_child;rewrite G;exact Act].
Qed.
End Qz2e7b.

Module Qz2e7c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz2406 Qz23f9 Qz2407 Qz2e6f Qz8b1 Qz18 Qz2c Qz11fd Qz31e Qz11fb Qz5 Qz1010.
Open Scope N_scope.
Local Opaque evaluate guest_table dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import extra.

Import ListNotations.

Definition deploy_lex ev (p:prog 64):=forall (s x:S) site args,
mapped s ->active_child s ev ->lreach p s site x ->calls_here site(strlit "account_deployable")args ->
gas_step s x ev /\gas_locals s x /\args=Qz23f9.warm_args.

Lemma deploy_decl ev k sh e q:~gas_name k ->deploy_lex ev q ->deploy_lex ev(Dec k sh e q).
Proof.
intros Ne Q s x site args M Act Route Here.
destruct(lreach_dec_inv _ _ _ _ _ _ _ Route)as[[-> _]|(v & _ & _ & Rest)];[contradiction|].
destruct(Q (set_var k v s) x site args M Act Rest Here)as(G & L & A).
split;[exact G|split;[|exact A]].
intros name I;rewrite L by exact I;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[subst;contradiction|reflexivity].
Qed.

Lemma deploy_before ev p q:gas_phrase ev p ->hasc(strlit "account_deployable")p=false ->
deploy_lex ev q ->deploy_lex ev(Seq p q).
Proof.
intros Gas Free Q s x site args M Act Route Here.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(u & Run & Rest)]];[contradiction| |].
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here Free).
- destruct(Gas s u None M Act (or_introl eq_refl)Run)as(G & Loc).
assert(Au:active_child u ev)by(unfold active_child;rewrite(proj1 G);exact Act).
destruct(Q u x site args (mapped_preserved _ _ _ _ Run M) Au Rest Here)as(H & L & E).
exact(conj(gas_chain _ _ _ ev G H)(conj(fun k I=>eq_trans(L k I)(Loc eq_refl k I))E)).
Qed.

Theorem deploy_after_alive ev:deploy_lex ev after_alive_cut.
Proof.
apply deploy_decl;[unfold gas_name;intros [H|H];discriminate H|].
apply deploy_before.
- apply gas_if,gas_seq;[apply gas_assign;unfold gas_name;intros [H|H];discriminate H|apply gas_charge].
- vm_compute;reflexivity.
- apply deploy_decl;[unfold gas_name;intros [H|H];discriminate H|].
apply deploy_decl;[unfold gas_name;intros [H|H];discriminate H|].
apply deploy_before;[apply gas_write;vm_compute;reflexivity|vm_compute;reflexivity|].
change(deploy_lex ev(DecCall(strlit "deployable")One(strlit "account_deployable")Qz23f9.warm_args panLang.Skip)).
intros s x site args M Act Route Here.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ Route)as[(-> & ->)|(b & l & ty & val & z & _ & _ & _ & _ & Rest)].
+ split;[split;[reflexivity|split;[reflexivity|split;[reflexivity|auto]]]|split;[unfold gas_locals;intros;reflexivity|exact(eq_sym(proj2 Here))]].
+ exfalso;exact(no_call_reach _ _ _ _ _ _ Rest Here eq_refl).
Qed.
End Qz2e7c.

Module Qz2e7d.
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
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qz23fa Qz23f9 Qz3 Qz2e7b Qz1c1f Qz2e6a Qz2e6b Qz2500 Qz2e7c Qz2e6f Qz2e6e Qz1a9 Qzfc Qz18 Qz186f Qz2ac Qz5d5 Qz11fd Qz81 Qz11fb Qze3 Qz5 Qz1010 Qz1e.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Local Opaque evaluate guest_table guestAst.

Lemma creation_deploy_seed input ctxt s0 k lower (a u s:S) ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1e.entry_call start lower ->saved_pair_words Qz1e.entry_call start lower ->
reached Qz1e.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a gc_rest1 s ->evaluate(frame_dispatch_call,a)=(None,u) ->lower<=clock u ->
mapped s ->creation_read_entry s ev ->
direct_seed (before_mark gc_m2 gc_rest1) s(strlit "account_deployable") deploy_seed.
Proof.
intros D start U P Site Rd DRun Low M Seed site args x p ls rt Here Route Enter.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Route))as Mx.
change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")Qz23f9.warm_args after_alive_cut)w site x)in L.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b & l & ty & val & z & E & Call & _ & _ & Rest)].
+ exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+ rewrite warm_shape,alive_shape in Rd.
pose proof(reached_child _ _ _ _ _ _ Rd(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
pose proof(alive_pass input ctxt s0 k lower w z b l ty val D U P
(reached_trans _ _ _ _ _ _ Site Hit)(mapped_preserved _ _ _ _ Warm M)
(warmed_post s w ev M Seed Warm) E Call ltac:(lia))as Post.
set(q:=set_var(strlit "alive")val(set_locals(locals w)z))in *.
pose proof Post as(? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & _ & _ & _ & _ & _ & child & _ & Active).
assert(Mq:mapped q)by exact(mapped_preserved _ _ _ _ Call (mapped_preserved _ _ _ _ Warm M)).
destruct(deploy_after_alive child q x site args Mq Active Rest Here)as(G & Names & ->).
apply owned_deploy_seed.
exact(warmed_entry x (strlit "account_deployable") p ls rt (function_body guestFn_account_deployable)
Mx (gas_pass q x child Post Active G Names) ltac:(vm_compute;reflexivity) Enter).
Qed.
End Qz2e7d.

Module Qz2e7e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1c5b Qzf64 Qzd65 Qz12ff Qz21bc Qz223b Qz1f3c Qz21c2 Qz1f3b Qz22eb Qz2380 Qz2381 Qz2240 Qz15ea Qz6aa Qzd4 Qz3 Qz1 Qz4a Qzde Qz8b1 Qz12bc Qz184 Qz1f22 Qz18 Qz12fe Qzc0c Qz2ac Qz24f9 Qzd5d Qz31e Qz81 Qz54 Qz55 Qzed2 Qz128a Qz1293 Qze97 Qz5 Qzc08 Qz6a5 Qz159 Qzd60 Qz8c5 Qzebc.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma band_lookup_key {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:
lookup_indexes s bs pl rows n bo arr tx log builder msg fence first ->w2n key+27<=w2n bs+80 ->lookup_key s bs tx key.
Proof.
intros((hp & old & fresh & warm & H & Al & Lim & BT & Th & Fm & Msg & Top & BG & TG & Block & Tx & Warm & Group & ND & Bounds) & _ & (ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb) Low.
unfold heap_ptr_at in Ha,Hb;rewrite H in Ha,Hb;injection Ha as <-;injection Hb as <-.
assert(O:message_table_regions bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_ & Len & _).
assert(Carry:forall base specs items spec q,(forall r,List.In r items ->List.In r((old++fresh)++warm)) ->List.Forall2(represents_block_row s base)specs items ->List.In spec specs ->
leaf_table_slot s base(record_offset spec)(table_address q) ->truncate_row s hp q ->table_bytes q=20 ->first_read_key hp q key).
{ intros base specs items spec q Side Re In Slot R Width;destruct(row_binding_member s base specs items spec Re In)as(pr & actual & po & Eq & Sa0 & _).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
destruct(proj1 Group actual I)as(Ready & Away).
assert(Same:q=actual)by(apply(reusable_address_unique s hp hp q actual(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sa0);congruence).
subst actual;left;rewrite Width;destruct(Away _ _ _ _ O (or_introl(conj eq_refl eq_refl)))as[Sep|Sep];change(w2n(n2w 88:word 64))with 88 in Sep;pose proof(proj1 Ready)as Base;unfold sourceBase in Base;lia. }
right;split.
- exists hp,a;split;[exact H|split;[exact Sa|split;[exact Ra|split;[exact Wa|]]]].
apply(Carry tx tx_rows fresh (Build_record_table 8 20 24 32) a);[intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact Sa|exact Ra|exact Wa].
- exists hp,b;split;[exact H|split;[exact Sb|split;[exact Rb|split;[exact Wb|]]]].
apply(Carry bs (block_rows++[account_index_table]) old account_index_table b);[intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact Sb|exact Rb|exact Wb].
Qed.
Lemma lookup_handles_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
lookup_handles s bs pl rows n bo arr tx log builder msg fence first ->memory_globals t=memory_globals s ->memaddrs t=memaddrs s ->be t=be s ->
lookup_handles t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(I & O)E D B;exact(conj(lookup_indexes_data s t bs pl rows n bo arr tx log builder msg fence first I E D B)(handles_data s t bs msg E O)).
Qed.

Lemma readable_rt_old (s:S):ga_rt s ->readable_rt s.
Proof.
intros(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & R & K & A).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,key;exact(conj R(conj(or_introl K)A)).
Qed.

Lemma runtime_readable_sender op (s h pre:S) ev bs pl rows n bo arr tx log buf msg fence first:
frame_record ev ->state_frame h=state_frame s ->
runtime_message_tables s bs pl rows n bo arr tx log buf msg fence first ->
readable_target bs tx msg fence first s ev ->(op=241 ->target_cells s pre ev msg) ->
(forall pm addr,gas_cell s ev 112=panSem.Word pm ->gas_cell s pm 32=panSem.Word addr ->readable_key bs tx msg fence first s addr ->readable_key bs tx msg fence first pre addr) ->
exists pm addr,gas_cell h ev 112=panSem.Word pm /\ operand_safe ev(pm+n2w 32)%w /\
gas_cell h pm 32=panSem.Word addr /\ (op=241 ->gas_cell pre pm 32=panSem.Word addr) /\
readable_key bs tx msg fence first pre addr.
Proof.
intros(Lo & Hi & _) E Tables (pm & addr & Ptr & Field & Key & Loc)Cells Pass.
change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
assert(Cell:op=241 ->gas_cell pre pm 32=gas_cell s pm 32).
{ intro Call;destruct(Cells Call)as(Low & High);destruct Loc as[->|Top];[exact Low|apply High;exact Top]. }
exists pm,addr;unfold gas_cell in *;rewrite(f_equal memory E:memory h=memory s).
refine(conj Ptr(conj _ (conj Field(conj (fun E=>eq_trans(Cell E)Field) (Pass pm addr Ptr Field Key))))).
destruct Loc as[->|Top].
- pose proof(Tables)as(hp & _ & _ & _ & _ & _ & Hp & _ & _ & _ & Msg & Fit & _).
change(w2n hp<=scratchStart)in Hp.
assert(Slot:w2n(msg+n2w 32)%w=w2n msg+32)by(apply frame_slot_offset;pose proof(w2n_lt hp);lia).
split;[|left;lia];intro Eq;apply(f_equal (@w2n 64))in Eq;rewrite Slot,frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[apply above_field_disjoint;lia|right;lia].
Qed.

Lemma sender_lookup_address op (h x:S) ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=241 \/op=242) ->mapped h ->frame_record ev ->active_child h ev ->
reached(funds_setup op)h site x ->sender_site site=true ->calls_here site(strlit "get_account")args ->
Qz81.entry_call x(strlit "get_account")args p ls rt ->
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first ->
(exists pm addr,gas_cell h ev 112=panSem.Word pm /\ operand_safe ev(pm+n2w 32)%w /\
gas_cell h pm 32=panSem.Word addr /\ (op=241 ->gas_cell x pm 32=panSem.Word addr) /\
readable_key bs tx msg fence first x addr) ->
exists addr,readable_key bs tx msg fence first x addr /\has_word(set_locals ls(dec_clock x))(strlit "addr")addr.
Proof.
intros Op M Fr Ev At Site Here (vs & Av & Look & _) Ix (pm & addr & Ptr & Safe & Old & New & Key).
pose proof(binding_spine_path sender_site sender_clear sender_closed _ (proj1(sender_check op Op)) h x site (proj1 M) At Site)as Path.
destruct(sender_addresses_at h x ev op site Op M Fr Ev Path)as(pm' & to & Ptr' & Msg & To & Mode).
rewrite Ptr in Ptr';injection Ptr' as <-.
assert(Args:binding_args sender_site (funds_setup op)=Some args).
{ rewrite(binding_args_path _ _ _ _ _ Path);destruct site;try discriminate Site.
cbn[binding_args];rewrite Site;destruct Here as(_ & <-);reflexivity. }
assert(Actual:vs=[ValWord addr]).
{ destruct Op as[->| ->].
- change(Some[from_target]=Some args)in Args;injection Args as <-.
cbn[extra.OPT_MMAP]in Av;unfold from_target in Av;cbn[eval]in Av;rewrite(increment_eval _ _ _ _ Msg)in Av.
cbn[ValWord mem_load mem_load_f]in Av.
destruct(classical_dec _)in Av;destruct(is_wf_shape _ _)in Av;try discriminate Av.
specialize(New eq_refl);unfold gas_cell in New;rewrite New in Av;now injection Av.
- change(Some[Var Local(strlit "to")]=Some args)in Args;injection Args as <-.
destruct Mode as[Bad|Field];[discriminate Bad|specialize(Field Safe)].
rewrite Old in Field;injection Field as <-.
cbn[extra.OPT_MMAP eval]in Av;rewrite To in Av;now injection Av. }
subst vs.
exists addr;split;[exact Key|].
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-;reflexivity|discriminate Look].
Qed.
Lemma sender_readable_runtime op (h x:S) ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt:
(op=241 \/op=242) ->mapped h ->frame_record ev ->active_child h ev ->
reached(funds_setup op)h site x ->sender_site site=true ->calls_here site(strlit "get_account")args ->
Qz81.entry_call x(strlit "get_account")args p ls rt ->
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first ->
(exists pm addr,gas_cell h ev 112=panSem.Word pm /\ operand_safe ev(pm+n2w 32)%w /\
gas_cell h pm 32=panSem.Word addr /\ (op=241 ->gas_cell x pm 32=panSem.Word addr) /\
readable_key bs tx msg fence first x addr) ->readable_rt(set_locals ls(dec_clock x)).
Proof.
intros Op M Fr Ev At Site Here Entry Ix Sender.
destruct(sender_lookup_address op h x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op M Fr Ev At Site Here Entry Ix Sender)as(addr & Key & Arg).
assert(Phase:readable_phase true x tx addr).
{ destruct(readable_key_reads bs tx msg fence first x addr Key (proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(key_facts_of_lookup x bs tx addr (proj2(proj2 Ix))(band_lookup_key x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res. }
set(en:=set_locals ls(dec_clock x)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,addr.
split;[exact(runtime_tables_data x en _ _ _ _ _ _ _ _ _ _ _ _ (proj1 Ix) eq_refl eq_refl eq_refl)|].
split;[exact(readable_frame true x en tx addr eq_refl Phase)|].
exact Arg.
Qed.
End Qz2e7e.

Module Qz2e7f.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import asm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzd4 Qz3 Qz1387 Qz4a Qzde Qz2c8 Qz17b Qz8b1 Qz11ff Qz473 Qz18 Qz2e7a Qz47a Qz4c6 Qz81 Qz5 Qz190 Qz17a.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Opaque evaluate guestAst guest_table.

Definition creation_cells {F}(x z:state 64 F) ev:=
outer_frame x z ev /\gas_cell z ev 112=gas_cell x ev 112.

Section Writes.
Context {F:Type}(ev:word 64).
Hypothesis Fe:frame_record ev.

Lemma creation_disjoint i:i<280 ->i<>112 ->(ev+n2w 112)%w<>(ev+n2w i)%w.
Proof.
intros A B E;apply(f_equal (@w2n 64))in E.
pose proof(proj1(proj2 Fe))as High;change(w2n ev+280<=2965299200)in High.
rewrite !frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

Lemma creation_pop (x z:state 64 F)args p ls rt rr:
mapped x ->active_child x ev ->Qz81.entry_call x(strlit "stack_pop")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rr,z) ->finish_or_error rr ->creation_cells x z ev.
Proof.
intros M E Enter Body Fl.
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) Enter Qz1387.pop_lookup)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction Fl.
- destruct(active_frame_read en ev 16 M Fe E ltac:(lia) eq_refl)as(sp & Read).
destruct(stack_pop_frame en z ev sp v E Read Body)as(G & _ & W).
split;[refine(conj D(conj B(conj _ _)))|unfold gas_cell;apply W;apply creation_disjoint;lia].
+ rewrite G;auto.
+ intros a Low;apply W;apply(outer_disjoint ev Fe a 16 Low);lia.
- pose proof(pop_exception_memory en z tag ex(proj1 M)Body)as Eq.
split;[exact(outer_data x z ev Eq D B)|unfold gas_cell;rewrite(f_equal fst Eq:memory z=memory en);reflexivity].
Qed.

Lemma creation_charge (x z:state 64 F)args p ls rt rr:
mapped x ->active_child x ev ->Qz81.entry_call x(strlit "charge_gas")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(rr,z) ->finish_or_error rr ->creation_cells x z ev.
Proof.
intros M Ev Enter Body Fl.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
destruct rr as[[| | | |v|tag ex|evt]|];try contradiction Fl.
2:{ assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) Enter Fn)as ->.
pose proof(charge_exception_unchanged (set_locals ls(dec_clock x)) z tag ex (proj1 M) Body)as Eq.
split;[exact(outer_data x z ev Eq D B)|unfold gas_cell;rewrite(f_equal fst Eq:memory z=memory(set_locals ls(dec_clock x)));reflexivity]. }
split;[exact(outer_charge ev Fe x z _ args p ls rt v (or_introl eq_refl) M Ev Enter Body)|].
assert(Fn:FLOOKUP guest_table(strlit "charge_gas")=Some([(strlit "amount",One)],(function_body guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Qz11ff.lookup_body _ _ _ _ _ _ _ _ _ (proj1 M) Enter Fn)as ->.
set(en:=set_locals ls(dec_clock x))in *.
unfold gas_cell;set(addr:=(ev+n2w 112)%w).
assert(Safe:table_writes_separate (function_body guestFn_charge_gas) en addr).
{ apply(frame_slots_separate (function_body guestFn_charge_gas) en ev (member_name []) [64;184] addr (proj1 M) Ev (slot_globals_checked [] 0 eq_refl) (slot_calls_checked [] _ eq_refl) eq_refl).
intros i In;apply creation_disjoint;cbn in In;intuition lia. }
exact(run_memory_cell (function_body guestFn_charge_gas) en addr (proj1 M) Safe (_,en)(reached_root _ _) (Qz17b.checked_callee _ _ _ _ _ _ (proj1 M) Enter) _ z Body).
Qed.
End Writes.
End Qz2e7f.
