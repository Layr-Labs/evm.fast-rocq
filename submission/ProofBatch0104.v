From Candidate Require Import ProofBatch0053 ProofBatch0088 ProofBatch0084 ProofBatch0103 ProofBatch0040 ProofBatch0076 ProofBatch0066 ProofBatch0068 ProofBatch0006 ProofBatch0000 ProofBatch0023 ProofBatch0082 ProofBatch0070 ProofBatch0078 ProofBatch0039 ProofBatch0046 ProofBatch0057 ProofBatch0011 ProofBatch0002 ProofBatch0089 ProofBatch0056 ProofBatch0069 ProofBatch0054 ProofBatch0071 ProofBatch0067 ProofBatch0063 ProofBatch0072 ProofBatch0021 ProofBatch0025 ProofBatch0036 ProofBatch0003 ProofBatch0059 ProofBatch0012 ProofBatch0073 ProofBatch0051 ProofBatch0018 ProofBatch0079 ProofBatch0077 ProofBatch0024 ProofBatch0033 ProofBatch0001 ProofBatch0013 ProofBatch0080 ProofBatch0052 ProofBatch0064 ProofBatch0044 ProofBatch0043 ProofBatch0049 ProofBatch0055 ProofBatch0093 ProofBatch0075 ProofBatch0092 ProofBatch0102 ProofBatch0038 ProofBatch0009 ProofBatch0045 ProofBatch0047 ProofBatch0029 ProofBatch0032 ProofBatch0035 ProofBatch0004 ProofBatch0037 ProofBatch0042 ProofBatch0028 ProofBatch0050 ProofBatch0022 ProofBatch0014 ProofBatch0020 ProofBatch0087 ProofBatch0062 ProofBatch0074 ProofBatch0060 ProofBatch0010 ProofBatch0085 ProofBatch0007 ProofBatch0034 ProofBatch0083 ProofBatch0026 ProofBatch0019 ProofBatch0041 ProofBatch0005 ProofBatch0008 ProofBatch0058 ProofBatch0031 ProofBatch0048 ProofBatch0030 ProofBatch0061 ProofBatch0027 ProofBatch0091 ProofBatch0094 ProofBatch0096 ProofBatch0097 ProofBatch0101 ProofBatch0095 ProofBatch0099 ProofBatch0086 ProofBatch0100 ProofBatch0081.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Stdlib.Sorting Require Permutation.

Module Qz2680.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz1eef Qz1cba Qz2677 Qz6b5 Qz267e Qz18ac Qz13e7 Qzd62 Qz14f3 Qzdb Qz3 Qz2f5 Qz1bf9 Qz1 Qzd68 Qz15ce Qz17 Qz19b6 Qz18bb Qz67b Qz9fd Qzf76 Qz9ae Qz6b0 Qz162.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).

Import Qz267f Qzd63 Qz46.
Theorem scan_cache_scratch {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item:
mapped s ->
marked_cache_packet s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n ws+40<=w2n bs ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->
marked_cache_packet t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item.
Proof.
intros M ((kb & Prefix) & Loc & Runtime & hp & parts & records & zones & old & fresh & index &
H & Dir & Bl & Tx & G & Strong & Sep & Name & Width & Start & Live & Apart & Scratch & Safe & Floor & Bound & Regions &
(Heat & Far) & Last) Early Late Ws Gl Dom Byte Words.
set(base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).
set(cache:=cache_ownership ws item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
set(both:=fun b len=>base b len \/cache b len).
set(pieces:=fun p k=>instance_segments item p k /\w2n msg+176<=w2n p).
set(avoid:=fun ix=>forall p k,pieces p k ->forall b len,instance_segments ix b len ->segment_apart b len p k).
pose proof(cache_owns s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix)as Cache.
assert(Both:registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both
(fun h ps rs zs=>(forall p k,pieces p k ->catalog_protected_region ps rs zs p k) /\
forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s h ix ->avoid ix)).
{ split;[exact(combine_runtime_regions s bs tx msg fence first base cache Runtime Cache)|].
exists hp,parts,records,zones,old,fresh,index;do 17(split;[assumption|]).
split;[split;[exact Heat|split]|exact Last].
- intros p k (J & L);exact(proj1(Far p k J L)).
- intros ix N R p k (J & L);exact(proj2(Far p k J L)ix N R). }
assert(Buf:both buf 64).
{ left;left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
destruct(registered_scratch_pieces s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both pieces avoid
M Both Early Late Buf Gl Dom Byte Words)as(Rt & Rest).
split.
- exists kb;destruct Prefix as((h & Ptr & A & Lim & Low & C) & Clear & Gap & _).
refine(cache_owned_return t ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ Clear Gap
(runtime_table_restriction t bs tx msg fence first both cache(fun _ _ Z=>or_intror Z)Rt)).
exists h;refine(conj _ (conj A(conj Lim(conj Low _)))).
+ unfold heap_ptr_at;now rewrite Gl.
+ refine(cache_regions_frame s t h h ws item C(N.le_refl _) ltac:(now rewrite Gl) Dom Byte _).
pose proof Runtime as(_ & _ & _ & _ & _ & _ & _ & _ & TF & FM & _).
intros b len a [(-> & ->)|Seg] [StartA EndA];apply Words;[left;lia|].
specialize(Loc b len Seg);lia.
- split;[exact Loc|split;[exact(runtime_table_restriction t bs tx msg fence first both base(fun _ _ Z=>or_introl Z)Rt)|]].
destruct Rest as(h & ps & rs & zs & os & fs & ix & P & Cd0 & B & T & Gr & St & Sp & N & W & Lo & R & Ap & Sc & Sa & Fl & Bd & Reg &
(Heat0 & Shield & Clear) & End).
exists h,ps,rs,zs,os,fs,ix;do 17(split;[assumption|]).
split;[split;[exact Heat0|]|exact End].
intros p k J L;split;[exact(Shield p k(conj J L))|intros q Nq Rq;exact(Clear q Nq Rq p k(conj J L))].
Qed.
End Qz2680.

Module Qz2681.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz1eef Qz1cba Qz2677 Qz6b5 Qz267e Qz18ac Qz13e7 Qzd62 Qz14f3 Qzdb Qz3 Qz2f5 Qz1bf9 Qz1 Qzd68 Qz15ce Qz17 Qz19b6 Qz18bb Qz67b Qz9fd Qzf76 Qz9ae Qz6b0 Qz162.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).
Theorem scan_cache_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item tab aw key ret:
mapped s ->
marked_cache_packet s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item ->
gas_cell s bs 72=Word tab ->gas_cell s tx 32=Word aw ->indexed_row_key s aw key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")(n2w 1) ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
marked_cache_packet t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item.
Proof.
intros M ((kb & Prefix) & Loc & Runtime & hp & parts & records & zones & old & fresh & index &
H & Dir & Bl & Tx & G & Strong & Sep & Name & Width & Start & Live & Apart & Scratch & Safe & Floor & Bound & Regions &
(Heat & Far) & Last) D S I Tk K V Run.
set(base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).
set(cache:=cache_ownership ws item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
set(both:=fun b len=>base b len \/cache b len).
set(pieces:=fun p k=>instance_segments item p k /\w2n msg+176<=w2n p).
set(avoid:=fun ix=>forall p k,pieces p k ->forall b len,instance_segments ix b len ->segment_apart b len p k).
pose proof(cache_owns s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix)as Cache.
assert(Both:registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both
(fun h ps rs zs=>(forall p k,pieces p k ->catalog_protected_region ps rs zs p k) /\
forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s h ix ->avoid ix)).
{ split;[exact(combine_runtime_regions s bs tx msg fence first base cache Runtime Cache)|].
exists hp,parts,records,zones,old,fresh,index;do 17(split;[assumption|]).
split;[split;[exact Heat|split]|exact Last].
- intros p k (J & L);exact(proj1(Far p k J L)).
- intros ix N R p k (J & L);exact(proj2(Far p k J L)ix N R). }
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
assert(Q:block_set_query s tx account_index_table both key).
{ right;exists (Build_record_table 32 20 24 8),aw;split;[right;right;right;left;reflexivity|auto]. }
destruct(registered_block_query_set_frame s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop account_index_table tab key(n2w 1)ret both pieces avoid
(fun _ _ X=>or_introl X)M Both Member D Q Tk K V Run)as((Rt & Rest) & Keep).
split.
- exists kb;destruct Prefix as((h & Ptr & A & Lim & Low & C) & Clear & Gap & _).
refine(cache_owned_return t ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ Clear Gap
(runtime_table_restriction t bs tx msg fence first both cache(fun _ _ Z=>or_intror Z)Rt)).
destruct(setter_layout_globals s t h ret M Ptr A Lim Run)as(_ & top & Pt & _ & Grow & Cap).
pose proof Rt as(h0 & _ & _ & _ & P & Al & _).
assert(h0=top)by(unfold heap_ptr_at in P,Pt;rewrite Pt in P;now injection P);subst h0.
exists top;refine(conj Pt(conj Al(conj Cap(conj Low _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(cache_regions_frame s t h top ws item C Grow _ Dom Byte _).
+ exact(run_keeps_key _ _(proj1 decoder_keeps_ws)(setter,s)(proj1 M)eq_refl _ _ Run).
+ intros b len a Reg WordAt;exact(Keep b len a(or_intror(or_intror Reg))WordAt).
- split;[exact Loc|split;[exact(runtime_table_restriction t bs tx msg fence first both base(fun _ _ Z=>or_introl Z)Rt)|]].
destruct Rest as(h & ps & rs & zs & os & fs & ix & P & Cd0 & B & T & Gr & St & Sp & N & W & Lo & R & Ap & Sc & Sa & Fl & Bd & Reg &
(Heat0 & Shield & Clear) & End).
exists h,ps,rs,zs,os,fs,ix;do 17(split;[assumption|]).
split;[split;[exact Heat0|]|exact End].
intros p k J L;split;[exact(Shield p k(conj J L))|intros q Nq Rq;exact(Clear q Nq Rq p k(conj J L))].
Qed.
End Qz2681.

Module Qz2682.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz2676 Qz1f39 Qz13e7 Qzd62 Qz14e9 Qz14f3 Qz14e7 Qzd68 Qzefa Qz19b6 Qz18bb Qz1553 Qzdea Qz67b Qz9fd Qz1654 Qz1657 Qz162 Qz1444.
Open Scope N_scope.
Import alignment.

Definition reserved_pieces (msg:word 64) st item p k:=
instance_segments st p k \/ (instance_segments item p k /\w2n msg+176<=w2n p).
Definition scan_reservation {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) st item:=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Y:=reserved_pieces msg st item in
let both:=fun b len=>owns b len \/Y b len in
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address st)) /\table_bytes st=60 /\
(forall h,heap_ptr_at s h ->instance_ready s h st) /\
cache_locations pl bs msg item /\apart_from(instance_segments st)item /\
(forall p k,Y p k ->w2n arr+128<=w2n p /\segment_apart tx 72 p k /\segment_apart msg 176 p k /\segment_apart buf 64 p k) /\
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both
(fun h ps rs zs=>(forall p k,Y p k ->catalog_protected_region ps rs zs p k) /\
forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s h ix ->apart_from Y ix).

Theorem reserved_scan_cover {F}(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item:
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->heap_ptr_at s h ->
scan_reservation s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
scan_region_property s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
(fun X=>storage_index_live s h buf X /\apart_from X item /\apart_from(instance_segments st)item).
Proof.
intros L PL B O A K F0 H (Named & Size & Live & Loc & Gap & Order & Runtime & hp & parts & records & zones & old & fresh & index &
Ptr & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions &
(Heat & Shield & Clear) & Last).
assert(hp=h)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst hp.
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
set(Y:=reserved_pieces msg st item).
pose proof(runtime_table_restriction s bs tx msg fence first _ owns(fun _ _ Z=>or_introl Z)Runtime)as Base.
split;[exact Base|exists h,parts,records,zones,old,fresh,index];do 17(split;[assumption|]).
split;[split;[exact Heat|]|exact Last].
intros ix N R.
pose proof Runtime as(top & os & fs & ws & P & _ & _ & Bt & Tf & Fm & _ & _ & _ & _ & Block & Tx & Warm & Gr & _).
assert(top=h)by(unfold heap_ptr_at in P,H;rewrite H in P;now injection P);subst top.
set(X:=scan_read_regions s h bs tx msg pl bo owns dir parts records zones ix).
assert(Disjoint:forall b len p k,X b len ->Y p k ->segment_apart b len p k).
{ intros b len p k C J;destruct(Order p k J)as(Low & Tx0 & Msg & Buf).
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo & ff & ww & q & B0 & T0 & W0 & Gr0 & InQ & S)]]]]]]].
1-5:unfold segment_apart in *;lia.
- destruct(Shield p k J)as(Cov & Rec & Lists).
pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(catalog_pieces_apart s h dir parts records zones p k Cat Cov Rec Lists b len D);unfold segment_apart in *;lia.
- pose proof(Clear ix N R p k b len J I);unfold segment_apart in *;lia.
- assert(oo=os)by(apply(reusable_bound_rows_agree s h h bs _ _ _ B0 Block);
intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ff=fs)by(apply(reusable_bound_rows_agree s h h tx _ _ _ T0 Tx);
intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
assert(ww=ws)by(apply(reusable_bound_rows_agree s h h msg _ _ _ W0 Warm);
intros r InR;[exact(proj1(proj1 Gr0 r ltac:(repeat rewrite in_app_iff;tauto)))|exact(proj1(proj1 Gr r ltac:(repeat rewrite in_app_iff;tauto)))]).
subst oo ff ww;pose proof(proj2(proj1 Gr q InQ)p k b len(or_intror J)S);unfold segment_apart in *;lia. }
split;[|split;[|exact Gap]].
- exists st;refine(conj Named(conj Size(conj(Live h H)_))).
intros b len p k [C|(-> & ->)] Seg;[exact(Disjoint b len p k C(or_introl Seg))|exact(proj2(proj2(proj2(Order p k(or_introl Seg))))) ].
- intros b len p k C Seg;destruct(Loc p k Seg)as[(StartP & EndP)|High].
+ assert(Q:owns(n2w 88)(w2n bs+80-88))by(left;left;left;do 5 right;auto).
assert(index=ix)by(apply(reusable_address_unique s h h index ix(fresh_instance_is_reusable s h index Ready)(fresh_instance_is_reusable s h ix R));rewrite N in Name;now injection Name).
subst ix.
destruct C as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[D|[I|(oo & ff & ww & q & B0 & T0 & W0 & Gr0 & InQ & S)]]]]]]].
1-5:unfold segment_apart;lia.
* pose proof(proj2(proj2(proj2(proj2(proj2 Dir)))))as Cat.
pose proof(catalog_read_piece_floor s h dir parts records zones floor Cat Floor b len D);right;lia.
* pose proof(ready_segments_above s h index R b len I);right;lia.
* pose proof(proj2(proj1 Gr0 q InQ)_ _ b len Q S)as Away.
destruct(proj1(proj1 Gr0 q InQ))as(Bq & _ & Wq & Rq).
pose proof(reusable_table_contents_segments s h _ _ _ _ Rq Bq Wq b len S).
unfold segment_apart in *;change(w2n(n2w 88:word 64))with 88 in Away;lia.
+ exact(Disjoint b len p k C(or_intror(conj Seg High))).
Qed.
End Qz2682.

Module Qz2683.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz2682 Qz267f Qz6b5 Qz267e Qz18ac Qzd62 Qzdb Qz3 Qz2f5 Qz1 Qzd68 Qz46 Qz15ce Qz17 Qzd63 Qz67b Qz9fd Qzf76 Qz1655 Qz6b0 Qz162 Qz9f7.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).

Theorem scan_reservation_scratch {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item:
mapped s ->
scan_reservation s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->
scan_reservation t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item.
Proof.
intros M (Named & Size & Live & Loc & Gap & Order & Both) Early Late Gl Dom Byte Words.
set(base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).
set(pieces:=reserved_pieces msg st item).
set(both:=fun b len=>base b len \/pieces b len).
set(avoid:=apart_from pieces).
assert(Buf:both buf 64).
{ left;left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
destruct(registered_scratch_pieces s t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first both pieces avoid
M Both Early Late Buf Gl Dom Byte Words)as(Rt & Rest).
refine(conj _ (conj Size(conj _ (conj Loc(conj Gap(conj Order(conj Rt Rest))))))).
- now rewrite Gl.
- intros h H;unfold heap_ptr_at in H;rewrite Gl in H.
destruct(Live h H)as(Base & W & Wide & R);refine(conj Base(conj W(conj Wide _))).
refine(table_contents_frame s t h h _ _ _ (table_lanes st)_ R(N.le_refl _) W eq_refl Dom Byte _).
intros b len a J [L U];apply Words;destruct(Order b len(or_introl J))as(_ & _ & _ & Of);unfold segment_apart in Of;lia.
Qed.

(* The storage key occupies buf. A returning mark also preserves the
   witness prefix and the arrays that have moved beyond the message. *)
Definition scan_words {F}(s t:state 64 F)(bs msg:word 64)item:=
memaddrs t=memaddrs s /\be t=be s /\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) /\
(forall b len a,instance_segments item b len ->w2n msg+176<=w2n b ->
contained_word b len a ->memory t a=memory s a) /\
forall h top,heap_ptr_at s h ->heap_ptr_at t top ->w2n h<=w2n top.

Lemma scan_words_trans {F}(s t u:state 64 F)bs msg item:
(exists h,heap_ptr_at t h) ->scan_words s t bs msg item ->scan_words t u bs msg item ->
scan_words s u bs msg item.
Proof.
intros (h & Ptr)(D & B & L & A & G)(D' & B' & L' & A' & G').
split;[now rewrite D'|split;[now rewrite B'|split;[|split]]].
- intros a I J;rewrite(L' a I J);exact(L a I J).
- intros b len a I J C;rewrite(A' b len a I J C);exact(A b len a I J C).
- intros x y P Q;exact(N.le_trans _ _ _ (G x h P Ptr)(G' h y Ptr Q)).
Qed.

Lemma scan_words_scratch {F}(s t:state 64 F)(bs msg buf:word 64)item:
w2n bs<=w2n buf ->w2n buf+64<=w2n msg ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a) ->
scan_words s t bs msg item.
Proof.
intros A B G D E Keep;refine(conj D(conj E(conj _ (conj _ _)))).
- intros;apply Keep;lia.
- intros b len a _ L C;apply Keep;unfold contained_word in C;lia.
- intros h top P Q;unfold heap_ptr_at in *;rewrite G,P in Q;now injection Q as <-.
Qed.

Theorem scan_reservation_set {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item tab aw key ret:
mapped s ->
scan_reservation s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
gas_cell s bs 72=Word tab ->gas_cell s tx 32=Word aw ->indexed_row_key s aw key ->
has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")(n2w 1) ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
scan_reservation t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item /\
scan_words s t bs msg item.
Proof.
intros M (Named & Size & Live & Loc & Gap & Order & Both) D S I Tk K V Run.
set(base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop).
set(pieces:=reserved_pieces msg st item).
set(both:=fun b len=>base b len \/pieces b len).
set(avoid:=apart_from pieces).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
assert(Q:block_set_query s tx account_index_table both key).
{ right;exists (Build_record_table 32 20 24 8),aw;split;[right;right;right;left;reflexivity|auto]. }
destruct(registered_block_query_set_frame s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop account_index_table tab key(n2w 1)ret both pieces avoid
(fun _ _ X=>or_introl X)M Both Member D Q Tk K V Run)as((Rt & Rest) & Keep).
split.
2:{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(conj Dom(conj Byte(conj _ (conj _ _)))).
- intros a L U;apply(Keep (n2w 88)(w2n bs+80-88)a).
+ left;left;left;left;do 5 right;auto.
+ unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
- intros b len a J H;exact(Keep b len a(or_intror(or_intror(conj J H)))).
- intros h top P Qtop;pose proof(proj1 Both)as(h0 & _ & _ & _ & Ptr & A & Lim & _).
assert(h0=h)by(unfold heap_ptr_at in P,Ptr;rewrite P in Ptr;now injection Ptr);subst h0.
destruct(setter_layout_globals s t h ret M P A Lim Run)as(_ & u & Pu & _ & Grow & _).
unfold heap_ptr_at in Qtop,Pu;rewrite Qtop in Pu;now injection Pu as <-. }
refine(conj _ (conj Size(conj _ (conj Loc(conj Gap(conj Order(conj Rt Rest))))))).
- rewrite(run_keeps_key _ _ (proj1 storage_index_global_closed)(function_body guestFn_htab_set,s)(proj1 M) ltac:(vm_compute;reflexivity) _ _ Run);exact Named.
- intros top Pt;pose proof(proj1 Both)as(h & _ & _ & _ & Ptr & A & Lim & _).
destruct(setter_layout_globals s t h ret M Ptr A Lim Run)as(_ & h0 & P & _ & Grow & Cap).
assert(h0=top)by(unfold heap_ptr_at in P,Pt;rewrite Pt in P;now injection P);subst h0.
destruct(Live h Ptr)as(Base & W & Wide & R);refine(conj Base(conj W(conj Wide _))).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(table_contents_frame s t h top _ _ _ (table_lanes st)_ R Grow W eq_refl Dom Byte _).
intros b len a J WordAt;exact(Keep b len a(or_intror(or_introl J))WordAt).
Qed.
End Qz2683.

Module Qz2684.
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
Import Qz267b Qz13e6 Qz3 Qz1247 Qz2f4 Qz16f1 Qz2bf Qz320 Qz1688 Qz1bcb Qz1458 Qz4c1 Qz7e Qz50 Qz5 Qz100d.
Open Scope N_scope.
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).
Local Abbreviation getter:=(function_body guestFn_get_pre_tx_storage).

Definition allocation_head(p:prog 64):=
match p with
|DecCall k _ f [panLang.Const w] _=>bool_decide(k=strlit "rec" /\f=strlit "alloc" /\w=n2w 32)
|_=>false end.
Definition scan_helpers:=Eval vm_compute in grow_preparation 20(source_callees index_body).
Definition scan_allowed:=member_name scan_helpers.
Example scan_allocation_checks:
forallb(excluded_entry allocation_head scan_allowed)(functions guestAst)=true /\
forallb(excluded_entry(fun _=>false)scan_allowed)(functions guestAst)=true /\
excludes_site(fun _=>false)scan_allowed index_body=true /\
forallb(fun p=>negb(immediate_mark allocation_head p)||is_call_to(strlit "get_pre_tx_storage")p)(subs index_body)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma lexical_parent {F} root(s:state 64 F) q y mark:
lreach root s q y ->mark q=true ->mark root=false ->
exists site x,lreach root s site x /\lchild site x q y /\immediate_mark mark site=true.
Proof.
intros L A B;inversion L as[|p x q0 y0 At Edge];subst;[congruence|].
exists p,x;split;[exact At|split;[exact Edge|]].
destruct Edge;cbn[immediate_mark];try exact A;try solve[rewrite A;reflexivity|rewrite A;apply orb_true_r].
destruct(negb _)in A;rewrite A;[reflexivity|apply orb_true_r].
Qed.

Import Qz19d Qz1 Qz101c Qz13d7.
Import extra.
Local Opaque guestAst guest_table evaluate.
Theorem scan_allocation_origin {F}(s y:state 64 F)addr:
code s=guest_table ->has_word s(strlit "addr")addr ->reached index_body s (index_record_alloc true)y ->
exists x g z v,lreach index_body s (builder_read_bind true)x /\
reached index_body s getter g /\state_frame g=state_frame x /\
evaluate(getter,g)=(Some(panSem.Return v),z) /\state_frame y=state_frame z /\has_word g(strlit "addr")addr.
Proof.
intros C Key At.
destruct scan_allocation_checks as(Closed & All & Root & Sites).
pose proof(reached_mark_is_lexical _ _ _ _ _ _ Closed All Root C At eq_refl)as L.
destruct(lexical_parent _ _ _ _ allocation_head L eq_refl eq_refl)as(p & x & Px & Step & Parent).
pose proof(Qz1247.lreach_sub _ _ _ _ Px)as I.
pose proof(proj1(forallb_forall _ _) Sites p I)as Check.
cbv beta in Check;rewrite Parent in Check.
pose proof(proj1(forallb_forall _ _)scan_getter_sites p I)as Site.
change(is_call_to(strlit "get_pre_tx_storage")p=true)in Check.
cbv beta in Site;rewrite Check in Site;cbn[negb orb]in Site;apply bool_decide_spec in Site;subst p.
unfold builder_read_bind in Step;cbn[builder_read_name]in Step.
inversion Step as[| | | | | | |k sh f args q s0 bd ls rt val u En Run];subst.
assert(D:FLOOKUP guest_table(strlit "get_pre_tx_storage")=Some([(strlit "addr",One);(strlit "key",One)],(getter,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qz1688.lookup_body _ _ _ _ _ _ _ _ _ (lreach_code _ _ _ _ C Px) En D)as ->.
exists x,(set_locals ls(dec_clock x)),u,val;split;[exact Px|split].
{ eapply reached_child;[exact(lreach_reached _ _ _ _ Px)|eapply bound_run;exact En]. }
refine(conj eq_refl(conj Run(conj eq_refl _))).
pose proof(lreach_code _ _ _ _ C Px)as Cx.
assert(A:has_word x(strlit "addr")addr).
{ unfold has_word;rewrite(lreach_lkeep (strlit "addr") index_body s (builder_read_bind true) x ltac:(vm_compute;reflexivity) Px);exact Key. }
destruct En as(vs & Args & Look & Tick).
change(extra.OPT_MMAP(eval x)[Var Local(strlit "addr");Var Local(strlit "key")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite A in Args.
destruct(FLOOKUP(locals x)(strlit "key"))as[key|]in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Look;rewrite Cx,D in Look;destruct(_ && _)%bool in Look;[injection Look as <- _|discriminate Look].
reflexivity.
Qed.

Theorem scan_allocation_cases {F}(s y:state 64 F)addr:
code s=guest_table ->has_word s(strlit "addr")addr ->reached index_body s (index_record_alloc true)y ->
exists x,lreach index_body s (builder_read_bind true)x /\
(state_frame y=state_frame x \/
exists en fin before last rv v,
state_frame en=state_frame x /\has_word en(strlit "addr")addr /\
evaluate(function_body guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
state_frame before=state_frame fin /\reached index_body s after_storage_mark before /\
evaluate(after_storage_mark,before)=(Some(panSem.Return v),last) /\state_frame y=state_frame last).
Proof.
intros C Key At.
destruct(scan_allocation_origin s y addr C Key At)as(x & g & z & v & L & Hit & E & Run & Exit & Arg).
exists x;split;[exact L|].
destruct(storage_lookup_frame_reached_read _ s g z addr v Hit (path_code _ _ C _ _ Hit) Arg Run)
as[Frame|(en & fin & before & last & rv & _ & Entry & K & Mark & Back & _ & Site & Suf & End)].
- left;exact(eq_trans Exit(eq_trans Frame E)).
- right;exists en,fin,before,last,rv,v.
exact(conj(eq_trans Entry E)(conj K(conj Mark(conj Back(conj Site(conj Suf(eq_trans Exit End))))))).
Qed.
End Qz2684.

Module Qz2685.
Import Qz162.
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
Import Qzd6b Qz1cba Qz267b Qzd62 Qz3 Qz2f5 Qz1 Qzd68 Qz2658 Qz17 Qz1458 Qz2ff Qz13d7 Qz7e Qz50 Qz18aa Qz175c Qz67b Qz100d Qz9ae Qz1f2e Qzc31.
Open Scope N_scope.
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).
Import Parameters.


Import Qz267c Qz267d Qz13e2 Qz13e5 Qzd63 Qz46 ProtectedGlobal Qz1a09.

Import Qz2680 Qz2681 Qz2677 Qz994 Qzd66 Qz6b5 Qzdb Qz9fd.
Import Qz2683 Qz2682 Qz2684 Qz13e6 Qz18bb Qzf0b.
Theorem reserved_scan_path {F}(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Reserve:=fun u=>scan_reservation u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item in
let Cache:=fun u=>Reserve u /\scan_words s u bs msg item in
mapped s ->has_word s(strlit "addr")addr ->
FLOOKUP(globals s)builder_key=Some(ValWord buf) ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
indexed_transaction_address s tx addr ->Reserve s ->
reached index_body s (index_record_alloc true)y ->
Cache y \/ exists before last v,reached index_body s after_storage_mark before /\Cache before /\
evaluate(after_storage_mark,before)=(Some(panSem.Return v),last) /\state_frame y=state_frame last.
Proof.
intros owns Reserve Cache M Key KB Before After Ix R0 At.
assert(Ptr:forall u,Reserve u ->exists h,heap_ptr_at u h).
{ intros u (_ & _ & _ & _ & _ & _ & _ & h & _ & _ & _ & _ & _ & _ & H & _);eauto. }
assert(High:w2n buf+64<=w2n msg).
{ destruct R0 as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & Tf & Fm & _) & _);lia. }
assert(C:Cache s).
{ split;[exact R0|exact(scan_words_scratch s s bs msg buf item ltac:(lia) High eq_refl eq_refl eq_refl (fun _ _=>eq_refl))]. }
assert(Scratch:forall a b,mapped a ->Cache a ->globals b=globals a ->memaddrs b=memaddrs a ->be b=be a ->
(forall z,w2n z+8<=w2n buf \/w2n buf+64<=w2n z ->memory b z=memory a z) ->Cache b).
{ intros a b Ma (Ra & Wa) G D B W;split.
- exact(scan_reservation_scratch a b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item Ma Ra Before After G D B W).
- exact(scan_words_trans s a b bs msg item (Ptr a Ra)Wa(scan_words_scratch a b bs msg buf item ltac:(lia) High G D B W)). }
assert(Frame:forall a b,mapped a ->state_frame b=state_frame a ->Cache a ->Cache b).
{ intros a b Ma E Ca;exact(Scratch a b Ma Ca (f_equal (@globals 64 F) E)(f_equal (@memaddrs 64 F) E)(f_equal (@be 64 F) E)
(fun z _=>f_equal(fun st=>memory st z)E)). }
destruct(scan_allocation_cases s y addr(proj1 M)Key At)as(x & L & Cases).
assert(Base:forall u,Cache u ->runtime_tables_owning u bs tx msg fence first owns).
{ intros u ((_ & _ & _ & _ & _ & _ & R & _) & _).
exact(runtime_table_restriction u bs tx msg fence first _ owns(fun _ _ Z=>or_introl Z)R). }
pose(P:=fun u=>mapped u /\indexed_transaction_address u tx addr /\Cache u).
assert(Px:P x).
{ refine(scan_key_prefix s x buf P M KB _ _ (conj M(conj Ix C)) L).
- intros a b E (Ma & Ia & Ca).
refine(conj _ (conj(indexed_transaction_address_frame a b tx addr E Ia)(Frame a b Ma E Ca))).
change(mapped(state_frame b));rewrite E;exact Ma.
- intros p a b Piece Ma K Ev (_ & Ia & Ca).
destruct(builder_key_piece_frame a b buf p Piece(proj1 Ma)K ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc & Words).
assert(Buf:owns buf 64).
{ left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
pose proof(scratch_keeps_indexed_transaction_address a b bs tx msg fence first owns buf addr (Base a Ca) Buf After Ia D Words)as Ib.
refine(conj Loc(conj(mapped_preserved _ _ _ _ Ev Ma)(conj Ib
(Scratch a b Ma Ca _ D B Words)))).
apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _ (routine_keeps_global_sound k 5) p _ a b _ (proj1 Ma) Ev).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct Px as(Mx & I & Cached).
destruct Cases as[E|(en & fin & before & last & rv & v & Entry & Addr & Run & Exit & At0 & Ev & E)].
{ left;exact(Frame x y Mx E Cached). }
right;exists before,last,v;refine(conj At0(conj _ (conj Ev E))).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mx).
pose proof(Frame x en Mx Entry Cached)as Ce.
apply(Frame fin before (mapped_preserved _ _ _ _ Run Me) Exit).
pose proof(Base en Ce)as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member en bs _ _ account_index_table Block Member)as(xs & q & ys & Eq & (Slot & _) ).
destruct(returning_block_mark en fin bs (table_address q) rv (proj1 Me) Bs Slot Run)as(u & z & ret & key & Eu & Ez & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Eu;exact Me).
apply(Frame z fin (mapped_preserved _ _ _ _ Body Mu) Ez).
destruct(indexed_transaction_address_frame x u tx addr(eq_trans Eu Entry)I)as(aw & Cell & Index).
assert(D:gas_cell u bs 72=Word(table_address q))by(change(gas_cell(state_frame u)bs 72=Word(table_address q));rewrite Eu;exact(proj2 Slot)).
destruct(Frame en u Me Eu Ce)as(Ru & Wu).
destruct(scan_reservation_set u z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item (table_address q) aw addr ret
Mu Ru D Cell Index T K V Body)as(Rz & Wz).
exact(conj Rz(scan_words_trans s u z bs msg item (Ptr u Ru)Wu Wz)).
Qed.
End Qz2685.

Module Qz2686.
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
Import Qzd6b Qz13e7 Qzd62 Qz3 Qzd68 Qz17 Qzefa Qz19b8 Qz1967 Qz1968 Qz67b Qz9fd Qz1654 Qz162 Qz9f7 Qz1444 Qz4b.
Open Scope N_scope.

Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).

Import alignment.

Definition allocation_ready {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64)(wanted:word 64->Prop)(X:word 64->N->Prop):=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) /\
(forall b n,X b n ->segment_apart b n buf 64) /\storage_index_live s hp buf X /\covers_runtime_lookup s bs tx msg owns X /\
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready s hp ix ->forall b n,instance_segments ix b n ->X b n) /\
(forall a,wanted a ->exists b n,X b n /\contained_word b n a).

Theorem allocation_ready_transfer {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
mapped s ->heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
allocation_ready s hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall b n a,X b n ->contained_word b n a ->memory t a=memory s a) ->
(forall st,FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address st)) ->
instance_ready s hp st ->forall b n a,instance_segments st b n ->contained_word b n a ->memory t a=memory s a) ->
allocation_ready t top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X.
Proof.
intros owns M H P Al Span (Bounds & Gap & (st & Named & Size & Live & Sep) & Cover & Dc & Ic & Wc) G Dom Byte Keep StKeep.
assert(Move:forall r,instance_ready s hp r ->(forall b k a,instance_segments r b k ->contained_word b k a ->memory t a=memory s a) ->instance_ready t top r).
{ intros r (Base & W & Wide & R) Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp top _ _ _ (table_lanes r)_ R(proj1 Span) W eq_refl Dom Byte Kept). }
split;[intros b k B;pose proof(Bounds b k B);lia|split;[exact Gap|split]].
- exists st;split;[rewrite G by(cbn;tauto);exact Named|exact(conj Size(conj(Move st Live(StKeep st Named Live))Sep))].
- split;[|split].
+ refine(lookup_coverage_return s t bs tx msg fence first hp top owns X (proj1 Dc) H (proj1 Span) Dom Byte Cover _).
intros os fs ws B T W Gr a Cell;destruct(Cover hp os fs ws H B T W Gr a Cell)as(b & k & J & WordAt);exact(Keep b k a J WordAt).
+ exact(registered_scan_keeps_read_cover s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns X M Dc H P Al Span Cover Ic
(fun k I=>G k ltac:(cbn in I|-*;tauto))Dom Byte Keep).
+ split;[|exact Wc].
destruct Dc as(_ & h & ps & rs & zs & os & fs & ix & Ptr & _ & _ & _ & _ & _ & _ & Name & _ & _ & Ready & _).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
intros q N R;rewrite G,Name in N by(cbn;tauto);injection N as E.
pose proof(Move ix Ready(fun b k a J=>Keep b k a(Ic ix Name Ready b k J)))as Rt.
assert(ix=q)by(exact(reusable_address_unique t top top ix q(fresh_instance_is_reusable t top ix Rt)(fresh_instance_is_reusable t top q R)E)).
subst q;exact(Ic ix Name Ready).
Qed.
End Qz2686.

Module Qz2687.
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
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qz2686 Qz13e7 Qz13e6 Qzd62 Qz319 Qz3 Qz2f5 Qz437 Qzd68 Qz436 Qz22 Qz43d Qz17 Qz9e3 Qz2ff Qz60f Qz13d7 Qz31f Qz7e Qz50 Qzc77 Qz1a3 Qz67b Qz9fd Qz1d Qz13d8 Qz1aa0 Qz1454 Qz162 Qz4b.
Open Scope N_scope.

Local Abbreviation alloc_body:=(index_record_alloc true).
Import panLang.

Definition scan_and_index {F}(s:state 64 F)hp (X:word 64->N->Prop)b len:=
X b len \/exists st,FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address st)) /\
instance_ready s hp st /\instance_segments st b len.

Local Definition witness_member f:=existsb(fun k=>bool_decide(f=k))storage_reader_names.
Local Example storage_witness_frame_keys:
forallb(fun k=>forallb(Qz2f5.entry_ok k witness_member)(functions guestAst) &&keeps_key k witness_member after_storage_mark)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true]=true.
Proof. vm_compute; reflexivity. Qed.
Theorem allocation_ready_suffix input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp nib lower ret X (wanted:word 64->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
heap_ptr_at s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
allocation_ready s hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X ->
(forall b n,scan_and_index s hp X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp /\w2n sponge_frontier<=w2n b /\w2n nib+64<=w2n b) ->
storage_cache_sites s (scan_and_index s hp X) ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
forall y top,state_frame y=state_frame t ->heap_ptr_at y top ->
allocation_ready y top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X.
Proof.
intros owns Decl start Sys At U Pair H Al Low Limit Nib Ready Bounds Cache Run Time y endp Exit Heap.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(declaration_domain guestAst _ s0 Decl)).
pose proof(declaration_base _ _ _ Decl)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(returning_marked_heap_floor after_storage_mark s t(w2n hp)ret (proj1 Ms) eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top & P & Span).
assert(Range:heap_in_range s)by(exists hp;split;[exact H|exact(conj Low(conj Limit Al))]).
destruct(heap_run_post Qz1d.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_storage_mark,s)Root eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Al').
unfold heap_ptr_at in P;rewrite P in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name) in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed & AtKey);exact(run_keeps_key _ _ Closed (after_storage_mark,s)(proj1 Ms)AtKey _ _ Run). }
assert(Words:forall b n a,scan_and_index s hp X b n ->contained_word b n a ->memory t a=memory s a).
{ intros b len a Part W;destruct(Bounds b len Part)as(B & Size & End & Sponge & Nibbles);pose proof W as(L & E).
apply(storage_suffix_input_word input ctxt s0 k sys s t ret nib hp a lower (scan_and_index s hp X) Decl Sys At U Pair H Limit Nib ltac:(lia) ltac:(lia));[exists b,len;auto|exact Cache|exact Run|exact Time]. }
assert(top=endp).
{ change(heap_ptr_at(state_frame y)endp)in Heap;rewrite Exit in Heap;change(heap_ptr_at t endp)in Heap.
unfold heap_ptr_at in Heap;rewrite P in Heap;now injection Heap. }
subst endp.
refine(allocation_ready_transfer s y hp top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X Ms H Heap Al' Span Ready _ _ _ _ _).
- intros name In;rewrite(f_equal(fun z=>FLOOKUP(globals z)name)Exit:FLOOKUP(globals y)name=FLOOKUP(globals t)name);exact(Names name In).
- exact(eq_trans(f_equal (@memaddrs 64 _)Exit)D).
- exact(eq_trans(f_equal (@be 64 _)Exit)Byte).
- intros b n' a J C;exact(eq_trans(f_equal(fun z=>memory z a)Exit)(Words b n' a(or_introl J)C)).
- intros st N R b n' a J C;exact(eq_trans(f_equal(fun z=>memory z a)Exit)(Words b n' a(or_intror(ex_intro _ st(conj N(conj R J))))C)).
Qed.
End Qz2687.

Module Qz2688.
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
Import Qzd6b Qz1cba Qz267b Qzd62 Qz3 Qz2f5 Qz1 Qzd68 Qz2658 Qz17 Qz1458 Qz2ff Qz13d7 Qz7e Qz50 Qz18aa Qz175c Qz67b Qz100d Qz9ae Qz1f2e Qzc31.
Open Scope N_scope.
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).
Import Parameters.


Import Qz267c Qz267d Qz13e2 Qz13e5 Qzd63 Qz46 ProtectedGlobal Qz1a09.

Import Qz2680 Qz2681 Qz2677 Qz994 Qzd66 Qz6b5 Qzdb Qz9fd.
Theorem relocated_scan_path {F}(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ws item:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Cache:=fun u=>marked_cache_packet u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item in
mapped s ->has_word s(strlit "addr")addr ->w2n ws+40<=w2n bs ->
FLOOKUP(globals s)builder_key=Some(ValWord buf) ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
indexed_transaction_address s tx addr ->Cache s ->
reached index_body s after_storage_mark y ->Cache y.
Proof.
intros owns Cache M Key Low KB Before After Ix C At.
assert(Frame:forall a b,mapped a ->state_frame b=state_frame a ->Cache a ->Cache b).
{ intros a b Ma E Ca.
exact(scan_cache_scratch a b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item
Ma Ca Before After Low (f_equal (@globals 64 F) E)(f_equal (@memaddrs 64 F) E)(f_equal (@be 64 F) E)
(fun z _=>f_equal(fun st=>memory st z)E)). }
destruct(scan_mark_origin s y addr(proj1 M)Key At)as(x & en & fin & rv & L & Entry & Addr & Run & Exit).
pose(P:=fun u=>mapped u /\indexed_transaction_address u tx addr /\Cache u).
assert(Px:P x).
{ refine(scan_key_prefix s x buf P M KB _ _ (conj M(conj Ix C)) L).
- intros a b E (Ma & Ia & Ca).
refine(conj _ (conj(indexed_transaction_address_frame a b tx addr E Ia)(Frame a b Ma E Ca))).
change(mapped(state_frame b));rewrite E;exact Ma.
- intros p a b Piece Ma K Ev (_ & Ia & Ca).
destruct(builder_key_piece_frame a b buf p Piece(proj1 Ma)K ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc & Words).
assert(Buf:owns buf 64).
{ left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
pose proof(scratch_keeps_indexed_transaction_address a b bs tx msg fence first owns buf addr (proj1(proj2(proj2 Ca))) Buf After Ia D Words)as Ib.
refine(conj Loc(conj(mapped_preserved _ _ _ _ Ev Ma)(conj Ib
(scan_cache_scratch a b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item Ma Ca Before After Low _ D B Words)))).
apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _ (routine_keeps_global_sound k 5) p _ a b _ (proj1 Ma) Ev).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct Px as(Mx & I & Cached).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mx).
pose proof(Frame x en Mx Entry Cached)as Ce.
apply(Frame fin y (mapped_preserved _ _ _ _ Run Me) Exit).
pose proof(proj1(proj2(proj2 Ce)))as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member en bs _ _ account_index_table Block Member)as(xs & q & ys & Eq & (Slot & _) ).
destruct(returning_block_mark en fin bs (table_address q) rv (proj1 Me) Bs Slot Run)as(u & z & ret & key & Eu & Ez & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Eu;exact Me).
apply(Frame z fin (mapped_preserved _ _ _ _ Body Mu) Ez).
destruct(indexed_transaction_address_frame x u tx addr(eq_trans Eu Entry)I)as(aw & Cell & Index).
assert(D:gas_cell u bs 72=Word(table_address q))by(change(gas_cell(state_frame u)bs 72=Word(table_address q));rewrite Eu;exact(proj2 Slot)).
exact(scan_cache_set u z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item (table_address q) aw addr ret
Mu (Frame en u Me Eu Ce) D Cell Index T K V Body).
Qed.
End Qz2688.

Module Qz2689.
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
Import Qzd6b Qz1cba Qz267b Qzd62 Qz3 Qz2f5 Qz1 Qzd68 Qz2658 Qz17 Qz1458 Qz2ff Qz13d7 Qz7e Qz50 Qz18aa Qz175c Qz67b Qz100d Qz9ae Qz1f2e Qzc31.
Open Scope N_scope.
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).
Import Parameters.


Import Qz267c Qz267d Qz13e2 Qz13e5 Qzd63 Qz46 ProtectedGlobal Qz1a09.
Theorem initial_scan_path {F}(s y:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ws item:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
mapped s ->has_word s(strlit "addr")addr ->sourceBase<=w2n ws ->
FLOOKUP(globals s)builder_key=Some(ValWord buf) ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
Tables s ->indexed_transaction_address s tx addr ->witness_storage_cache s bs ws item ->
reached index_body s after_storage_mark y ->
witness_storage_cache y bs ws item /\Tables y.
Proof.
intros owns Tables M Key Low KB Before After Ts Ix C.
apply(initial_scan_mark s y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ws item M Key Low).
intros x L.
pose(P:=fun u=>Tables u /\indexed_transaction_address u tx addr /\witness_storage_cache u bs ws item).
refine(scan_key_prefix s x buf P M KB _ _ (conj Ts(conj Ix C)) L).
- intros a b E (Ta & Ia & Ca).
refine(conj(registered_scan_tables_frame a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Ta)(conj(indexed_transaction_address_frame a b tx addr E Ia)_)).
change(witness_storage_cache(state_frame b)bs ws item);rewrite E;exact Ca.
- intros p a b Piece Ma K Ev (Ta & Ia & Ca).
destruct(builder_key_piece_frame a b buf p Piece(proj1 Ma)K ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc & Words).
destruct(index_key_registered_scan_tables a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma K Before After Ta Ev)as(Tb & _ & _).
assert(Buf:owns buf 64).
{ left;left;left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
pose proof(scratch_keeps_indexed_transaction_address a b bs tx msg fence first owns buf addr (proj1 Ta) Buf After Ia D Words)as Ib.
refine(conj Loc(conj Tb(conj Ib(cache_regions_frame a b bs bs ws item Ca(N.le_refl _) _ D B _)))).
+ refine(ProtectedGlobal.globals_check_sound (strlit "ws") _ (routine_keeps_global_sound _ 5) p _ a b _ (proj1 Ma) Ev).
destruct Piece as[->|[->| ->]];reflexivity.
+ intros c len z Seg W;apply Words;destruct(cache_regions_fit a bs ws item Low Ca c len Seg)as(_ & _ & End).
unfold contained_word in W;left;lia.
Qed.
End Qz2689.

Module Qz268a.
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
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qz2676 Qz13e7 Qzd62 Qz14e7 Qzd68 Qzc30 Qz19b6 Qzd6c Qz67b Qz9fd Qz1654 Qz1a40 Qz1657 Qz1a33 Qz162 Qz1a25.
Open Scope N_scope.

Import panLang.

(* Unlike the block and transaction rows, access tables can be
   allocated after the storage index. Include their current arrays. *)
Definition storage_warm_regions {F}(s:state 64 F)msg (hp:word 64) ix:=
(forall p k,instance_segments ix p k ->segment_apart msg 176 p k) /\
forall ws q,List.Forall2(represents_block_row s msg)message_access_rows ws ->
List.In q ws ->reusable_instance_ready s hp q ->apart_from(instance_segments q)ix.
End Qz268a.

Module Qz268b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz1eef Qz268a Qz2678 Qz2644 Qz2682 Qz1f39 Qz13e7 Qzd62 Qz1bf9 Qzd68 Qz1a3f Qz19b6 Qz18bb Qz1a58 Qzf0b Qz67b Qz9fd Qz1a40 Qz1657 Qz162 Qz9f7.
Open Scope N_scope.
Import alignment.

Definition warm_index_gap {F}(s:state 64 F)msg:=
forall h st,heap_ptr_at s h ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address st)) ->
instance_ready s h st ->storage_warm_regions s msg h st.

Theorem scan_reservation_seed {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) X sources ws item:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
w2n bs<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
indexed_storage_loop_state s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
storage_index_protected s bs tx buf arr ->warm_index_gap s msg ->
scan_cache_start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item ->
exists st,scan_reservation s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item.
Proof.
intros owns A B T (Base & _ & (Pair & _) & _) Prot Warm Route.
set(High:=fun p k=>instance_segments item p k /\w2n msg+176<=w2n p).
assert(Pack:cache_locations pl bs msg item /\
runtime_tables_owning s bs tx msg fence first High /\
(forall h st,heap_ptr_at s h ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address st)) ->
instance_ready s h st ->w2n arr+128<=w2n(table_address st) ->apart_from(instance_segments st)item) /\
(forall h ix,heap_ptr_at s h ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s h ix ->apart_from High ix) /\
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(cache_registered s bs dir packet X item)).
{ destruct Route as[(Low & _ & _ & _ & Start & Ready)|( (kb & Prefix) & Loc & Live & Index & Reg)].
- destruct Base as(Runtime & h & ps & rs & zs & os & fs & ix & P & D & Bl & Tr & G & Strong & Sep & Name & Width & Lo & R & Apart & Scratch & Safe & Floor & Bound & Regions & (Heat & Extra) & Last).
assert(Loc:forall p k,instance_segments item p k ->w2n pl+64<=w2n p /\w2n p+k<=w2n bs).
{ intros p k Seg;pose proof(ready_segments_above s bs item Ready p k Seg).
destruct Ready as(Base & _ & Str & C);pose proof(table_contents_segments s bs _ _ _ _ C Base Str p k Seg);lia. }
pose proof Runtime as(_ & _ & _ & _ & _ & _ & _ & Bt & Tf & Fm & _).
split;[intros p k J;left;exact(Loc p k J)|split].
+ refine(runtime_table_restriction s bs tx msg fence first owns High _ Runtime).
intros p k (J & L);pose proof(Loc p k J);lia.
+ split;[|split].
* intros hp st H N S LowSt b len p k I J;pose proof(Loc p k J);pose proof(ready_segments_above s hp st S b len I);right;lia.
* intros hp q H N S p k b len (J & L);pose proof(Loc p k J);lia.
* split;[exact Runtime|exists h,ps,rs,zs,os,fs,ix];do 17(split;[assumption|]).
split;[split;[exact Heat|split;[exact Extra|]]|exact Last].
intros p k J;left;exact(proj2(Loc p k J)).
- split;[exact Loc|split;[|split;[|split;[|exact Reg]]]].
+ refine(runtime_table_restriction s bs tx msg fence first _ High _
(cache_owns s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix)).
intros p k (J & _);right;right;exact J.
+ intros h st H N S _ b len p k I;apply(Live b len p k);right;exists h,st;auto.
+ intros h ix H N R p k b len (J & L) I;pose proof(Index h ix H N R p k J L b len I);unfold segment_apart in *;lia. }
destruct Pack as(Loc & Cache & Gap & Index & Runtime & h & ps & rs & zs & os & fs & ix & H & D & Bl & Tr & G & Strong & Sep & Name & Width & Lo & R & Apart & Scratch & Safe & Floor & Bound & Regions & (Heat & (_ & st & Named & Size & Live & Cover) & Far) & Last).
destruct(Prot h os fs st H Bl Tr (fun q I=>proj1(proj1 G q I)) Named Live)as(Low & Away & Buf).
destruct(Warm h st H Named Live)as(Msg & Rows).
pose proof Runtime as(_ & _ & _ & _ & _ & _ & _ & Bt & Tf & Fm & _).
exists st;refine(conj Named(conj Size(conj _ (conj Loc(conj(Gap h st H Named Live Low)(conj _ _)))))).
- intros hp P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;exact Live.
- intros p k [J|(_ & L)];[|unfold segment_apart;lia].
pose proof(ready_segments_above s h st Live p k J).
split;[lia|split;[exact(Away tx 72 p k(or_intror(or_introl(conj eq_refl eq_refl)))J)|]].
exact(conj(Msg p k J)(Buf buf 64 p k(conj eq_refl eq_refl)J)).
- split.
+ assert(Ext:runtime_tables_owning s bs tx msg fence first(fun b n=>owns b n \/instance_segments st b n)).
{ refine(runtime_tables_extend s bs tx msg fence first owns(instance_segments st)Runtime _ _).
* intros hp old fresh warm P Block Tx W Group q I.
assert(hp=h)by(unfold heap_ptr_at in H,P;rewrite H in P;now injection P);subst hp.
apply apart_instances;pose proof(proj1(proj1 Group q I))as Q.
apply in_app_or in I as[J|J];[|exact(Rows warm q W J Q)].
destruct(Prot h old fresh st H Block Tx (fun r L=>proj1(proj1 Group r(in_or_app _ _ _(or_introl L)))) Named Live)as(_ & Peers & _).
intros b len p k S;apply(Peers b len p k);right;right;exists q;auto.
* intros b len I;destruct Live as(BaseSt & _ & Str & C);pose proof(table_contents_segments s h _ _ _ _ C BaseSt Str b len I).
split;[lia|split;[lia|intros hp P;unfold heap_ptr_at in H,P;rewrite H in P;injection P as <-;lia]]. }
refine(runtime_table_restriction s bs tx msg fence first _ _ _ (combine_runtime_regions s bs tx msg fence first _ High Ext Cache)).
intros b len [I|[I|I]];[left;now left|left;now right|now right].
+ exists h,ps,rs,zs,os,fs,ix;do 17(split;[assumption|]).
split;[split;[exact Heat|split]|exact Last].
* intros p k [J|(J & L)];[exact(Cover p k J)|destruct(Far p k J)as[U|(_ & C)];[lia|exact C]].
* intros q N S p k b len [J|J] I;[|exact(Index h q H N S p k b len J I)].
pose proof(Pair h q st H N Named S Live b len p k I J);unfold segment_apart in *;lia.
Qed.
End Qz268b.

Module Qz268c.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz262e Qzcdb Qz3 Qz2f5 Qz2f4 Qz22 Qz99a Qz17 Qz2ff Qz60f Qz9e5 Qz7e Qz12f9 Qz1a3 Qz9fd Qz1d Qz9ae.
Open Scope N_scope.

Local Example world_keys:
keeps_key(strlit "ws")outside_state_init beacon_call_site=true /\
keeps_key(strlit "bs")after_init_name beacon_call_site=true.
Proof. vm_compute;split;reflexivity. Qed.

(* Only identify the global pointers. The cache may have grown since
   initialization, so its original arrays cannot be used at the scan. *)
Theorem system_scan_world input ctxt s0 k sys lower p en bs ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys p en ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->
saved_pair_words Qz1d.entry_call start lower ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
w2n ws+40<=w2n bs /\witness_cache_after_workspaces start ws.
Proof.
intros D start Sys At Cut U P B W.
destruct(placed_cache_at_beacon input ctxt s0 k sys lower D Sys Cut U P)
as(b & h & w & base & bo & item & Root & To & _ & _ & Bs & Older & Work & (Ws & _ & _ & Low & _) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(proj1(path_mapped _ _ _ _ M Root))as Code.
pose proof(reached_trans _ _ _ _ _ _ To At)as Path.
rewrite(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) _ _ _ _ Code (proj1 world_keys) Path)),Ws in W.
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ Code (proj2 world_keys) Path)),Bs in B.
injection W as <-;injection B as <-.
split;[|exact Work].
specialize(Older (table_address item) 88 (or_introl(conj eq_refl eq_refl)));lia.
Qed.
End Qz268c.

Module Qz268d.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qz1a0c Qzd6b Qz6b5 Qzdb Qzc30 Qz1642 Qz9fd Qz1654 Qz2650 Qz889.
Open Scope N_scope.
Lemma warm_peer_header {F}(s t:state 64 F)bs tx msg os fs ws q:
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row s tx)tx_rows fs ->
List.Forall2(represents_block_row s msg)message_access_rows ws ->
List.NoDup(map table_address((os++fs)++ws)) ->
owns_kept(storage_scan_peer s bs tx msg)s t ->
List.In q ws ->unchanged_index_header s t(table_address q).
Proof.
intros Bl Tr Wa ND Peer I a C.
apply(Peer (table_address q)88 a);[|exact C].
left;right;right;right;exists q;split;[reflexivity|split;[reflexivity|split]].
- destruct(bound_row_nth _ _ _ 6%nat account_index_table Bl eq_refl)as(r & At & ((_ & Slot) & _)).
change(gas_cell s bs 72=Word(table_address r))in Slot.
rewrite Slot;intro E;injection E as E.
rewrite map_app in ND;apply(NoDup_app_disj (map table_address(os++fs))(map table_address ws) ND (table_address r)).
+ apply in_map;apply in_or_app;left;eapply List.nth_error_In;exact At.
+ rewrite E;apply in_map;exact I.
- left;exists os,fs,ws;split;[exact Bl|split;[exact Tr|split;[exact Wa|apply in_or_app;now right]]].
Qed.
End Qz268d.

Module Qz268e.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qzd6b Qz13e7 Qzd5f Qzdb Qz18b6 Qzc30 Qzefa Qz843 Qz175c Qz1758 Qz1a0e Qzdea Qzd6c Qz1642 Qzf0b Qz1a34 Qz67b Qz9fd Qz266f Qz1a40 Qz2645 Qz2650 Qz6b0 Qz162 Qz1444 Qz18b3.
Open Scope N_scope.
Definition protected_warm_headers {F}(s:state 64 F)msg ix:=
(forall p k,instance_segments ix p k ->segment_apart msg 176 p k) /\
forall ws q,List.Forall2(represents_block_row s msg)message_access_rows ws ->List.In q ws ->
forall p k,instance_segments ix p k ->segment_apart(table_address q)88 p k.

Lemma protected_scan_peers {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first hp ix owns:
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
88<=w2n bs ->storage_index_protected s bs tx buf arr ->scan_index_separation s bs ->
heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->protected_warm_headers s msg ix ->
apart_from(with_builder_buffer(storage_scan_peer s bs tx msg)buf)ix.
Proof.
intros (Runtime & h & parts & records & zones & old & fresh & ac & H & Dir & B & T & G & Strong & Sep & Name & Width & Start & Ready & Rest)
Low Prot (Pair & _) Hp Named Live (Msg & Warm).
assert(h=hp)by(unfold heap_ptr_at in H,Hp;rewrite Hp in H;now injection H);subst h.
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Runtime Hp)as(os & fs & ws & Bl & Tr & Wa & Gr & _).
assert(Rd:forall q,List.In q(os++fs) ->reusable_instance_ready s hp q).
{ intros q I;exact(proj1(proj1 Gr q (in_or_app _ _ _ (or_introl I)))). }
destruct(Prot hp os fs ix Hp Bl Tr Rd Named Live)as(_ & Away & Buf).
intros b len p k [Peer|Buffer] Seg;[|exact(Buf b len p k Buffer Seg)].
destruct Peer as[Row|(h & q & R & Slot & Piece)].
- destruct(storage_peer_region_cases s bs tx msg os fs ws ac b len Bl Tr Wa Name Row)
as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & -> & -> & _)]]]].
+ pose proof(Away (n2w 88)(w2n bs+80-88)p k(or_introl(conj eq_refl eq_refl))Seg)as E.
unfold segment_apart in *;change(w2n(n2w 88:word 64))with 88 in E;lia.
+ exact(Away tx 72 p k(or_intror(or_introl(conj eq_refl eq_refl)))Seg).
+ exact(Msg p k Seg).
+ exact(Pair hp ac ix Hp Name Named Ready Live _ _ p k(or_introl(conj eq_refl eq_refl))Seg).
+ apply in_app_or in I as[I|I];[apply Away;[right;right;exists q;split;[exact I|left;auto]|exact Seg]|exact(Warm ws q Wa I p k Seg)].
- destruct(bound_row_nth _ _ _ 3%nat (Build_record_table 32 20 24 8)Tr eq_refl)as(src & At & ((_ & Tx) & _)).
change(gas_cell s tx 32=Word(table_address src))in Tx.
assert(I:List.In src(os++fs))by(apply in_or_app;right;eapply List.nth_error_In;exact At).
assert(q=src)by(apply(reusable_address_unique s h hp q src R(Rd src I));congruence);subst q.
apply Away;[right;right;exists src;auto|exact Seg].
Qed.

Import Qz1654 Qz268d Qz268a.
Definition scan_headers {F}(s:state 64 F)msg:=
forall hp ix,heap_ptr_at s hp ->FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->protected_warm_headers s msg ix /\storage_warm_regions s msg hp ix.




Lemma scan_headers_moved {F}(s t:state 64 F)bs tx msg fence first owns buf:
runtime_tables_owning s bs tx msg fence first owns ->scan_headers s msg ->storage_index_moved s t buf ->
owns_kept(storage_scan_peer s bs tx msg)s t ->
(forall spec,List.In spec message_access_rows ->gas_cell t msg(record_offset spec)=gas_cell s msg(record_offset spec)) ->
scan_headers t msg.
Proof.
intros (h & os & fs & ws & H & Al & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Bl & Tr & Wa & Gr & ND & _)
Prev (_ & Move) Peer Words hp ix Hp Named Live.
destruct(Move hp ix Hp Named Live)as(h0 & old & Ptr & Name & R & Addr & Shift & _).
assert(h0=h)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h0.
destruct(Prev h old H Name R)as((M & W) & _ & Whole).
split;split.
- intros b n Seg;destruct(relocated_index_segment t h hp old ix b n Live Addr Shift Seg)as[Was|New];[exact(M b n Was)|left;lia].
- intros warm q Bind I b n Seg.
destruct(bound_row_address_origin s t msg _ _ _ Wa Bind Words q I)as(v & InV & E);rewrite E.
destruct(relocated_index_segment t h hp old ix b n Live Addr Shift Seg)as[Was|New];[exact(W ws v Wa InV b n Was)|left].
destruct(proj1(proj1 Gr v(in_or_app _ _ _ (or_intror InV))))as(L & K & Wide & Rep).
destruct(reusable_table_contents_segments s h _ _ _ _ Rep L Wide (table_address v)88(or_introl(conj eq_refl eq_refl)))as(_ & _ & End);lia.
- intros b n Seg;destruct(relocated_index_segment t h hp old ix b n Live Addr Shift Seg)as[Was|New];[exact(M b n Was)|left;lia].
- intros warm q Bind I Q p k b n J Seg.
destruct(bound_row_address_origin s t msg _ _ _ Wa Bind Words q I)as(v & InV & E).
pose proof(proj1(proj1 Gr v(in_or_app _ _ _ (or_intror InV))))as V.
assert(q=v)by(exact(unchanged_row_header_identity s t h hp v q V Q E
(warm_peer_header s t bs tx msg os fs ws v Bl Tr Wa ND Peer InV))).
subst q.
destruct(relocated_index_segment t h hp old ix b n Live Addr Shift Seg)as[Was|New];[exact(Whole ws v Wa InV V p k b n J Was)|left].
destruct V as(L & K & Wide & Rep).
destruct(reusable_table_contents_segments s h _ _ _ _ Rep L Wide p k J)as(_ & _ & End);lia.
Qed.
End Qz268e.

Module Qz268f.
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
Import Qz14be Qzd6b Qz268e Qz13e7 Qz13e6 Qzd62 Qz146a Qz3 Qz2f5 Qz14e7 Qzd68 Qz436 Qz2673 Qz1a3f Qz99a Qz1453 Qz9e3 Qzb06 Qz13d7 Qz7e Qz12f9 Qz175c Qz19b6 Qz1445 Qz1967 Qz5 Qz67b Qz9fd Qz1d Qz1660 Qz1654 Qz1a40 Qz1657 Qz1454 Qz162 Qze1d Qzc31.
Import Qz19b8 Qz265e.
Open Scope N_scope.

Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Definition beacon_scan_inputs {F}(start en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop (wanted:word 64->Prop)(X:word 64->N->Prop) sources:Prop:=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
scan_headers en msg /\
forall hp r,heap_ptr_at en hp ->retained_read_row en hp bo bo bs r ->
exists ws item,
(forall u hp,reached index_body en after_storage_mark u ->Tables u ->heap_ptr_at u hp ->
exists nib X,FLOOKUP(globals u)nibble_key=Some(ValWord nib) /\
(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp /\w2n sponge_frontier<=w2n b /\w2n nib+64<=w2n b) /\
storage_cache_sites u X /\covers_runtime_lookup u bs tx msg owns X /\
read_covered_scan u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
(forall ix,FLOOKUP(globals u)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready u hp ix ->forall b n,instance_segments ix b n ->X b n) /\
(forall a,wanted a ->exists b n,X b n /\contained_word b n a)) /\
(forall u hp,reached index_body en (index_record_alloc true)u ->Tables u ->heap_ptr_at u hp ->
exists X,(forall b n,X b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) /\
(forall b n,X b n ->segment_apart b n buf 64) /\storage_index_live u hp buf X /\covers_runtime_lookup u bs tx msg owns X /\
read_covered_scan u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
(forall ix,FLOOKUP(globals u)(builder_index_name false)=Some(ValWord(table_address ix)) ->instance_ready u hp ix ->forall b n,instance_segments ix b n ->X b n) /\
(forall a,wanted a ->exists b n,X b n /\contained_word b n a)) /\
(forall before mid q,reached index_body en after_storage_mark before ->retained_read_row before mid bo bo bs q ->
table_address q=table_address r ->storage_cache_sites before(retained_read_regions bs q)) /\
sourceBase<=w2n ws /\
witness_storage_cache en hp ws item /\
(w2n ws+40<=w2n bs /\scan_cache_separated en hp bs tx arr buf msg dir packet X (scan_live_regions en sources) r item) /\
witness_cache_after_workspaces start ws.

Theorem beacon_scan_sites {F}(start mid en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X sources:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
code start=guest_table ->reached Qz1d.entry_call start storage_outer_tail mid ->
reached storage_outer_tail mid index_body en ->88<=w2n bs ->
indexed_storage_loop_state en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
storage_index_protected en bs tx buf arr ->
beacon_scan_inputs start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X sources ->
scoped_storage_sites start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X (scan_live_regions en sources).
Proof.
intros owns Code Root Hit Low (Reg & Cov & Sep & Floor) Prot (Warm & Inputs) hp r ix H Ret Name Size Live.
destruct(storage_index_caller start mid en Code Root Hit)as(caller & addr & slot & _ & _ & _ & A & S & _).
destruct(Inputs hp r H Ret)as(ws & item & Suffix & Alloc & Sites & WsLow & WC & (Before & Safe) & Work).
exists addr,slot,ws,item.
refine(conj A(conj S(conj Suffix(conj Alloc(conj Sites(conj WsLow(conj WC(conj (conj Before Safe)(conj _ (conj Work _)))))))))).
- intros b len p w Seg Piece.
pose proof(ready_segments_above en hp ix Live b len Seg).
pose proof(Floor hp ix H Name Live).
destruct Safe as[Bound|(_ & _ & _ & Cover & _)].
+ right;specialize(Bound p w Piece);lia.
+ exact(Cover b len ltac:(lia)(or_introl(or_intror(ex_intro _ hp(ex_intro _ ix(conj H(conj Name(conj Live Seg)))))))p w Piece).
- exact(protected_scan_peers en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first hp ix owns
(registered_scan_with_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg) Low Prot Sep H Name Live(proj1(Warm hp ix H Name Live))).
Qed.
End Qz268f.

Module Qz2690.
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
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz14be Qzd6b Qz6b5 Qz13e7 Qzd62 Qz14e9 Qz14f3 Qz3 Qz14e7 Qzd68 Qz46 Qzc30 Qzd63 Qzefa Qz19b8 Qz19b6 Qz1967 Qzdea Qzd6c Qz67b Qz9fd Qz1657 Qz1599 Qz162 Qz9f7 Qz889 Qz1444.
Open Scope N_scope.

Import panLang.
Import Qz2676 Qz1654 Qzd5f.

(* The extra intervals end before the witness cache and the storage index.
   Keep the same scan observations when a later call needs a low word. *)
Definition scan_prefix (pl:word 64) (lo:N) (p:word 64) (len:N):=
lo<=w2n p /\len=24 /\w2n p+24<=w2n pl+64.

Lemma scan_prefix_apart pl lo r (X:word 64->N->Prop):
(forall p k,instance_segments r p k ->w2n pl+64<=w2n p) ->
apart_from X r ->apart_from (fun p k=>X p k \/scan_prefix pl lo p k)r.
Proof.
intros Hi Old p k b n [H|H] B;[exact(Old p k b n H B)|].
left;unfold scan_prefix in H;pose proof(Hi b n B);lia.
Qed.
Local Lemma extend_reads {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(X Y:word 64->N->Prop):
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->(forall b len,X b len ->Y b len) ->
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns Y.
Proof.
intros(Tables & h0 & parts & records & zones & old & fresh & index & H0 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Heat0 & DirCover) & IX)Sub.
split;[exact Tables|exists h0,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|intros b len P;exact(Sub b len(DirCover b len P))]|exact IX].
Qed.
Lemma scan_prefix_frame {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) P (lo:N) (wanted:word 64->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n bs<=floor ->heap_ptr_at s hp ->
scan_region_property s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop P ->
88<=lo ->lo<=w2n pl ->w2n bs<=w2n hp ->
(forall a,wanted a ->system_early_catalog_cells pl bo a \/scan_prefix pl lo a 24) ->
(forall Y,P Y ->P (fun p k=>Y p k \/scan_prefix pl lo p k)) ->
exists X,P X /\
(forall b len,X b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\lo<=w2n b /\segment_apart b len buf 64) /\
covers_runtime_lookup s bs tx msg owns X /\
read_covered_scan s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\
(forall ix,FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s hp ix ->forall b n,instance_segments ix b n ->X b n) /\
(forall a,wanted a ->exists b n,X b n /\contained_word b n a).
Proof.
intros owns L A B O K T F0 Hp PropY Base Low Top Widen Extend.
destruct(scan_region_frame s hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop P
L A B O K T F0 Hp PropY)as(Y & PY & Bounds & Look & RC & Ix & Early).
exists(fun p k=>Y p k \/scan_prefix pl lo p k);split;[exact(Extend Y PY)|].
split.
- intros p k [C|C].
+ destruct(Bounds p k C)as(H & I & J & D & E);exact(conj H(conj I(conj J(conj (N.le_trans _ _ _ Low D) E)))).
+ unfold scan_prefix in C;repeat split;try lia;left;lia.
- split.
+ intros h os fs ws H R S U G a Rg.
destruct(Look h os fs ws H R S U G a Rg)as(b & k & J & V).
exists b,k;exact(conj(or_introl J)V).
+ split;[exact(extend_reads s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y (fun p k=>Y p k \/scan_prefix pl lo p k) RC (fun b len C=>or_introl C))|].
split;[intros r N R p k B0;left;exact(Ix r N R p k B0)|].
intros a W;destruct(Widen a W)as[H|H].
* destruct(Early a H)as(b & k & J & V);exists b,k;exact(conj(or_introl J)V).
* exists a,24;split;[right;exact H|unfold contained_word;lia].
Qed.
End Qz2690.

Module Qz2691.
Import Qz2679 Qz266e Qz211a.
Import Qz2685 Qz2682 Qz2686 Qz2687 Qz9f7.
Import Qz2688 Qz2678.
Import Qz22 Qz2689 Qz2658 Qz13e5 Qz1 Qz17 Qz2ff.
Import Qz2677.
Import Qz268b.
Import Qz2675 Qzdfe Qz9ec Qz1a11.
Import Qz268c.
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
Import Qz14be Qzd6b Qz268e Qz13e7 Qz13e6 Qzd62 Qz146a Qz3 Qz2f5 Qz14e7 Qzd68 Qz436 Qz2673 Qz1a3f Qz99a Qz1453 Qz9e3 Qzb06 Qz13d7 Qz7e Qz12f9 Qz175c Qz19b6 Qz1445 Qz1967 Qz5 Qz67b Qz9fd Qz1d Qz1660 Qz1654 Qz1a40 Qz1657 Qz1454 Qz162 Qze1d Qzc31.
Import Qz19b8 Qz265e.
Open Scope N_scope.

Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Import Qz1a3 Qz6b5 Qz67b Qz2676 Qz1599 Qz1f31 Qz268f Qzea5 Qz1830 Qz9ff Qz60f Qzf0b Qz1642 Qzefa Qzd6c Qz1444 Qzdea Qz1758 Qzd5f Qz4b Qzdb Qz162.
Lemma retained_scan_cover {F}(s:state 64 F)hp bs tx msg pl bo owns dir parts records zones ix fence first mid q:
runtime_tables_owning s bs tx msg fence first owns ->heap_ptr_at s hp ->
retained_read_row s mid bo bo bs q ->
forall b len,retained_read_regions bs q b len ->
scan_read_regions s hp bs tx msg pl bo owns dir parts records zones ix b len.
Proof.
intros R H (_ & (_ & Field) & _ & _ & _ & Ready & _) b len [B|Seg];[left;exact B|].
destruct(runtime_group_snapshot s bs tx msg fence first hp owns R H)as(os & fs & ws & Bl & Tr & Wa & Gr & _).
destruct(bound_row_nth _ _ _ 6%nat account_index_table Bl eq_refl)as(dst & Ar & ((_ & Dst) & _)).
change(gas_cell s bs 72=Word(table_address dst))in Dst.
assert(J:List.In dst((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;eapply List.nth_error_In;exact Ar).
assert(q=dst)by(apply(reusable_address_unique s mid hp q dst Ready(proj1(proj1 Gr dst J)));congruence);subst q.
do 7 right;exists os,fs,ws,dst;auto 8.
Qed.

Definition beacon_scan_body {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) X sources:=
exists ws item,scan_cache_geometry en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item.

Import Qz2690 Qz891 Qz436.

Definition scan_words {F}(start:state 64 F) pl bo (a:word 64):=
system_early_catalog_cells pl bo a \/
(w2n a+24<=w2n pl+64 /\w2n sponge_frontier<=w2n a /\
forall nib,FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n a).

Lemma widen_reserved {F}(s:state 64 F)h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item lo:
w2n pl+64<=w2n bs ->w2n bs<=w2n arr ->heap_ptr_at s h ->
scan_reservation s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
w2n bs<=w2n h /\
(forall Y,storage_index_live s h buf Y /\apart_from Y item /\apart_from(instance_segments st)item ->
storage_index_live s h buf (fun p k=>Y p k \/scan_prefix pl lo p k) /\
apart_from (fun p k=>Y p k \/scan_prefix pl lo p k)item /\apart_from(instance_segments st)item).
Proof.
intros PL BA H (N & _ & S & Loc & _ & Order & (hp & _ & _ & _ & P & _ & _ & Bt & Tf & Fm & Mf & Fh & _) & _).
assert(hp=h)by(unfold heap_ptr_at in H,P;rewrite H in P;now injection P);subst hp.
split;[lia|].
intros Y ((q & Name & Size & Ready & Away) & Old & Gap).
assert(st=q)by(apply(reusable_address_unique s h h st q(fresh_instance_is_reusable s h st(S h H))(fresh_instance_is_reusable s h q Ready));rewrite Name in N;now injection N).
subst q;split.
- exists st;split;[exact Name|split;[exact Size|split;[exact Ready|]]].
intros b len p k [[I|I]|I] J.
+ exact(Away b len p k (or_introl I) J).
+ left;unfold scan_prefix in I;pose proof(Order p k(or_introl J));lia.
+ exact(Away b len p k (or_intror I) J).
- split;[apply(scan_prefix_apart pl lo item Y);[|exact Old]|exact Gap].
intros p k Seg;specialize(Loc p k Seg);lia.
Qed.
Theorem scan_inputs_of_operations input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let root:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start root sys ->reached root sys index_body en ->
lower<=clock(snd(evaluate(root,sys))) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n arr+128<=floor ->
storage_key_order bs tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->
account_scan_workspace en bs tx buf arr msg (add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop) X ->
FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
(exists addr,has_word en(strlit "addr")addr /\indexed_transaction_address en tx addr) ->
storage_index_protected en bs tx buf arr ->builder_storage_peer_facts en bs bo buf(storage_iterator_segments sources) ->
indexed_storage_loop_state en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first
(add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop) X ->
(scan_headers en msg /\beacon_scan_body en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources) ->
beacon_scan_inputs start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop (scan_words start pl bo) X sources.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K ArrFloor Ord KeyBound Workspace KB (addr & Key & ArgIx) Prot Peers LoopU (Heads & ws & item & Geometry).
split;[exact Heads|].
intros hp r H Ret.
assert(World:FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws)).
{ destruct Geometry as[(_ & W & _)|((h0 & _ & W & _) & _)];exact W. }
assert(Cut:lower<=clock sys).
{ destruct(evaluate(root,sys))as[result last]eqn:E;cbn[snd]in Time;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(system_scan_world input ctxt s0 k sys lower index_body en bs ws D Sys At Cut U Pair (proj1 Ret)World)as(End & Work).
assert(LowWs:sourceBase<=w2n ws)by(pose proof(proj1 Work)as StartWs;change(w2n sponge_frontier)with 2701132496 in StartWs;unfold sourceBase;lia).
pose proof(scan_cache_geometry_start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item hp r LowWs End Ord ltac:(lia) Prot Peers H Ret Geometry)as Route.
destruct(scan_reservation_seed en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item ltac:(lia) A K LoopU Prot (fun h q P N R=>proj2(Heads h q P N R)) Route)as(st & Res).
pose proof(registered_scan_with_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 LoopU))as Initial.
assert(Floor:w2n bs<=floor)by lia.
assert(L:88<=w2n pl)by(change(w2n sponge_frontier)with 2701132496 in Front;lia).
destruct(scan_cache_start_split en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item Route)as(Entry & Cases).
destruct(scan_cache_at_entry en hp bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item r Workspace Ord KeyBound ltac:(lia) ArrFloor A K H Ret Entry)as(WC & Safe).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Me.
pose proof Work as(_ & _ & _ & nib & N & _).
pose proof(Nib nib N)as N0.
set(low:=N.max(w2n nib+64)(w2n sponge_frontier)).
assert(LL:88<=low)by(unfold low;change(w2n sponge_frontier)with 2701132496;lia).
assert(LP:low<=w2n pl)by(unfold low;lia).
assert(Wide:forall a,scan_words start pl bo a ->system_early_catalog_cells pl bo a \/scan_prefix pl low a 24).
{ intros a [I|(Hi & Sp & Lo)];[now left|right;unfold scan_prefix,low;specialize(Lo nib N);lia]. }
assert(LocAll:forall p k,instance_segments item p k ->w2n pl+64<=w2n p).
{ pose proof Res as(_ & _ & _ & Loc & _ & _ & (hp1 & _ & _ & _ & _ & _ & _ & Bt & Tf & Fm & _) & _).
intros p k0 J;specialize(Loc p k0 J);lia. }
assert(Cache:forall u,reached index_body en after_storage_mark u ->
exists h,heap_ptr_at u h /\witness_storage_cache u h ws item /\
scan_region_property u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(fun Y=>apart_from Y item)).
{ intros u Hit;destruct Cases as[(Early & Cold)|Moved].
- assert(Low:sourceBase<=w2n ws)by(unfold sourceBase;change(w2n sponge_frontier)with 2701132496 in Front;lia).
destruct(initial_scan_path en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ws item Me Key Low KB ltac:(lia) K Initial ArgIx Cold Hit)as(C & Tables).
exact(initial_marked_cache_cover u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item PL B O A K Floor L Early C Tables).
- exact(marked_cache_cover u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop ws item PL B O A K Floor (relocated_scan_path en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ws item Me Key End KB ltac:(lia) K ArgIx Moved Hit)). }
exists ws,item;split;[|split;[|split;[|split;[pose proof(proj1 Work)as Low;change(w2n sponge_frontier)with 2701132496 in Low;unfold sourceBase;lia|exact(conj WC(conj(conj End Safe)Work))]]]].
- intros u h Hit Tables Hu.
destruct(Cache u Hit)as(top & Ptr & Ready & Regions).
assert(top=h)by(unfold heap_ptr_at in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof(proj1 Tables)as(top & _ & _ & _ & P0 & _ & _ & Bt0 & Tf0 & Fm0 & Mf0 & Fh0 & _).
assert(top=h)by(unfold heap_ptr_at in P0,Hu;rewrite Hu in P0;now injection P0);subst top;clear P0.
destruct(scan_prefix_frame u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ low (scan_words start pl bo) L PL B O A K Floor Hu Regions LL LP ltac:(lia) Wide (fun Y=>scan_prefix_apart pl low item Y LocAll))
as(Y & Away & Bounds & Look & RC & Ix & Early).
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark u D Sys Site)as Eq.

unfold low in Bounds;exists nib,Y;split;[now rewrite Eq|split;[intros b len C;pose proof(Bounds b len C);lia|split;[|exact(conj Look(conj RC(conj Ix Early)))]]].
destruct(proj1 Tables)as(top & os & fs & ws0 & Ptr & _ & Limit & _).
assert(top=h)by(unfold heap_ptr_at in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
exact(cache_sites_from_owned_storage input ctxt s0 k sys u h ws item lower Y D Sys Site U Pair Hu Limit Work Ready Away
(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Site))).
- intros u h Hit Tables Hu.
destruct(reserved_scan_path en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia) K ArgIx Res Hit)
as[(Here & _)|(before & last & v & Seen & (Before & _) & Run & Exit)].
+ destruct(widen_reserved u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item low PL ltac:(lia) Hu Here)as(TopLow & Widen).
destruct(scan_prefix_frame u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ low (scan_words start pl bo) L PL B O A K Floor Hu
(reserved_scan_cover u h bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Hu Here) LL LP TopLow Wide Widen)
as(Y & (Live & _) & Bounds & Look & RC & Ix & Early).
exists Y;split;[intros b len C;pose proof(Bounds b len C);lia|split;[intros b len C;exact(proj2(proj2(proj2(proj2(Bounds b len C)))))|exact(conj Live(conj Look(conj RC(conj Ix Early))))]].
+ destruct(Cache before Seen)as(top & Ptr & Ready & _).
destruct(widen_reserved before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item low PL ltac:(lia) Ptr Before)as(TopLow & Widen).
destruct(scan_prefix_frame before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop _ low (scan_words start pl bo) L PL B O A K Floor Ptr
(reserved_scan_cover before top bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item L PL B O A K Floor Ptr Before) LL LP TopLow Wide Widen)
as(Y & (Live & Away & Gap) & Bounds & Look & RC & Ix & Early).
destruct Before as(Named & Size & St & Loc & _ & Order & (hp0 & _ & _ & _ & P & Al & Lim & Bt & Tf & Fm & Mf & Fh & _) & _).
assert(hp0=top)by(unfold heap_ptr_at in Ptr,P;rewrite Ptr in P;now injection P);subst hp0.
specialize(St top Ptr).
assert(Parts:forall b len,scan_and_index before top Y b len ->Y b len \/instance_segments st b len).
{ intros b len [C|(q & Nq & Rq & S)];[now left|right].
assert(st=q)by(apply(reusable_address_unique before top top st q(fresh_instance_is_reusable before top st St)(fresh_instance_is_reusable before top q Rq));rewrite Nq in Named;now injection Named).
now subst q. }
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Site.
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Site)as Eq.

pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Site))as Clock.
assert(Low:sourceBase<=w2n top)by(unfold sourceBase;change(w2n sponge_frontier)with 2701132496 in Front;lia).
unfold low in Bounds;exists Y;refine(allocation_ready_suffix input ctxt s0 k sys before last bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop top nib lower v Y (scan_words start pl bo)
D Sys Site U Pair Ptr Al Low Lim ltac:(now rewrite Eq) _ _ _ Run _ u h Exit Hu).
* split;[intros b len C;pose proof(Bounds b len C);lia|split;[intros b len C;exact(proj2(proj2(proj2(proj2(Bounds b len C)))))|exact(conj Live(conj Look(conj RC(conj Ix Early))))]].
* intros b len C;destruct(Parts b len C)as[J|J];[pose proof(Bounds b len J);lia|].
destruct St as(Base & _ & Str & R).
pose proof(table_contents_segments before top _ _ _ _ R Base Str b len J).
pose proof(Order b len(or_introl J));lia.
* refine(cache_sites_from_owned_storage input ctxt s0 k sys before top ws item lower _ D Sys Site U Pair Ptr Lim Work Ready _ Clock).
intros b len p w C J;destruct(Parts b len C)as[T|T];[exact(Away b len p w T J)|exact(Gap b len p w T J)].
* rewrite Run in Clock;exact Clock.
- intros u mid q Hit Row Eq.
destruct(Cache u Hit)as(h & Hu & Ready & Runtime & top & ps & rs & zs & os & fs & ix & Ptr & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Start & R & Apart & Scratch & Safe0 & Fl & Bound & Reg & (Heat & Protect) & Last).
assert(top=h)by(unfold heap_ptr_at in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof Runtime as(top & os0 & fs0 & ws0 & Ptr & _ & Limit & _).
assert(top=h)by(unfold heap_ptr_at in Ptr,Hu;rewrite Hu in Ptr;now injection Ptr);subst top;clear Ptr.
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
refine(cache_sites_from_owned_storage input ctxt s0 k sys u h ws item lower _ D Sys Site U Pair Hu Limit Work Ready _
(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Site))).
intros b len p w C J;apply(Protect ix Name R b len p w);[|exact J].
exact(retained_scan_cover u h bs tx msg pl bo _ dir ps rs zs ix fence first mid q Runtime Hu Row b len C).
Qed.
End Qz2691.

Module Qz2692.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz20dc Qz1f40 Qz2643 Qz25eb Qz2691 Qz1f39 Qz13e7 Qzd62 Qz14f3 Qzdb Qz3 Qz19fe Qzd68 Qz46 Qz2673 Qz1a3f Qz183 Qz60f Qz13d7 Qz7e Qz12f9 Qz1a27 Qz19b6 Qzf0b Qz67b Qz9fd Qz1d Qz1a11 Qz1654 Qz162 Qz9f7 Qz4b Qzc31.
Open Scope N_scope.
Import alignment.

Import Parameters.

(* Between storage calls we only need the cells and an upper bound for
   the arrays. The named global and the current frontier are recovered
   when a lookup is reached. *)
Definition scan_cache_data {F}(s:state 64 F) ws bs pl msg (X:word 64->N->Prop) item:=
w2n pl+64<=w2n ws /\cache_placed s ws bs /\
leaf_table_slot s ws 32(table_address item) /\table_bytes item=32 /\
w2n ws+40<=w2n(table_address item) /\(exists h,instance_ready s h item) /\
cache_locations pl bs msg item /\forall b len,scan_high_arrays msg item b len ->X b len.

Lemma scan_cache_data_kept {F}(s t:state 64 F)ws bs pl msg X item:
88<=w2n pl ->memaddrs t=memaddrs s ->be t=be s ->
owns_kept X s t ->(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->
scan_cache_data s ws bs pl msg X item ->scan_cache_data t ws bs pl msg X item.
Proof.
intros Low Dom Byte Keep Early (PW & Placed & (D & Slot) & Size & Older & (h & L & W & Wide & Live) & Loc & High).
pose proof Placed as(lo & hi & Min & Forest).
pose proof Forest as(tab & bound & kinds & live & child & At & End & _).
unfold gas_cell in Slot;rewrite Slot in At;injection At as <-.
split;[exact PW|split].
- exists lo,hi;split;[exact Min|].
refine(cache_bounded_frame s t ws bs lo hi _ Forest Slot Older _).
intros a A B;apply Early;lia.
- split;[split;[now rewrite Dom|unfold gas_cell;rewrite Early;[exact Slot|rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia]]|].
refine(conj Size(conj Older(conj _ (conj Loc High)))).
exists h;refine(conj L(conj W(conj Wide _))).
refine(table_contents_frame s t h h _ _ _ (table_lanes item)_ Live(N.le_refl _)W eq_refl Dom Byte _).
intros b len a J C;destruct(Loc b len J)as[(P & E)|A].
+ unfold contained_word in C;apply Early;lia.
+ exact(Keep b len a(High b len(conj J A))C).
Qed.

Lemma scan_cache_data_ready {F}(s:state 64 F)ws bs pl msg X item (top:word 64):
scan_cache_data s ws bs pl msg X item ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
w2n bs<=w2n top ->(forall b len,X b len ->w2n b+len<=w2n top) ->
witness_storage_cache s top ws item.
Proof.
intros (_ & _ & Slot & Size & Older & (h & L & W & Wide & Min & Ak & An & Ao & End & Shape) & Loc & High) Name Fit Bound.
refine(conj Name(conj Slot(conj Size(conj Older(conj L(conj W(conj Wide(conj Min(conj Ak(conj An(conj Ao(conj _ Shape)))))))))))).
set(a:=table_arrays_at item).
assert(J:instance_segments item(array_order a)((array_capacity a+1)*8))by(right;right;right;auto).
destruct(Loc _ _ J)as[(_ & E)|A];[exact(N.le_trans _ _ _ E Fit)|exact(Bound _ _ (High _ _ (conj J A)))].
Qed.

Import SourceSemantics.

Lemma scan_data_writer {F}(s t:state 64 F)ws bs pl msg tx buf arr owns X item:
w2n bs<=w2n arr+128 ->88<=w2n pl ->
memaddrs t=memaddrs s ->be t=be s ->owns_kept X s t ->
account_scan_workspace s bs tx buf arr msg owns X ->
scan_cache_data s ws bs pl msg X item ->scan_cache_data t ws bs pl msg X item.
Proof.
intros A L D B Keep (_ & _ & Prefix & _).
refine(scan_cache_data_kept s t ws bs pl msg X item L D B Keep _).
intros a Start End;apply(Keep _ _ a Prefix);unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.

Lemma scan_data_loop {F}(s:state 64 F)ws bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X item h:
indexed_storage_loop_state s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
scan_cache_data s ws bs pl msg X item ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
heap_ptr_at s h ->witness_storage_cache s h ws item.
Proof.
intros ((Runtime & top & ps & rs & zs & os & fs & ix & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
(_ & (origin & registry & regions & ((_ & XS & _) & _) & _) & _) & _) & _) Data Name H.
assert(top=h)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst top.
destruct Runtime as(h0 & _ & _ & _ & P & _ & _ & Bt & Tf & Fm & Mf & Fh & _).
assert(h0=h)by(unfold heap_ptr_at in P,H;rewrite H in P;now injection P);subst h0.
refine(scan_cache_data_ready s ws bs pl msg X item h Data Name ltac:(lia) _).
intros b len I;exact(proj1(proj2(proj2(XS b len I)))).
Qed.




Theorem scan_data_entry {F}(s:state 64 F)ws bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) X sources item:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
indexed_storage_loop_state s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
scan_cache_data s ws bs pl msg X item ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
(forall p k,scan_high_arrays msg item p k ->
(forall b len,scan_live_regions s sources b len ->segment_apart b len p k) /\
forall h ix,heap_ptr_at s h ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s h ix ->forall b len,instance_segments ix b len ->segment_apart b len p k) ->
((exists p k,scan_high_arrays msg item p k) ->
runtime_tables_owning s bs tx msg fence first(scan_high_arrays msg item) /\
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun h ps rs zs=>indexed_storage_scan_ownership X s dir packet h ps rs zs /\
forall p k,scan_high_arrays msg item p k ->catalog_protected_region ps rs zs p k)) ->
beacon_scan_body s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Proof.
intros owns Loop Data Name Gap More.
pose proof Data as(PW & _ & _ & _ & _ & _ & Loc & High).
exists ws,item;destruct(classic(exists p k,scan_high_arrays msg item p k))as[SomeHigh|NoneHigh].
- destruct(More SomeHigh)as(Rt & Runtime & h & ps & rs & zs & os & fs & ix & H & D & Bl & Tr & G & Strong & Sep & Index & Width & Lo & R & Apart & Scratch & Safe & Floor & Bd & Regions & (Heat & Reg & Protect) & Last).
right;split;[exists h;exact(conj H(scan_data_loop s ws bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X item h Loop Data Name H))|].
refine(conj Loc(conj Rt(conj Gap(conj Runtime _)))).
exists h,ps,rs,zs,os,fs,ix;do 17(split;[assumption|]).
split;[split;[exact Heat|split;[exact Reg|]]|exact Last].
intros p k J;destruct(Loc p k J)as[(_ & E)|A];[now left|right].
exact(conj(High p k(conj J A))(Protect p k(conj J A))).
- left;split;[exact PW|].
refine(scan_cache_data_ready s ws bs pl msg (fun _ _=>False)item bs _ Name (N.le_refl _) ltac:(intros b k K0;contradiction)).
destruct Data as(_ & Placed & Slot & Width & Older & Live & _).
refine(conj PW(conj Placed(conj Slot(conj Width(conj Older(conj Live(conj Loc _))))))).
intros p k J;apply NoneHigh;exists p,k;exact J.
Qed.

Import Qz50.
Lemma scan_data_frame {F}(s t:state 64 F)ws bs pl msg X item:
88<=w2n pl ->state_frame t=state_frame s ->
scan_cache_data s ws bs pl msg X item ->scan_cache_data t ws bs pl msg X item.
Proof.
intros Low E;refine(scan_cache_data_kept s t ws bs pl msg X item Low
(f_equal (@memaddrs 64 F) E)(f_equal (@be 64 F) E) _ _).
- intros b len a _ _;exact(f_equal(fun z=>memory z a)E).
- intros a _ _;exact(f_equal(fun z=>memory z a)E).
Qed.
End Qz2692.

Module Qz2693.
Import Qz5f7.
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
Import Parameters SourceSemantics.

Import Parameters.
Import SourceSemantics.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import list.
Import finite_map alist.
Import Base.
Import SourceSemantics Parameters.
Import Qz2a0 Qz2692 Qz25eb Qz13e6 Qz13e2 Qz145c Qz13e5 Qz3 Qz19fe Qz1 Qz68d Qz191 Qz17 Qz1458 Qz2ff Qz7e Qz50 Qzc2c Qz5 Qz49 Qz67b Qz131.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation get_body:=(function_body guestFn_get_pre_tx_storage).
Local Abbreviation index_body:=(function_body guestFn_idx_start_storage).
Section Completed.
Context {F:Type}(en:state 64 F)(addr buf:word 64).
Hypothesis M:mapped en.
Hypothesis Fit:w2n buf+64<=dimword 64.
Definition cache_scratch_frame (s t:state 64 F):=
memaddrs t=memaddrs s /\be t=be s /\
forall a,w2n a+8<=w2n buf \/w2n buf+64<=w2n a ->memory t a=memory s a.
Definition index_exit (t:state 64 F) rv:=
exists u last,reached index_body en (index_record_alloc true)u /\has_word u(strlit "kb")buf /\
evaluate(index_record_alloc true,u)=(Some(panSem.Return rv),last) /\state_frame t=state_frame last /\clock t=clock last.
Local Definition complete p:=forall s t rv,reached index_body en p s ->
has_word s(strlit "addr")addr ->has_word s(strlit "kb")buf ->
evaluate(p,s)=(Some(panSem.Return rv),t) ->cache_scratch_frame s t \/index_exit t rv.

Local Lemma complete_key p q:index_key_piece p ->falls_through p=true ->complete q ->complete(Seq p q).
Proof.
intros Piece Fall Next s t rv At A K Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_sequence _ _ _ _ _ Fall Run)as(u & Put & Tail).
destruct(builder_key_piece_frame s u buf p Piece(proj1 Ms)K Fit Put)as(Loc & Around).
destruct(Next u t rv(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put))
ltac:(unfold has_word;rewrite Loc;exact A) ltac:(unfold has_word;rewrite Loc;exact K) Tail)as[(D & B & Keep)|Done];[left|now right].
destruct(evaluate_invariants _ _ _ _ Put)as(Dom & _ & Byte & _).
split;[now rewrite D|split;[now rewrite B|intros a J;rewrite(Keep a J);exact(Around a J)]].
Qed.

Local Lemma complete_lookup retshape args g e:
complete(DecCall(strlit "m")retshape(strlit "htab_get")args(Seq(If g(panLang.Return e)Skip)(builder_read_bind true))).
Proof.
intros s t rv At A K Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At Run)as(vs & body & ls & rt & val & mid & last & Args & Look & Enter & Get & Post & Tail & Exit & Cl).
rewrite(proj1 Ms)in Look;lookup_merge_table_body Look(function_body guestFn_htab_get).
pose proof(get_return_frame(set_locals ls(dec_clock s))mid val(proj1 Ms)Get)as Frame.
lazymatch type of Tail with evaluate(_,?x)=_=>set(pre:=x)in * end.
assert(Fr:state_frame pre=state_frame s)by exact Frame.
assert(Same:forall a,memory pre a=memory s a)by(intro a;exact(f_equal(fun x=>memory x a)Fr)).
destruct(index_skipped_or_returned _ _ _ _ _ _ _ _ Post Tail)as[Hit|(Visit & Body)].
- left;pose proof(eq_trans Exit(eq_trans Hit Fr))as E.
exact(conj(f_equal (@memaddrs 64 F)E)(conj(f_equal (@be 64 F)E)(fun z _=>f_equal(fun a=>memory a z)E))).
- right.
assert(Loc:forall n,n<>strlit "m" ->FLOOKUP(locals pre)n=FLOOKUP(locals s)n).
{ intros n Ne;unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
destruct(builder_after_getter true index_body en pre last addr buf rv(proj1 M)Visit
ltac:(unfold has_word;rewrite Loc by discriminate;exact A)
ltac:(unfold has_word;rewrite Loc by discriminate;exact K) Body)
as(g0 & mid0 & u & z & val0 & _ & _ & _ & _ & AtU & _ & KB & Alloc & Ez & Cz & _).
exists u,z;exact(conj AtU(conj KB(conj Alloc(conj(eq_trans Exit Ez)(eq_trans Cl Cz))))).
Qed.

Theorem scan_completed t rv:
has_word en(strlit "addr")addr ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
evaluate(index_body,en)=(Some(panSem.Return rv),t) ->
cache_scratch_frame en t \/index_exit t rv.
Proof.
intros Addr Key Run.
pose proof(reached_root index_body en)as At.
destruct(returning_declaration _ _ _ _ _ _ _ _ _ At Run)as(x & last & Read & _ & Visit & Tail).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w & z & R & E & Final).
rewrite Read in R;injection R as <-;rewrite Tail in E;injection E as <-.
change(FLOOKUP(globals en)builder_key=Some x)in Read;rewrite Key in Read;injection Read as <-.
assert(Ex:state_frame t=state_frame last)by(rewrite Final;reflexivity).
assert(Cl:clock t=clock last)by(rewrite Final;reflexivity).
lazymatch type of Tail with evaluate(?q,?st)=_=>assert(P:complete q);
[|destruct(P st last rv Visit ltac:(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[discriminate Bad|exact Addr])
ltac:(unfold has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Bad];[reflexivity|exfalso;apply Bad;reflexivity]) Tail)as[(D & B & Keep)|(u & z & Au & Ku & Ev & Ez & Cz)]] end.
- repeat first[solve[apply complete_lookup]|apply complete_key;[unfold index_key_piece;auto 6|reflexivity|]].
- left;rewrite Final;exact(conj D(conj B Keep)).
- right;exists u,z;exact(conj Au(conj Ku(conj Ev(conj(eq_trans Ex Ez)(eq_trans Cl Cz))))).
Qed.
End Completed.

Lemma scan_data_extend {F}(s:state 64 F)ws bs pl msg X (Y:word 64->N->Prop) item:
scan_cache_data s ws bs pl msg X item ->
(forall b len,scan_high_arrays msg item b len ->X b len ->Y b len) ->
scan_cache_data s ws bs pl msg Y item.
Proof.
intros (P & C & S & W & O & R & L & High) Ext.
refine(conj P(conj C(conj S(conj W(conj O(conj R(conj L _))))))).
intros b len J;exact(Ext b len J(High b len J)).
Qed.

Lemma scan_data_scratch {F}(s t:state 64 F)ws bs pl msg X item buf:
88<=w2n pl ->w2n bs<=w2n buf ->w2n buf+64<=w2n msg ->
scan_cache_data s ws bs pl msg X item ->cache_scratch_frame buf s t ->
scan_cache_data t ws bs pl msg X item.
Proof.
intros L A B Data (Dom & Byte & Words).
pose proof Data as(_ & _ & _ & _ & _ & _ & _ & High).
refine(scan_data_extend t ws bs pl msg (scan_high_arrays msg item) X item _ (fun b len J _=>High b len J)).
refine(scan_cache_data_kept s t ws bs pl msg _ item L Dom Byte _ _
(scan_data_extend s ws bs pl msg X (scan_high_arrays msg item) item Data(fun b len J _=>J))).
- intros b len a (_ & M0) C;apply Words;right;unfold contained_word in C;lia.
- intros a _ E;apply Words;left;lia.
Qed.

Theorem scan_completed_data {F}(en t:state 64 F)ws bs pl msg X item addr buf rv:
mapped en ->88<=w2n pl ->w2n bs<=w2n buf ->w2n buf+64<=w2n msg ->
scan_cache_data en ws bs pl msg X item ->
has_word en(strlit "addr")addr ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
evaluate(index_body,en)=(Some(panSem.Return rv),t) ->
(forall u last,reached index_body en (index_record_alloc true)u ->has_word u(strlit "kb")buf ->
evaluate(index_record_alloc true,u)=(Some(panSem.Return rv),last) ->state_frame t=state_frame last ->clock t=clock last ->
exists next,scan_cache_data last ws bs pl msg (read_mark_regions en t X) next) ->
exists next,scan_cache_data t ws bs pl msg (read_mark_regions en t X) next.
Proof.
intros M L A B Data Addr Key Run Alloc.
destruct(scan_completed en addr buf M ltac:(pose proof(w2n_lt msg);lia) t rv Addr Key Run)as[Scratch|(u & last & At & K & Ev & E & Cl)].
- exists item;exact(scan_data_extend t ws bs pl msg X _ item (scan_data_scratch en t ws bs pl msg X item buf L A B Data Scratch)
(fun b len _ J=>or_introl J)).
- destruct(Alloc u last At K Ev E Cl)as(next & New);exists next;exact(scan_data_frame last t ws bs pl msg _ next L E New).
Qed.
End Qz2693.

Module Qz2694.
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
Import Qz2692 Qz2693 Qz50 Qz1654 Qz1a11.
Open Scope N_scope.

(* Bind the global once at the entry to the storage tail. The physical
   table may change at each lookup. Its moved arrays belong to the same
   set of protected segments as the other live loop data. *)
Definition scan_payload {F}(mid u:state 64 F)bs pl msg X:=
88<=w2n pl /\exists ws item,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) /\
scan_cache_data u ws bs pl msg X item.

Lemma scan_payload_extend {F}(mid u:state 64 F)bs pl msg X (Y:word 64->N->Prop):
scan_payload mid u bs pl msg X ->(forall b len,X b len ->Y b len) ->scan_payload mid u bs pl msg Y.
Proof.
intros(L & ws & item & N & D) Ext;split;[exact L|exists ws,item].
exact(conj N(scan_data_extend u ws bs pl msg X Y item D(fun b len _=>Ext b len))).
Qed.

Lemma scan_payload_frame {F}(mid u v:state 64 F)bs pl msg X:
state_frame v=state_frame u ->scan_payload mid u bs pl msg X ->scan_payload mid v bs pl msg X.
Proof.
intros E (L & ws & item & N & D);split;[exact L|exists ws,item].
exact(conj N(scan_data_frame u v ws bs pl msg X item L E D)).
Qed.

Lemma scan_payload_writer {F}(mid u v:state 64 F)bs pl msg tx buf arr owns X:
w2n bs<=w2n arr+128 ->memaddrs v=memaddrs u ->be v=be u ->owns_kept X u v ->
account_scan_workspace u bs tx buf arr msg owns X ->
scan_payload mid u bs pl msg X ->scan_payload mid v bs pl msg X.
Proof.
intros A D B W Work (L & ws & item & N & Data);split;[exact L|exists ws,item].
exact(conj N(scan_data_writer u v ws bs pl msg tx buf arr owns X item A L D B W Work Data)).
Qed.
End Qz2694.

Module Qz2695.
Import Qzd62.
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
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c6 Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68 Qz15c7 Qz154f Qz1553 Qz14f3 Qz154e.
Import Qz15ce Qz18ac Qz18e8.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz175c Qz18e9 Qz1759 Qz18eb.
Import Qz18ec Qz18aa Qz994 Qzdfa Qz15ce Qz9dc Qz50 Qz6b0 Qz1.
Import Qz19ba Qz1753.

Import Qz1a17 Qz1757 Qz19a9 Qz19a4.
Import Qzd78 Qzefd Qzd6c Qz9fd.
Import Qz9ec.
Import Qzd5c Qzd54 Qzd6b Qzd63.

(* The block read mark keeps a word x of the environment gap, given the environment rows at the mark state. *)
Theorem registered_read_mark_word_x {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr ret(x:word 64):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
block_environment_rows s bs bo ->88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n bo ->
contained_word(block_key_address bs)(w2n bo-w2n(block_key_address bs))x ->memory t x=memory s x.
Proof.
intros owns M Inv Addr Run Env K88 KBo XGap.
pose proof(proj1 Inv)as(h & os & fs & ws & Hh & _ & Hlim & _ & _ & _ & _ & _ & Bs & _ & _ & _ & _ & _ & _ & Bounds).
pose proof(proj2 Inv)as(hp & segments & records & zones & old & fresh & index & Hp & _ & OldRows & _ & Grp & ReadyC & _).
assert(Eh:hp=h)by(unfold heap_ptr_at in Hp,Hh;rewrite Hh in Hp;injection Hp as ->;reflexivity).
subst hp.
pose proof(Env h old OldRows(fun r In=>ReadyC r(List.in_or_app _ _ _(or_introl In))(or_introl In)))as Apart.
destruct(row_binding_member s bs _ _ account_index_table OldRows ltac:(apply List.in_or_app;right;left;reflexivity))as(pre & q & post & EqO & (Slot & _)).
assert(InOld:List.In q old)by(rewrite EqO;apply List.in_or_app;right;left;reflexivity).
assert(InAll:List.In q(old++fresh))by(apply List.in_or_app;left;exact InOld).
destruct(returning_block_mark s t bs(table_address q)ret(proj1 M)Bs Slot Run)as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Ready:reusable_instance_ready en h q).
{ destruct(proj1 Grp q InAll)as((LowQ & WidthQ & WideQ & ContentQ) & _).
split;[exact LowQ|split;[exact WidthQ|split;[exact WideQ|]]].
apply(reusable_contents_frame s en h h(table_address q)(table_bytes q)(table_stride q)(table_lanes q)(table_arrays_at q)ContentQ(N.le_refl _)WidthQ eq_refl).
- exact(f_equal(@memaddrs 64 _)Entry).
- exact(f_equal(@be 64 _)Entry).
- intros b0 n0 cellQ _ _;change(memory(state_frame en)cellQ=memory s cellQ);now rewrite Entry. }
assert(He:heap_ptr_at en h)by(change(heap_ptr_at(state_frame en)h);rewrite Entry;exact Hh).
assert(OwnBo:owns bo 72)
by(left;left;left;unfold withdrawal_block_regions,journal_output_regions,request_output_regions;right;right;right;left;left;right;left;split;reflexivity).
destruct(Bounds bo 72 OwnBo)as(_ & _ & BoHp).
pose proof(proj1(apart_as_segments _ q)(Apart q InOld)_ _(conj eq_refl eq_refl))as Outside.
change(memory(state_frame t)x=memory s x);rewrite Exit;change(memory fin x=memory s x).
rewrite(reusable_set_segment en fin h q key(n2w 1)rv Ready He Hlim Me T K V Body(block_key_address bs)(w2n bo-w2n(block_key_address bs))x K88 ltac:(lia) ltac:(lia) Outside XGap).
change(memory(state_frame en)x=memory s x);now rewrite Entry.
Qed.
End Qz2695.

Module Qz2696.
Import Qzd62.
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
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68.
Import Qz15ce Qz15d3 Qz66d Qz67e.
Local Abbreviation setter := (function_body guestFn_htab_set).

Import Qz18ac Qz19af Qz19ae Qz1822 Qz15d3.
Import Qz9ec.
Import Qz680 Qz9f7 Qz9fd.

(* bound_block_query_set also carrying the lowered-base receipt rows across the block set. *)
Theorem bound_block_query_set_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) br dst key value ret (owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
rows_at_base s bs arr ->owns arr 128 ->w2n(block_key_address bs)<=w2n arr+128 ->
mapped s ->
runtime_tables_owning s bs tx msg fence first owns ->runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
List.In br (block_rows++[account_index_table]) ->gas_cell s bs(record_offset br)=Word dst ->
block_set_query s tx br owns key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x) /\rows_at_base t bs arr.
Proof.
intros BsO TxO FenceO R0 ArrO KeyArr M (hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
(h & parts & records & zones & os & fs & index & H & _ & CatalogB & _ & _ & Strong & _) Bin D Operand ArgD Key Val Run.
unfold heap_ptr_at in H,Ptr;rewrite Ptr in H;injection H as <-.
destruct(row_binding_member s bs _ _ br Block Bin)as(pre & target & post & Old & ((_ & Dptr) & Dw & _)).
rewrite D in Dptr;injection Dptr as Di.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
destruct(lookup_mixed_catalog_row s bs _ _ br CatalogB Bin)as(q & I & (_ & Slot) & _).
rewrite D in Slot;injection Slot as Match.
pose proof(Strong q(in_or_app _ _ _(or_introl I))(or_introl I))as Rq.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
assert(q=target)by(apply(reusable_address_unique s hp hp q target (fresh_instance_is_reusable s hp q Rq)Rt);congruence);subst q;clear I.
assert(FreshPeer:forall r,List.In r fresh ->List.In r(pre++tail) /\reusable_instance_ready s hp r).
{ intros r InR;assert(Peer:List.In r(pre++tail))by(unfold tail;repeat rewrite in_app_iff;tauto).
exact(conj Peer(proj1(proj1 Gr r(proj2(middle_members pre tail target r)(or_intror Peer))))). }
destruct(block_query_at_row s hp tx br owns key owns (pre++tail) target fresh Operand Dw (fun _ _ H=>H) Tx FreshPeer)as(Fit & Q).
destruct(mixed_ordered_insertion s t hp owns pre target tail key value ret M ltac:(congruence) Key Val ND Bounds Q Fit Ptr A Max Rq Gr Run)as(top & arrays & P & Al & Span & Origin & Ready & Group & Keep).
assert(W:forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(block_set_names s t ret M Run)as Gl.
assert(BindPost:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])(pre++replace_arrays target arrays::post)).
{ apply(updated_row_bindings t bs _ pre target post arrays);rewrite <-Old.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsO|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(SepOld:forall m,List.In m old ->forall c k,instance_segments m c k ->
segment_apart(block_key_address bs)(receipt_region_size(block_key_address bs)arr)c k).
{ intros m Im c k Seg.
destruct(aligned_rows s s bs _ old os(fun _ _=>eq_refl)Block CatalogB m Im)as(i & Ii & Ai).
assert(Gm:reusable_instance_ready s hp m).
{ assert(Im3:List.In m(pre++target::tail))by(rewrite<-Eq;apply in_or_app;left;apply in_or_app;left;exact Im).
exact(proj1(proj1 Gr m Im3)). }
assert(Emi:m=i).
{ apply(reusable_address_unique s hp hp m i Gm(fresh_instance_is_reusable s hp i(Strong i(in_or_app _ _ _(or_introl Ii))(or_introl Ii))));exact(eq_sym Ai). }
subst i;exact(R0 hp os CatalogB(fun r Ir=>Strong r(in_or_app _ _ _(or_introl Ir))(or_introl Ir))m Ii c k Seg). }
assert(InT:List.In target old)by(rewrite Old;apply in_elt).
destruct(Bounds arr 128 ArrO)as(_ & _ & ArrHp).
assert(RowsT:rows_at_base t bs arr).
{ intros hp' xs BindT ReadyT q Inq c k Seg.
destruct(aligned_rows t t bs _ xs _(fun _ _=>eq_refl)BindT BindPost q Inq)as(m & Im & Am).
assert(Im2:List.In m(pre++replace_arrays target arrays::tail)).
{ apply in_app_or in Im as[Ip|[Ew|Ip]];apply in_or_app;[left;exact Ip|right;left;exact Ew|right;right;unfold tail;apply in_or_app;left;exact Ip]. }
assert(Eqm:q=m).
{ apply(reusable_address_unique t hp' top q m(fresh_instance_is_reusable t hp' q(ReadyT q Inq))(proj1(proj1 Group m Im2)));exact(eq_sym Am). }
subst q.
apply in_app_or in Im as[Ip|[Ew|Ip]].
- exact(SepOld m ltac:(rewrite Old;apply in_or_app;left;exact Ip)c k Seg).
- subst m;destruct Origin as[SameA|Above].
+ rewrite SameA in Seg;exact(SepOld target InT c k Seg).
+ pose proof(proj1(proj1 Group _ ltac:(apply in_elt)))as RN.
destruct RN as(_ & _ & _ & _ & _ & _ & _ & _ & pos & next & live & slots & Lay & _).
destruct Lay as((Rn & Ro & _) & Rk & KN & _).
unfold instance_segments,array_segments,table_segment in Seg.
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
* apply(SepOld target InT);left;split;reflexivity.
* unfold segment_apart,receipt_region_size;change(table_arrays_at(replace_arrays target arrays))with arrays in *.
left;apply N.le_trans with(w2n arr+128);[pose proof KeyArr;lia|].
apply N.le_trans with(w2n hp);[exact ArrHp|exact Above].
* unfold segment_apart,receipt_region_size;change(table_arrays_at(replace_arrays target arrays))with arrays in *.
left;apply N.le_trans with(w2n arr+128);[pose proof KeyArr;lia|].
apply N.le_trans with(w2n hp);[exact ArrHp|].
apply N.le_trans with(w2n(array_keys arrays));[exact Above|].
change(table_arrays_at(replace_arrays target arrays))with arrays in KN,Ro;lia.
* unfold segment_apart,receipt_region_size;change(table_arrays_at(replace_arrays target arrays))with arrays in *.
left;apply N.le_trans with(w2n arr+128);[pose proof KeyArr;lia|].
apply N.le_trans with(w2n hp);[exact ArrHp|].
apply N.le_trans with(w2n(array_keys arrays));[exact Above|].
change(table_arrays_at(replace_arrays target arrays))with arrays in KN,Ro;lia.
- exact(SepOld m ltac:(rewrite Old;apply in_or_app;right;right;exact Ip)c k Seg). }
split;[|exact(conj W RowsT)].
exists top,(pre++replace_arrays target arrays::post),fresh,warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(updated_row_bindings t bs _ pre target post arrays);rewrite <-Old.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsO|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxO|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L U];apply(W fence(w2n first-w2n fence)x);[exact FenceO|unfold contained_word;lia]]|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
* assert(After:((pre++replace_arrays target arrays::post)++fresh)++warm=pre++replace_arrays target arrays::tail)by(unfold tail;repeat rewrite <-app_assoc;reflexivity).
rewrite After;split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End Qz2696.

Module Qz2697.
Import Qzd62.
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
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c6 Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68 Qz15c7 Qz154f Qz1553 Qz14f3 Qz154e.
Import Qz15ce Qz18ac Qz18e8.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz175c Qz18e9 Qz1759 Qz18eb.
Import Qz18ec Qz18aa Qz994 Qzdfa Qz15ce Qz9dc Qz50 Qz6b0 Qz1.

Import Qz1a12 Qz18ac Qz2696 Qz19ae Qz9ec.
Import Qzd5c Qzd54 Qzd6b Qzd63.

(* bound_block_set and the account read mark carrying the lowered-base receipt rows. *)
Theorem bound_block_set_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
rows_at_base s bs arr ->w2n(block_key_address bs)<=w2n arr+128 ->mapped s ->
runtime_tables_owning s bs tx msg fence first owns ->runtime_catalog_apart_from_packet s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->
List.In br (block_rows++[account_index_table]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
gas_cell s bs(record_offset br)=Word dst ->gas_cell s tx(record_offset tr)=Word src ->
indexed_row_key s src key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first owns /\
(forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x) /\rows_at_base t bs arr.
Proof.
intros owns R0 KeyArr M Gr Cat Bin Tin Sz D S Row T K V Run.
refine(bound_block_query_set_rows s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br dst key value ret owns _ _ _ R0 _ KeyArr M Gr Cat Bin D _ T K V Run).
- left;left;left;left;auto.
- left;left;right;auto.
- left;right;auto.
- left;left;left;unfold withdrawal_block_regions,journal_output_regions,request_output_regions;right;right;right;left;left;right;right;split;reflexivity.
- right;exists tr,src;auto.
Qed.

Theorem registered_account_read_mark_rows {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->
rows_at_base s bs arr ->w2n(block_key_address bs)<=w2n arr+128 ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\rows_at_base t bs arr.
Proof.
intros owns M Inv Addr Aw Indexed R0 KeyArr Run.
pose proof(proj1 Inv)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table Block Member)as(xs & q & ys & Eq & (Slot & _) ).
destruct(returning_block_mark s t bs (table_address q) ret (proj1 M) Bs Slot Run)as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
pose proof(registered_scan_tables_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Inv)as Ie.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(D:gas_cell en bs(record_offset account_index_table)=Word(table_address q))by(change(gas_cell(state_frame en)bs 72=Word(table_address q));rewrite Entry;exact(proj2 Slot)).
assert(S:gas_cell en tx 16=Word aw)by(change(gas_cell(state_frame en)tx 16=Word aw);now rewrite Entry).
assert(I:indexed_row_key en aw addr)by(change(indexed_row_key(state_frame en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 16 20 24 32).
assert(InSpec:List.In spec tx_rows)by(right;left;reflexivity).
pose proof(registered_indexed_block_set en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop account_index_table spec _ aw addr (n2w 1) rv Me Ie Member InSpec eq_refl D S I T K V Body)as Done.
destruct(registered_scan_packet_view en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ie)as(Runtime & Cat).
destruct(bound_block_set_rows en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop account_index_table spec _ aw addr (n2w 1) rv(represented_rows_frame s en bs _ Entry R0)KeyArr Me Runtime Cat Member InSpec eq_refl D S I T K V Body)as(_ & Words & RowsF).
split;[exact(registered_scan_tables_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Done)|].
split;[intros b len a O Cell;change(memory(state_frame t)a=memory(state_frame s)a);rewrite Exit,<-Entry;exact(Words b len a O Cell)|].
exact(represented_rows_frame fin t bs _ Exit RowsF).
Qed.
End Qz2697.

Module Qz2698.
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
Import Qz18cb Qz175c Qzf0b Qzd6b Qzd6c Qzd62 Qzd68 Qz1545 Qz1543 Qz1759.
Import Qz18b4 Qz18ce.
Import Qz1753 Qzefa Qz6b0 Qz1 Qzdb Qz46 Qz6af Qzd66.

Import Qz1a16 Qz18ac Qz19af Qz19ae Qzd78 Qzdea Qz9ec.

(* The witness decode after a block read keeps the lowered-base receipt rows: every old row segment lies above lo and below hp. *)
Theorem account_witness_rows input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
rows_at_base en bs arr ->rows_at_base last bs arr.
Proof.
intros owns D start At Nib lo L F I U P Inv Run Time R0.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(proj1 Inv)as(hp & os & fs & ws & Hp & Al & Hi & BsFit & TxFit & MF & Fst & Top & Bg & Tg & Br & Tr & Warm & Gr & ND & Bounds).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in *;try assumption;lia. }
pose proof(proj2 Inv)as(h2 & parts & records & zones & old & fresh & index & H2 & _ & OldRows & _ & _ & Strong & _).
assert(Eh:h2=hp)by(unfold heap_ptr_at in H2,Hp;rewrite Hp in H2;injection H2 as ->;reflexivity).
subst h2.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Prefix:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto. }
assert(SegLo:forall m,List.In m((os++fs)++ws) ->forall c kl,instance_segments m c kl ->w2n bs+80<=w2n c /\w2n c+kl<=w2n hp).
{ intros m Im c kl Seg.
destruct(proj1 Gr m Im)as((V & Wd & Wide & Live) & Apart).
destruct(reusable_table_contents_segments en hp _ _ _ _ Live V Wide _ _ Seg)as(Lb & Min & End).
pose proof(Apart _ _ _ _ Prefix Seg)as Clear;unfold segment_apart in Clear;change(w2n(n2w 88:word 64))with 88 in Clear.
lia. }
assert(BlockT:List.Forall2(represents_block_row last bs)(block_rows++[account_index_table])os).
{ apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|]|exact Br].
- intros row Ir;apply in_app_or in Ir as[Ir|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Ir)|reflexivity].
- intros x Cx;apply Old;unfold contained_word in Cx;unfold lo in *;lia. }
intros hp' items BindT ReadyT q Inq c kl Seg.
destruct(aligned_rows last last bs _ items os(fun _ _=>eq_refl)BindT BlockT q Inq)as(m & Im & Am).
assert(ImAll:List.In m((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;left;exact Im).
assert(Rm:reusable_instance_ready last hp m).
{ destruct(proj1 Gr m ImAll)as((LowQ & WidthQ & WideQ & ContentQ) & _).
split;[exact LowQ|split;[exact WidthQ|split;[exact WideQ|]]].
apply(reusable_contents_frame en last hp hp(table_address m)(table_bytes m)(table_stride m)(table_lanes m)(table_arrays_at m)ContentQ(N.le_refl _)WidthQ eq_refl Dom Byte).
intros b0 n0 cellQ SegQ CellQ;destruct(SegLo m ImAll b0 n0 SegQ)as(SLo & SHi).
unfold contained_word in CellQ;apply Old;unfold lo in *;lia. }
assert(Eqm:q=m).
{ apply(reusable_address_unique last hp' hp q m(fresh_instance_is_reusable last hp' q(ReadyT q Inq))Rm);exact(eq_sym Am). }
subst q.
destruct(aligned_rows en en bs _ os old(fun _ _=>eq_refl)Br OldRows m Im)as(i & Ii & Ai).
assert(Emi:m=i).
{ apply(reusable_address_unique en hp hp m i(proj1(proj1 Gr m ImAll))(fresh_instance_is_reusable en hp i(Strong i(in_or_app _ _ _(or_introl Ii))(or_introl Ii))));exact(eq_sym Ai). }
subst i;exact(R0 hp old OldRows(fun r Ir=>Strong r(in_or_app _ _ _(or_introl Ir))(or_introl Ir))m Ii c kl Seg).
Qed.
End Qz2698.

Module Qz2699.
Import Qzd62.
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
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c6 Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68 Qz15c7 Qz154f Qz1553 Qz14f3 Qz154e.
Import Qz15ce Qz18ac Qz18e8.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz175c Qz18e9 Qz1759 Qz18eb.
Import Qz18ec Qz18aa Qz994 Qzdfa Qz15ce Qz9dc Qz50 Qz6b0 Qz1.
Import Qz1a12 Qzcfa Qz9b7.
Import SourceSemantics Parameters.
Import Qz18d1 Qz1a13 Qz18d2 Qz891 Qz29d Qz9e3 Qz436 Qz22.
Import Qz18b4 Qz19b5 Qz1a15 Qz1a12 Qz18cf Qz18aa Qzcfa.
Import Qz1a16 Qz1a17 Qz1753.

Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz22 Qz43a Qz9cc Qz6b5 Qz6b1 Qz183 Qz655 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import Qz437 Qz63 Qz7f Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import Qzd64 Qzd65 Qz993.
Import Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import Qz14a5 Qz1444 Qz13e7 Qz1441.
Import Qz151c Qz1544.
Import Qz18cb Qz175c Qzf0b Qzd6c Qzd62 Qzd68 Qz1545 Qz1543 Qz1759.
Import Qz18b4 Qz18ce.
Import Qz1753 Qzdea Qzefa Qz6b0 Qz1 Qzdb Qz46 Qz6af Qzd66.
Import Qz1e55 Qz1a16 Qz2695 Qz2697 Qz2698 Qz19ae Qz9ec.
Import Qzd5c Qzd54 Qzd6b Qzd63.

(* The witness decode keeps any word between lo and bo. *)
Theorem account_witness_word input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
registered_scan_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
forall x:word 64,lo<=w2n x ->w2n x+8<=w2n bo ->memory last x=memory en x.
Proof.
intros owns D start At Nib lo L F I U P Inv Run Time x Lo Hx.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(proj1 Inv)as(hp & os & fs & ws & Hp & Al & Hi & BsFit & TxFit & MF & Fst & Top & Bg & Tg & Br & Tr & Warm & Gr & ND & Bounds).
assert(OwnBo:owns bo 72)
by(left;left;left;unfold withdrawal_block_regions,journal_output_regions,request_output_regions;right;right;right;left;left;right;left;split;reflexivity).
destruct(Bounds bo 72 OwnBo)as(_ & _ & BoHp).
apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi ltac:(lia) Nib);unfold lo in *;try assumption;lia.
Qed.

(* initialized_prior_account_fields companion: lowered-base rows and the environment-gap word. *)
Theorem initialized_prior_account_rows input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out block_lookup_tail s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
rows_at_base s bs arr ->88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->
rows_at_base t bs arr /\forall x:word 64,contained_word(block_key_address bs)(w2n bo-w2n(block_key_address bs))x ->lo<=w2n x ->memory t x=memory s x.
Proof.
intros owns D start Root At Nib lo L F I U P Init Arg Slot Row Run Cut R0 K88 KBo BoArr.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(block_lookup_frame_reached_read block_lookup_tail s s t addr ret (reached_root _ _) (proj1 Ms) Arg Run)as[Eq|(en & fin & before & last & rv & Mark & Entry & In & Exec & Next & _ & Visit & RunW & Exit)].
- split;[exact(represented_rows_frame s t bs _ Eq R0)|intros x _ _;exact(f_equal(fun z=>memory z x)Eq)].
- assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
pose proof(registered_scan_tables_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Init)as Te.
assert(SlotE:gas_cell en tx 16=Word aw)by(change(gas_cell(state_frame en)tx 16=Word aw);now rewrite Entry).
assert(RowE:indexed_row_key en aw addr)by(change(indexed_row_key(state_frame en)aw addr);rewrite Entry;exact Row).
pose proof(represented_rows_frame s en bs _ Entry R0)as Ren.
assert(KeyArr:w2n(block_key_address bs)<=w2n arr+128)by lia.
destruct(registered_account_read_mark_rows en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv Me Te In SlotE RowE Ren KeyArr Exec)as(Tf & _ & RowsF).
pose proof(environment_rows_from_receipt_base en bs bo arr ltac:(lia) BoArr Ren)as Env.
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 k out before _ D Root To),<-(output_descendant_nibble_origin input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
pose proof(registered_scan_tables_frame fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf)as Tb.
pose proof(represented_rows_frame fin before bs _ Next RowsF)as Rb.
pose proof(account_witness_rows input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P Tb RunW ltac:(lia)Rb)as RowsL.
split;[exact(represented_rows_frame last t bs _ Exit RowsL)|].
intros x XGap Lo.
assert(XBo:w2n x+8<=w2n bo)by(unfold contained_word in XGap;lia).
change(memory(state_frame t)x=memory s x);rewrite Exit;change(memory last x=memory s x).
rewrite(account_witness_word input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P Tb RunW ltac:(lia)x Lo XBo).
change(memory(state_frame before)x=memory s x);rewrite Next;change(memory fin x=memory s x).
rewrite(registered_read_mark_word_x en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr rv x Me Te In Exec Env K88 KBo XGap).
change(memory(state_frame en)x=memory s x);now rewrite Entry.
Qed.
End Qz2699.

Module Qz269a.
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
Import Qz18cb Qz175c Qzf0b Qzd6b Qzd6c Qzd62 Qzd68 Qz1545 Qz1543 Qz1759.
Import Qzdea Qzd66 Qz151a Qz13e6 Qz1d Qz1753 Qz46 Qz50 Qz2ff.
Import Qz11fa Qz1553 Qz18b4 Qz2f5 Qz1758.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz14a4 Qz14be Qz14e8 Qz1759 Qz151c Qz151a Qz1a05 Qz1514 Qz14f1 Qz14e7 Qz1756 Qzd78 Qz1429 Qz14d5 Qz9fa Qz14f3 Qz1757 Qz150d.

Import Qz1a06 Qz1444 Qz19ae Qz9ec.

(* Rows transfer: the same block-row list, represented and ready on both sides, carries the lowered-base receipt rows. *)
Lemma rows_transfer_same_old {F}(s t:state 64 F)hp top bs arr old:
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old ->
(forall r,List.In r old ->instance_ready s hp r) ->(forall r,List.In r old ->instance_ready t top r) ->
rows_at_base s bs arr ->rows_at_base t bs arr.
Proof.
intros Bs Bt Rs Rt R0 hp' items BindT ReadyT.
assert(E:items=old)by exact(bound_instance_list_unique t hp' top bs _ items old BindT Bt ReadyT Rt).
subst items;exact(R0 hp old Bs Rs).
Qed.

(* registered_account_index_allocation also carrying the lowered-base receipt rows. *)
Theorem registered_account_index_allocation_rows {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1d.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
Tables s ->index_message_separation s msg ->rows_at_base s bs arr ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->Tables t /\rows_at_base t bs arr.
Proof.
intros owns Tables M Base Root Low Before Hi Align KB Init Disjoint R0 Run.
destruct(registered_allocation_runtime initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB Init Disjoint Run)as(Final & MsgWords & WarmWords).
destruct Init as(Rt & hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Packet & Heat) & IX).
destruct Rt as(h & os & fs & ws & Ph & Al & Max & BTx & Tx & Fence & After & Top & Bg & Tg & Br & Trow & Warm & Gr & Unique & Bounds).
unfold heap_ptr_at in Ph,H;rewrite H in Ph;injection Ph as <-.
set(bytes:=w2n stop-w2n packet).
set(pieces:=directory_read_piece s hp dir parts records zones).
set(pinned:=fun b k=>builder_protected_segments bs tx(old++fresh)b k \/pieces b k \/(b=packet /\k=bytes)).
assert(PacketRange:88<=w2n packet /\24<=bytes /\w2n packet+bytes<=w2n hp)by(apply Bounds;right;auto).
assert(Range:forall b k,with_builder_buffer pinned buf b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp).
{ intros b k [[[(-> & ->)|[(-> & ->)|(r & I & S)]]|[Piece|(-> & ->)]]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 G r I))as(L & W & Wide & Live);exact(reusable_table_contents_segments s hp _ _ _ _ Live L Wide b k S).
- exact(directory_piece_bounds s hp dir parts records zones Dir b k Piece).
- exact PacketRange.
- unfold sourceBase in Low;lia. }
assert(Away:apart_from(with_builder_buffer pinned buf)index).
{ intros b k q m [[A|[P|(-> & ->)]]|S] Seg.
- exact(Apart b k q m A Seg).
- destruct(Safe q m Seg)as(Cov & Rows & Lists).
exact(catalog_pieces_apart s hp dir parts records zones q m (proj2(proj2(proj2(proj2(proj2 Dir))))) Cov Rows Lists b k P).
- destruct(IX q m Seg);[right|left];assumption.
- exact(Scratch b k q m S Seg). }
destruct(index_allocation_updates_row_origin initial s t hp index buf rv pinned M Base Root H Al ltac:(lia) Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia) KB Name Run)
as(top & arrays & Ptr & A & Span & New & Kept & Origin & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
set(more:=external_regions parts hp top).
assert(Shape:more=parts \/(more=with_builder_region parts hp top /\w2n hp+24<=w2n top))
by(unfold more,external_regions;destruct(decide _);auto).
assert(Ext:forall b k,parts b k ->more b k)by(intros b k P;destruct Shape as[->|(-> & _)];[exact P|left;exact P]).
assert(Ret:forall b k,catalog_protected_region parts records zones b k ->catalog_protected_region more records zones b k).
{ intros b k ((p & n0 & P & L & U) & Away0);split;[exists p,n0;auto|exact Away0]. }
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
assert(Dt:catalog_directory t top dir more records zones).
{ refine(catalog_directory_piece_frame s t hp top dir parts more records zones Dir (path_mapped _ _ _ _ M Root) Dom Byte Ptr (proj1 Span) Shape
(run_keeps_key _ _ (proj1 fill_preserves_account_directory)(allocation,s) C (proj2 fill_preserves_account_directory) _ _ Run) _).
intros b k P a Cell;apply(Words b k a (or_intror(or_introl P)) Cell).
destruct Regions as(_ & _ & _ & (Cov & Rows & Lists) & _).
pose proof(catalog_pieces_apart s hp dir parts records zones buf 64 (proj2(proj2(proj2(proj2(proj2 Dir))))) Cov Rows Lists b k P).
unfold segment_apart in *;unfold contained_word in Cell;lia. }
assert(OwnBuf:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
assert(RowWords:forall r,List.In r(old++fresh) ->forall b k a,instance_segments r b k ->contained_word b k a ->memory t a=memory s a).
{ intros r I b k a Seg Cell;apply(Words b k a (or_introl(or_intror(or_intror(ex_intro _ r(conj I Seg))))) Cell).
destruct(proj2(proj1 G r I)buf 64 b k OwnBuf Seg);unfold contained_word in Cell;[right|left];lia. }
assert(Fb:forall a,contained_word bs 80 a ->memory t a=memory s a).
{ intros a Cell;apply(Words(n2w 88)(w2n bs+80-88)a (or_introl(or_introl(conj eq_refl eq_refl))));unfold contained_word in *;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
assert(Ft:forall a,contained_word tx 72 a ->memory t a=memory s a).
{ intros a Cell;apply(Words tx 72 a (or_introl(or_intror(or_introl(conj eq_refl eq_refl)))) Cell);unfold contained_word in Cell;right;lia. }
assert(WarmReady:forall q,List.In q ws ->reusable_instance_ready s hp q)by(intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _ (or_intror I))))).
assert(HeatT:catalog_warm_rows t top more records zones msg).
{ split;[apply Ret;exact(proj1 Heat)|exists ws;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom MsgWords)|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
- intros r I;split.
+ destruct(WarmReady r I)as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp top _ _ _ (table_lanes r)_ Live (proj1 Span) W eq_refl Dom Byte (fun b k a=>WarmWords hp ws H Warm WarmReady r b k a I)).
+ intros b k Seg;apply Ret;exact(catalog_bound_warm_rows s hp parts records zones msg Heat ws Warm WarmReady r I b k Seg). }
assert(BlT:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Fb)|exact Bl].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->instance_ready t top r).
{ intros r I;assert(I2:List.In r(old++fresh))by(apply in_or_app;left;exact I).
destruct(Strong r I2(or_introl I))as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live(proj1 Span) W eq_refl Dom Byte(RowWords r I2)). }
pose proof(rows_transfer_same_old s t hp top bs arr old Bl BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0)as RowsT.
split;[|exact RowsT].
split;[exact Final|exists top,more,records,zones,old,fresh,(replace_arrays index arrays)].
do 18(split;[shelve|]).
{ intros b k Seg;destruct(Kept packet bytes b k (or_introl(or_intror(or_intror(conj eq_refl eq_refl)))) Seg);[right|left];assumption. }
Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Ft)|exact Tr].
intros spec I;unfold tx_rows in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
- exact(runtime_group_data_frame s t hp top _ _ G (proj1 Span) Dom Byte (fun r b k a I=>RowWords r I b k a)).
- intros r I Case;assert(R:instance_ready s hp r).
{ apply(Strong r I);destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply Ft;unfold contained_word;assert(i+8<=72)by(cbn in Off;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct R as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live(proj1 Span) W eq_refl Dom Byte (RowWords r I)).
- intros r I b k S;apply Ret;exact(Sep r I b k S).
- rewrite(run_keeps_key _ _ (proj1 fill_preserves_builder_index)(allocation,s) C (proj2 fill_preserves_builder_index) _ _ Run);exact Name.
- intros b k q m O Seg;exact(Kept b k q m (or_introl(or_introl O)) Seg).
- intros b k q m O Seg;exact(Kept b k q m (or_intror O) Seg).
- exact(catalog_relocated_table s t hp top dir parts records zones index (replace_arrays index arrays) Dir Safe New eq_refl Origin).
- destruct Regions as(B & T & X & S & K);exact(conj(Ret _ _ B)(conj(Ret _ _ T)(conj(Ret _ _ X)(conj(Ret _ _ S)(Ret _ _ K))))).
- exact(conj(Ret _ _ Packet)HeatT).
Qed.
End Qz269a.

Module Qz269b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz6b5 Qz267e Qz18ac Qzd62 Qz14f3 Qzdb Qz3 Qz1 Qzd68 Qzd64 Qz15ce Qz17 Qzd63 Qz19b6 Qz67b Qz6b0 Qz889.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Local Abbreviation setter := (function_body guestFn_htab_set).
(* registered_block_query_set_mode (track=true) also carrying a fixed protected slab on the same catalog witness. *)
Theorem registered_block_query_set_slab {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret (owns:word 64->N->Prop)(fence0:word 64)(len0:N):
let regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->mapped s ->
registered_scan_with s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) ->
List.In br (block_rows++[account_index_table]) ->gas_cell s bs(record_offset br)=Word dst ->
block_set_query s tx br owns key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) /\
forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros regular base Cover M (Rt & hp & parts & records & zones & old & fresh & index &
H & Dir & Bl & Tx & G & Strong & Sep & Name & Width & Start & Live & Apart & Scratch & Safe & Floor & Bound & Regions &
(Heat & Slab) & Last) Bin D Q Tk K V Run.
destruct(registered_block_query_set_frame s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret owns
(fun p k=>p=fence0 /\k=len0)(fun _=>True)Cover M ltac:(split;[exact Rt|exists hp,parts,records,zones,old,fresh,index];do 17(split;[assumption|]);
split;[split;[exact Heat|split;[intros p k (-> & ->);exact Slab|intros;exact I]]|exact Last]) Bin D Q Tk K V Run)as((Final & h & ps & rs & zs & os & fs & ix & P & Cat & B & T & Gr & St & Sp & N & W & Lo & R & Ap & Sc & Sa & Fl & Bd & Reg & (Heat0 & Shield & _) & End) & Keep).
- split;[split;[exact Final|exists h,ps,rs,zs,os,fs,ix]|exact Keep].
do 17(split;[assumption|]).
exact(conj(conj Heat0(Shield fence0 len0(conj eq_refl eq_refl)))End).
Qed.

Theorem registered_indexed_block_set_slab {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br tr dst src key value ret(fence0:word 64)(len0:N):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->
registered_scan_with s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) ->
List.In br (block_rows++[account_index_table]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
gas_cell s bs(record_offset br)=Word dst ->gas_cell s tx(record_offset tr)=Word src ->
indexed_row_key s src key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0).
Proof.
intros owns M Init Bin Tin Sz D S Row Tk K V Run.
refine(proj1(registered_block_query_set_slab s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret owns fence0 len0(fun _ _ H=>H)M Init Bin D _ Tk K V Run)).
right;exists tr,src;auto.
Qed.
End Qz269b.

Module Qz269c.
Import Qzd62.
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
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c6 Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68 Qz15c7 Qz154f Qz1553 Qz14f3 Qz154e.
Import Qz15ce Qz18ac Qz18e8.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz175c Qz18e9 Qz1759 Qz18eb.
Import Qz1757.
Import Qz18ec Qz19b6.

Import Qz211a Qz1654 Qz18cb Qz18ac Qz67e.

(* The block row set keeps the runtime tables owning the storage sources too, and the source words. *)
Theorem block_set_sources {F}(b s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret (sources:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let ext:=fun(b0:word 64)(n0:N)=>owns b0 n0 \/sources b0 n0 in
mapped s ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
runtime_tables_owning s bs tx msg fence first ext ->owns_kept(sources)b s ->
List.In br (block_rows++[account_index_table]) ->gas_cell s bs(record_offset br)=Word dst ->
block_set_query s tx br owns key ->has_word s(strlit "t")dst ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
runtime_tables_owning t bs tx msg fence first ext /\owns_kept(sources)b t.
Proof.
intros owns ext M Init Ext Kb Bin D Q Tk K V Run.
assert(Q2:block_set_query s tx br ext key).
{ destruct Q as[(Fit & Cov)|R];[left;split;[exact Fit|intros a W;destruct(Cov a W)as(b0 & n0 & O & C);exists b0,n0;exact(conj(or_introl O)C)]|right;exact R]. }
destruct(registered_block_query_set_mode true s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret ext
(fun b0 n0 H=>or_introl H) M (conj Ext(proj2 Init)) Bin D Q2 Tk K V Run)as((Rt & _) & Keep).
split;[exact Rt|].
intros b0 n0 a S C;rewrite(Keep b0 n0 a(or_intror S)C);exact(Kb b0 n0 a S C).
Qed.
End Qz269c.

Module Qz269d.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1559 Qz4d2 Qz4be Qz2a3 Qz3a5 Qz4d6 Qzd62 Qzde9 Qzd77 Qzd68 Qzd6b Qz1551 Qz13e7 Qzdb Qz1 Qz50 Qz2ff Qz46 Qz17 Qz1d Qz19d Qz7e.
Open Scope N_scope.


Import Qz18a7 Qz1757 Qz1552 Qzf0b Qz1550 Qz162.
Import Qzdea Qz14e3 Qz18a3 Qzd6c Qz9fd Qz18a8 Qz13e7.
Import Qz175c Qz1759 Qz14d5 Qz18a9.
Import Qz18aa Qz19b6 Qz14f3.

(* registered_scan_tables_frame carrying a fixed protected slab on the identical catalog witness. *)
Lemma registered_scan_slab_frame {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(fence0:word 64)(len0:N):
state_frame t=state_frame s ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0).
Proof.
intros Frame [Tables (hp & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & ((Packet & Heat) & SlabE) & IX)].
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
all:try match goal with |- (_ /\ catalog_warm_rows _ _ _ _ _ _) /\ _ =>split;[|exact SlabE] end.
all:try match goal with |- _ /\ catalog_warm_rows _ _ _ _ _ _ =>
split;[exact Packet|eapply catalog_warm_rows_after_growth;[exact Dir|split;[auto|split;intros;now left]|reflexivity|exact(f_equal (@memaddrs 64 F) Frame)|exact(f_equal (@be 64 F) Frame)|exact Heat|intros;exact(f_equal(fun z=>memory z _) Frame)]] end.
all:try exact(catalog_directory_same_frame s t hp dir parts records zones Frame Dir).
all:match goal with |- ?Z => let app := eval pattern t in Z in lazymatch app with ?P _ => change(P(state_frame t));rewrite Frame;assumption end end.
Qed.
End Qz269d.

Module Qz269e.
Import Qzd62.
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
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c6 Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68 Qz15c7 Qz154f Qz1553 Qz14f3 Qz154e.
Import Qz15ce Qz18ac Qz18e8.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz175c Qz18e9 Qz1759 Qz18eb.
Import Qz18ec Qz18aa Qz994 Qzdfa Qz15ce Qz9dc Qz50 Qz6b0 Qz1.

Import Qz1a12 Qz2696 Qz19ae Qz9ec.
Import Qzd5c Qzd54 Qzd6b Qzd63.

(* bound_block_set and the account read mark carrying the lowered-base receipt rows. *)

Import Qz2697 Qz269b Qz269c Qz269d Qz179f Qz19b6 Qz14f3 Qz211a Qz1654 Qz18ac.

(* The account read mark keeps the slab registration, the runtime tables owning the storage sources, and the source words. *)
Theorem read_mark_triple {F}(s t b0:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret(fence0:word 64)(len0:N)(sources:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let ext:=fun(b1:word 64)(k:N)=>owns b1 k \/sources b1 k in
mapped s ->registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) ->
runtime_tables_owning s bs tx msg fence first ext ->owns_kept(sources)b0 s ->
has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) /\
runtime_tables_owning t bs tx msg fence first ext /\owns_kept(sources)b0 t.
Proof.
intros owns ext M SlabS ExtS Kb Addr Aw Indexed Run.
pose proof(registered_scan_with_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ SlabS)as Inv.
pose proof(proj1 Inv)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(Member:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ _ account_index_table Block Member)as(xs & q & ys & Eq & (Slot & _) ).
destruct(returning_block_mark s t bs (table_address q) ret (proj1 M) Bs Slot Run)as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold has_word in Input,Addr;rewrite Addr in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(D:gas_cell en bs(record_offset account_index_table)=Word(table_address q))by(change(gas_cell(state_frame en)bs 72=Word(table_address q));rewrite Entry;exact(proj2 Slot)).
assert(S:gas_cell en tx 16=Word aw)by(change(gas_cell(state_frame en)tx 16=Word aw);now rewrite Entry).
assert(I:indexed_row_key en aw addr)by(change(indexed_row_key(state_frame en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 16 20 24 32).
assert(InSpec:List.In spec tx_rows)by(right;left;reflexivity).
pose proof(registered_scan_slab_frame s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry SlabS)as SlabEn.
pose proof(registered_scan_with_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ SlabEn)as Ie.
pose proof(runtime_tables_frame s en bs tx msg fence first ext Entry ExtS)as ExtEn.
assert(KbEn:owns_kept(sources)b0 en).
{ intros b1 k a Sg C;change(memory(state_frame en)a=memory b0 a);rewrite Entry;exact(Kb b1 k a Sg C). }
pose proof(registered_indexed_block_set_slab en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop account_index_table spec _ aw addr (n2w 1) rv fence0 len0
Me SlabEn Member InSpec eq_refl D S I T K V Body)as SlabFin.
destruct(block_set_sources b0 en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop account_index_table _ addr (n2w 1) rv sources
Me Ie ExtEn KbEn Member D ltac:(right;exists spec,aw;split;[exact InSpec|split;[reflexivity|split;[exact S|exact I]]]) T K V Body)as(ExtFin & KbFin).
split;[exact(registered_scan_slab_frame fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit SlabFin)|split].
- exact(runtime_tables_frame fin t bs tx msg fence first ext Exit ExtFin).
- intros b1 k a Sg C;change(memory(state_frame t)a=memory b0 a);rewrite Exit;exact(KbFin b1 k a Sg C).
Qed.
End Qz269e.

Module Qz269f.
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

Import Qzdea Qzc30 Qz6b5 Qzd66 Qz6b3 Qzd60 Qz889 Qz9f7 Qzf0b.
Import Qz1553 Qz14f1 Qz154f.
Import Qz1554 Qz1756 Qz14d5 Qz1431.
Import Qz175c Qz1759 Qz1758 Qz11fa Qzd78.
Import Qzd68.
Import Qz18a4 Qz1757.
Definition registered_by_mode {F}(warm:bool)(s:state 64 F) bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns :=
(runtime_tables_owning s bs tx msg fence first owns /\
packet_catalog_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes
(fun h parts records zones=>if warm then catalog_protected_region parts records zones packet bytes /\catalog_warm_rows s h parts records zones msg
else catalog_protected_region parts records zones packet bytes)).
Import Qz18cb Qz19b6 Qz14f3.

(* registered_interval_by_mode (warm=true) carrying a fixed protected slab on the identical catalog witness. *)
Theorem registered_interval_slab {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet (bytes:N) msg fence first hp top lo (owns:word 64->N->Prop)(fence0:word 64)(len0:N):
owns(n2w 88)(w2n bs+80-88) ->
mapped s ->registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) ->
heap_ptr_at s hp ->heap_ptr_at t top ->aligned 3 top ->w2n hp<=w2n top<=w2n heap_limit ->
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0).
Proof.
intros OldPrefix M (Tables & h0 & parts & records & zones & old & fresh & index & H0 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Extra & IX) H Stop Al Span Lbs Lfloor Lindex G Dom Byte Keep.
unfold heap_ptr_at in H0,H;rewrite H in H0;injection H0 as <-.
pose proof Tables as(h & os & fs & ws & Ptr & _ & Max & Bl & Tr & Fence & Msg & Top & _).
unfold heap_ptr_at in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(runtime_group_snapshot s bs tx msg fence first hp owns Tables H)as(os0 & fs0 & ws0 & Block & Tx & Warm & Gr & Recover).
assert(RowWords:forall r,List.In r((os0++fs0)++ws0) ->forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a).
{ intros r I b k a Seg [L U];destruct(proj1 Gr r I)as((Base & W & Wide & Live) & Away).
destruct(reusable_table_contents_segments s hp _ _ _ _ Live Base Wide b k Seg)as(Low & Len & Hi).
specialize(Away _ _ _ _ OldPrefix Seg);unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away.
apply Keep;destruct Away;lia. }
assert(BoEq:old=os0).
{ apply(reusable_bound_rows_agree s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_introl I))))))]. }
assert(TxEq:fresh=fs0).
{ apply(reusable_bound_rows_agree s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _ (or_intror I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _ (or_introl(in_or_app _ _ _ (or_intror I))))))]. }
subst os0 fs0.
assert(FKeep:forall b n a,(b=bs /\n=80 \/ b=tx /\n=72 \/ b=msg /\ n=176) ->contained_word b n a ->memory t a=memory s a).
{ intros b k a [[-> ->]|[[-> ->]|[-> ->]]] [L U];apply Keep;lia. }
assert(Full:runtime_tables_owning t bs tx msg fence first owns).
{ apply(Recover t top Stop Al Span (G (strlit "bs") ltac:(cbn;tauto)) (G (strlit "ts") ltac:(cbn;tauto)) Dom Byte).
intros a [C|[C|[C|(r & base & k & I & S & C)]]];[apply(FKeep _ _ _ (or_introl(conj eq_refl eq_refl)) C)|apply(FKeep _ _ _ (or_intror(or_introl(conj eq_refl eq_refl))) C)|apply(FKeep _ _ _ (or_intror(or_intror(conj eq_refl eq_refl))) C)|exact(RowWords r I base k a S C)]. }
assert(Dt:catalog_directory t top dir parts records zones).
{ eapply(catalog_directory_piece_frame s t hp top dir parts parts records zones Dir M Dom Byte Stop (proj1 Span) (or_introl eq_refl) (G (strlit "bal_accounts") ltac:(cbn;tauto))).
intros b k Piece a [L U];pose proof(catalog_read_piece_floor s hp dir parts records zones floor (proj2(proj2(proj2(proj2(proj2 Dir))))) Floor b k Piece).
destruct(directory_piece_bounds s hp dir parts records zones Dir b k Piece)as(_ & _ & End);apply Keep;lia. }
assert(Move:forall r,instance_ready s hp r ->(forall b k a,instance_segments r b k ->contained_word b k a ->memory t a=memory s a) ->instance_ready t top r).
{ intros r (Base & W & Wide & Live) Kept;split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live(proj1 Span) W eq_refl Dom Byte Kept). }
assert(Ix:instance_ready t top index).
{ apply(Move index Ready);intros b k a S [L U];pose proof(instance_span s hp index b k Ready S).
destruct Ready as(Base & W & Wide & Live);pose proof(table_contents_segments s hp _ _ _ _ Live Base Wide b k S)as(_ & _ & End);apply Keep;lia. }
assert(ExtraT:(catalog_protected_region parts records zones packet bytes /\catalog_warm_rows t top parts records zones msg) /\
catalog_protected_region parts records zones fence0 len0).
{ destruct Extra as((Packet & Heat) & SlabE);split;[split;[exact Packet|]|exact SlabE].
split;[exact(proj1 Heat)|exists ws0;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_intror(conj eq_refl eq_refl)))))|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
- intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _ (or_intror I))))as R.
split;[|exact(catalog_bound_warm_rows s hp parts records zones msg Heat ws0 Warm (fun q J=>proj1(proj1 Gr q(in_or_app _ _ _ (or_intror J)))) r I)].
destruct R as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp top _ _ _ (table_lanes r)_ Live (proj1 Span) W eq_refl Dom Byte
(fun b k a=>RowWords r(in_or_app _ _ _ (or_intror I))b k a)). }
split;[exact Full|exists top,parts,records,zones,old,fresh,index];do 18(split;[shelve|]);exact IX. Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_introl(conj eq_refl eq_refl))))|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity].
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom(fun a=>FKeep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))))|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
- eapply runtime_group_data_frame;[exact Group|exact(proj1 Span)|exact Dom|exact Byte|intros r b k a I;exact(RowWords r(in_or_app _ _ _ (or_introl I))b k a)].
- intros r I Case;apply Move;[apply(Strong r I)|exact(RowWords r(in_or_app _ _ _ (or_introl I)))].
destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply(FKeep tx 72 _ (or_intror(or_introl(conj eq_refl eq_refl)))).
unfold contained_word;assert(i+8<=72)by(cbn in Off;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- rewrite G by(cbn;tauto);exact Name.

Qed.
End Qz269f.

Module Qz26a0.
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
Import Qz18cb Qz175c Qzf0b Qzd6b Qzd6c Qzd62 Qzd68 Qz1545 Qz1543 Qz1759.
Import Qz18d0.
Example witness_registration_names:forallb(fun key=>forallb(Qz2f5.entry_ok key ws_member)(functions guestAst) &&
keeps_key key ws_member after_block_read && keeps_key key ws_member (function_body guestFn_ws_storage_root_of))
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz18d1 Qz269f Qz19b6 Qz14f3.

(* account_witness_mode (warm=true) carrying a fixed protected slab on the identical catalog witness. *)
Theorem account_witness_slab body input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (bytes:N) nib rv (owns:word 64->N->Prop)(fence0:word 64)(len0:N):
(body=after_block_read \/body=function_body guestFn_ws_storage_root_of) ->
owns(n2w 88)(w2n bs+80-88) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start body en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
registered_scan_with en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) ->
evaluate(body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
registered_scan_with last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0).
Proof.
intros Kind Prefix D start At Nib lo L F I U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(proj1 Inv)as(hp & os & fs & ws & Hp & Al & Hi & BsFit & TxFit & MF & Fst & Top & _).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;destruct Kind as[->| ->].
- apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in *;try assumption;lia.
- apply(witness_word_kept_sr en last x rv C);[|exact Run].
apply(initialized_witness_word_sr input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in *;try assumption;lia. }
destruct(returning_marked_heap_floor body en last(w2n hp)rv C ltac:(destruct Kind as[->| ->];reflexivity)
ltac:(destruct Kind as[->| ->];reflexivity) ltac:(destruct Kind as[->| ->];reflexivity)
(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:heap_in_range en).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;unfold lo in L;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post Qz1d.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(body,en)At ltac:(destruct Kind as[->| ->];reflexivity) _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(registered_interval_slab en last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first hp next lo owns fence0 len0 Prefix (path_mapped _ _ _ _ M At) Inv Hp H Align Span L F I);try assumption.
intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A & S);apply andb_true_iff in A as(G & W).
assert(K:keeps_key g ws_member body=true)by(destruct Kind as[->| ->];assumption).
exact(run_keeps_key _ _ G (body,en) C K _ _ Run).
Qed.
End Qz26a0.

Module Qz26a1.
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
Import Qz18cb Qz175c Qzf0b Qzd6b Qzd6c Qzd62 Qzd68 Qz1545 Qz1543 Qz1759.
Import Qz18d0.
Example witness_registration_names:forallb(fun key=>forallb(Qz2f5.entry_ok key ws_member)(functions guestAst) &&
keeps_key key ws_member after_block_read && keeps_key key ws_member (function_body guestFn_ws_storage_root_of))
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem account_witness_mode (warm:bool) body input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (bytes:N) nib rv (owns:word 64->N->Prop):
(body=after_block_read \/body=function_body guestFn_ws_storage_root_of) ->
owns(n2w 88)(w2n bs+80-88) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start body en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
registered_by_mode warm en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
evaluate(body,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
registered_by_mode warm last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros Kind Prefix D start At Nib lo L F I U P Inv Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base;pose proof(path_code _ _ (proj1 M) _ _ At)as C.
destruct(proj1 Inv)as(hp & os & fs & ws & Hp & Al & Hi & BsFit & TxFit & MF & Fst & Top & _).
assert(Old:forall x,lo<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x Low End;destruct Kind as[->| ->].
- apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in *;try assumption;lia.
- apply(witness_word_kept_sr en last x rv C);[|exact Run].
apply(initialized_witness_word_sr input ctxt s0 k en last hp nib x lower rv D At Hp Hi End Nib);unfold lo in *;try assumption;lia. }
destruct(returning_marked_heap_floor body en last(w2n hp)rv C ltac:(destruct Kind as[->| ->];reflexivity)
ltac:(destruct Kind as[->| ->];reflexivity) ltac:(destruct Kind as[->| ->];reflexivity)
(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:heap_in_range en).
{ exists hp;split;[exact Hp|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Hi;unfold lo in L;assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(heap_run_post Qz1d.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(body,en)At ltac:(destruct Kind as[->| ->];reflexivity) _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(registered_interval_by_mode warm en last bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first hp next lo owns Prefix (path_mapped _ _ _ _ M At) Inv Hp H Align Span L F I);try assumption.
intros g In;pose proof witness_registration_names as All;rewrite forallb_forall in All;specialize(All g In).
apply andb_true_iff in All as(A & S);apply andb_true_iff in A as(G & W).
assert(K:keeps_key g ws_member body=true)by(destruct Kind as[->| ->];assumption).
exact(run_keeps_key _ _ G (body,en) C K _ _ Run).
Qed.

Import Qz18d1 Qz211a Qz1654.

(* The account witness lookup keeps the storage source words lying between lo and the heap pointer. *)
Theorem witness_source_keep input ctxt s0 k en last lower nib rv(hp bs arr:word 64)(floor:N)(b0:state 64 HostMemory.HostMemory)(sources:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
(forall b len,sources b len ->lo<=w2n b /\w2n b+len<=w2n hp) ->
owns_kept(sources)b0 en ->owns_kept(sources)b0 last.
Proof.
intros D start At Nib lo L F I U P Hp Hi Run Time Inside Kb.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
intros b len x S(Lo & Up);destruct(Inside b len S)as(Lb & Ub).
rewrite <-(Kb b len x S(conj Lo Up)).
apply(witness_word_kept en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi ltac:(lia) Nib);unfold lo in *;try assumption;lia.
Qed.
End Qz26a1.

Module Qz26a2.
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
Import Qz18cb Qz175c Qzf0b Qzd6b Qzd6c Qzd62 Qzd68 Qz1545 Qz1543 Qz1759.
Import Qz18d0.
Example witness_registration_names:forallb(fun key=>forallb(Qz2f5.entry_ok key ws_member)(functions guestAst) &&
keeps_key key ws_member after_block_read && keeps_key key ws_member (function_body guestFn_ws_storage_root_of))
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz18d1 Qz269f Qz19b6 Qz14f3.

Import Qz26a0 Qz26a1 Qz211a Qz1654 Qz162.

(* The account witness lookup keeps the slab registration, the runtime tables owning the storage sources, and the source words. *)
Theorem witness_triple input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(fence0:word 64)(len0:N)(sources:word 64->N->Prop)
(b0:state 64 HostMemory.HostMemory)(hp:word 64):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let ext:=fun(b1:word 64)(m:N)=>owns b1 m \/sources b1 m in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
registered_scan_with en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) ->
runtime_tables_owning en bs tx msg fence first ext ->owns_kept(sources)b0 en ->
heap_ptr_at en hp ->w2n hp<=w2n heap_limit ->
(forall b1 m,sources b1 m ->lo<=w2n b1 /\w2n b1+m<=w2n hp) ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
registered_scan_with last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) /\
runtime_tables_owning last bs tx msg fence first ext /\owns_kept(sources)b0 last.
Proof.
intros owns ext D start At Nib lo L F I U P SlabEn ExtEn Kb Hp Hi Inside Run Time.
pose proof(registered_scan_with_tables en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ SlabEn)as Ie.
pose proof(account_witness_registered_tables input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D At Nib L F I U P Ie Run Time)as Ord.
assert(Pre:ext(n2w 88)(w2n bs+80-88))by(left;left;left;left;unfold withdrawal_block_regions;right;right;right;right;right;auto).
pose proof(account_witness_slab after_block_read input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet(w2n stop-w2n packet)nib rv ext fence0 len0
(or_introl eq_refl)Pre D At Nib L F I U P(conj ExtEn(proj2 SlabEn))Run Time)as WS.
split;[exact(conj(proj1 Ord)(proj2 WS))|split;[exact(proj1 WS)|]].
exact(witness_source_keep input ctxt s0 k en last lower nib rv hp bs arr floor b0 sources D At Nib L F I U P Hp Hi Run Time Inside Kb).
Qed.
End Qz26a2.

Module Qz26a3.
Import Qzd62.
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
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c6 Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68 Qz15c7 Qz154f Qz1553 Qz14f3 Qz154e.
Import Qz15ce Qz18ac Qz18e8.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz175c Qz18e9 Qz1759 Qz18eb.
Import Qz18ec Qz18aa Qz994 Qzdfa Qz15ce Qz9dc Qz50 Qz6b0 Qz1.
Import Qz1a12 Qzcfa Qz9b7.
Import SourceSemantics Parameters.
Import Qz18d1 Qz1a13 Qz18d2 Qz891 Qz29d Qz9e3 Qz436 Qz22.
Import Qz18b4 Qz19b5 Qz1a15 Qz1a12 Qz18cf Qz18aa Qzcfa.
Import Qz1a16 Qz1a17 Qz1753.

Import Qz9ff.
Import Qza15.
Import Qz60f Qzb33 Qz46 Qzb34 Qzb1e.
Import Qz5 Qz3 Qz7e Qz19d Qz191 Qz5f9 Qz2f5 Qz5da Qz5fa Qz5f8 Qz634 Qz630 Qz5f5 Qz3a5 Qz4b8 Qz1 Qz40a Qz5d9 Qz5db ProtectedGlobal Qz6b7 Qz5f6 Qz2f4.
Import Parameters.
Import Qz99a Qz99b Qz99c Qz46c Qz5f2 Qz9b3 Qz8c Qz1a2 Qz7 Qz51 Qz7f Qz17.
Import Qz1a3 Qz516 Qz46b Qz9b4 Qz9bf Qz9c8 Qz4da Qz4d9 Qz4bf Qz4be Qz1d Qz19b Qz162 Qz4b Qz31f Qz316.
Import SourceSemantics.
Import Qz22 Qz43a Qz9cc Qz6b5 Qz6b1 Qz183 Qz655 Qz1d Qz973.
Import Qz9b5 Qz9c3 Qz681.
Import Qz9c4.
Import Qz437 Qz63 Qz7f Qz9e6 Qz9e5.
Import Qz9ed Qz9e4 Qz46b Qz99b Qz9e2 Qz46c Qz792 Qza00 Qz384 Qz9a8 Qz431 Qz2ff Qz1a2 Qz194 Qz51.
Import Qza09 Qza0a Qza0b Qza02.
Import Qzb18 Qzb19.
Import Qzb35 Qzb1a.
Import Qzb36 Qzb37 Qzb51 Qzb93 Qzbd0 Qzb52 Qzb90 Qzb8f Qz7fa Qza14 Qz436.
Import Qzbd1 Qzbd4.
Import Qz31c Qzc6d Qzc76.
Import Qzc78 Qzca2 Qzca3 Qzc98 Qz2a0.
Import Qzca4 Qzcaa Qzca8 Qzcab Qz5ea Qz8c.
Import Qzcce Qzccf Qzc9a Qzc86 Qzc83 Qz248 Qz2c8 Qz511 Qz516 Qzc6c Qz5f Qz2f5.
Import Qzcd0 Qz1c7 Qza01.
Import Qzcd3 Qzcd2 Qz29d Qzcd6 Qzcdb.
Import Qzcdc Qzd24 Qzd25 Qzd26 Qzd27 Qzd28.
Import Qzd4a Qzd48 Qzd46 Qzd4b.
Import Qzd5d Qzce4 Qzce6 Qzce5 Qz50.
Import Qzc2f.
Import Qzd5e Qzc30 Qz9fd Qzced Qzcda Qzd5f Qzd57.
Import Qzc2d Qz889 Qzd60 Qz5c4.
Import Qz9f7 Qz66e Qz9fc Qz66d Qz67b.
Import Qzd64 Qzd65 Qz993.
Import Qzd6a Qzd75 Qz6b3.
Import Qzd82.
Import Qzde6 Qz43d Qz31f Qz31a Qz319 Qz1ad Qzc77 Qzd0d Qzd19 Qz9e3 Qz9b7 Qzd18.
Import Qz14a5 Qz1444 Qz13e7 Qz1441.
Import Qz151c Qz1544.
Import Qz18cb Qz175c Qzd6c Qzd62 Qzd68 Qz1545 Qz1543 Qz1759.
Import Qz18b4 Qz18ce.
Import Qz1753 Qzdea Qzefa Qz6b0 Qz1 Qzdb Qz46 Qz6af Qzd66.
Import Qz1e55 Qz1a16 Qz2695 Qz2697 Qz2698 Qz19ae Qz9ec.
Import Qzd5c Qzd54 Qzd6b Qzd63.

(* The witness decode keeps any word between lo and bo. *)

Import Qz269e Qz26a2 Qz269d Qz179f Qz19b6 Qz14f3 Qz211a Qz1654 Qz162 Qzf0b.

(* The slab registration, the extended runtime tables and the source words survive a frame-preserving step. *)
Lemma triple_frame {F}(u v b0:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first(owns ext:word 64->N->Prop)(fence0:word 64)(len0:N)(sources:word 64->N->Prop):
state_frame v=state_frame u ->
registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) /\
runtime_tables_owning u bs tx msg fence first ext /\owns_kept(sources)b0 u ->
registered_scan_with v bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns (fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) /\
runtime_tables_owning v bs tx msg fence first ext /\owns_kept(sources)b0 v.
Proof.
intros E(Sl & Ex & Kb);split;[exact(registered_scan_slab_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E Sl)|split;[exact(runtime_tables_frame u v bs tx msg fence first ext E Ex)|]].
intros b1 m a S C;change(memory(state_frame v)a=memory b0 a);rewrite E;exact(Kb b1 m a S C).
Qed.

(* The prior account lookup keeps the slab registration, the extended runtime tables and the source words. *)
Theorem prior_account_triple input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret
(fence0:word 64)(len0:N)(sources:word 64->N->Prop)(b0:state 64 HostMemory.HostMemory):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let ext:=fun(b1:word 64)(m:N)=>owns b1 m \/sources b1 m in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out block_lookup_tail s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) /\runtime_tables_owning s bs tx msg fence first ext /\owns_kept(sources)b0 s ->
has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->
(forall b1 m,sources b1 m ->lo<=w2n b1) ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
registered_scan_with t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns (fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) /\runtime_tables_owning t bs tx msg fence first ext /\owns_kept(sources)b0 t.
Proof.
intros owns ext D start Root At Nib lo L F I U P Tri Arg Slot Row SegLo Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(block_lookup_frame_reached_read block_lookup_tail s s t addr ret (reached_root _ _) (proj1 Ms) Arg Run)as[Eq|(en & fin & before & last & rv & Mark & Entry & In & Exec & Next & _ & Visit & RunW & Exit)].
- exact(triple_frame s t b0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns ext fence0 len0 sources Eq Tri).
- assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Ms).
pose proof(triple_frame s en b0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns ext fence0 len0 sources Entry Tri)as(SlE & ExE & KbE).
assert(SlotE:gas_cell en tx 16=Word aw)by(change(gas_cell(state_frame en)tx 16=Word aw);now rewrite Entry).
assert(RowE:indexed_row_key en aw addr)by(change(indexed_row_key(state_frame en)aw addr);rewrite Entry;exact Row).
destruct(read_mark_triple en fin b0 bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw rv fence0 len0 sources Me SlE ExE KbE In SlotE RowE Exec)as(SlF & ExF & KbF).
pose proof(triple_frame fin before b0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns ext fence0 len0 sources Next(conj SlF(conj ExF KbF)))as(SlB & ExB & KbB).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)nibble_key=Some(ValWord nib)).
{ rewrite(output_descendant_nibble_origin input ctxt s0 k out before _ D Root To),<-(output_descendant_nibble_origin input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
pose proof ExB as(hb & _ & _ & _ & Hb & _ & Hmax & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BoundsB).
assert(Inside:forall b1 m,sources b1 m ->lo<=w2n b1 /\w2n b1+m<=w2n hb).
{ intros b1 m S;split;[exact(SegLo b1 m S)|exact(proj2(proj2(BoundsB b1 m(or_intror S))))]. }
destruct(witness_triple input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret fence0 len0 sources b0 hb
D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P SlB ExB KbB Hb Hmax Inside RunW ltac:(lia))as(SlL & ExL & KbL).
exact(triple_frame last t b0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns ext fence0 len0 sources Exit(conj SlL(conj ExL KbL))).
Qed.
End Qz26a3.

Module Qz26a4.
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
Import Qz18cb Qz175c Qzf0b Qzd6b Qzd6c Qzd62 Qzd68 Qz1545 Qz1543 Qz1759.
Import Qzdea Qzd66 Qz151a Qz13e6 Qz1d Qz1753 Qz46 Qz50 Qz2ff.
Import Qz11fa Qz1553 Qz18b4 Qz2f5 Qz1758.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz14a4 Qz14be Qz14e8 Qz1759 Qz151c Qz151a Qz1a05 Qz1514 Qz14f1 Qz14e7 Qz1756 Qzd78 Qz1429 Qz14d5 Qz9fa Qz14f3 Qz1757 Qz150d.

Import Qz1a06 Qz1444 Qz19ae Qz9ec.

(* Rows transfer: the same block-row list, represented and ready on both sides, carries the lowered-base receipt rows. *)
Lemma rows_transfer_same_old {F}(s t:state 64 F)hp top bs arr old:
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old ->
(forall r,List.In r old ->instance_ready s hp r) ->(forall r,List.In r old ->instance_ready t top r) ->
rows_at_base s bs arr ->rows_at_base t bs arr.
Proof.
intros Bs Bt Rs Rt R0 hp' items BindT ReadyT.
assert(E:items=old)by exact(bound_instance_list_unique t hp' top bs _ items old BindT Bt ReadyT Rt).
subst items;exact(R0 hp old Bs Rs).
Qed.

(* registered_account_index_allocation also carrying the lowered-base receipt rows. *)
Import Qz269a Qz19b6 Qz14f3.

(* registered_account_index_allocation_rows carrying a fixed protected slab through the same catalog growth as the packet. *)
Theorem registered_account_index_allocation_slab {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(fence0:word 64)(len0:N):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1d.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
Tables s ->index_message_separation s msg ->rows_at_base s bs arr ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->Tables t /\rows_at_base t bs arr.
Proof.
intros owns Tables M Base Root Low Before Hi Align KB Init Disjoint R0 Run.
destruct(registered_allocation_runtime initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB(registered_scan_with_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns _ Init)Disjoint Run)as(Final & MsgWords & WarmWords).
destruct Init as(Rt & hp & parts & records & zones & old & fresh & index & H & Dir & Bl & Tr & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & ((Packet & Heat) & SlabE) & IX).
destruct Rt as(h & os & fs & ws & Ph & Al & Max & BTx & Tx & Fence & After & Top & Bg & Tg & Br & Trow & Warm & Gr & Unique & Bounds).
unfold heap_ptr_at in Ph,H;rewrite H in Ph;injection Ph as <-.
set(bytes:=w2n stop-w2n packet).
set(pieces:=directory_read_piece s hp dir parts records zones).
set(pinned:=fun b k=>builder_protected_segments bs tx(old++fresh)b k \/pieces b k \/(b=packet /\k=bytes)).
assert(PacketRange:88<=w2n packet /\24<=bytes /\w2n packet+bytes<=w2n hp)by(apply Bounds;right;auto).
assert(Range:forall b k,with_builder_buffer pinned buf b k ->88<=w2n b /\24<=k /\w2n b+k<=w2n hp).
{ intros b k [[[(-> & ->)|[(-> & ->)|(r & I & S)]]|[Piece|(-> & ->)]]|(-> & ->)].
- change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
- unfold sourceBase in Low;lia.
- destruct(proj1(proj1 G r I))as(L & W & Wide & Live);exact(reusable_table_contents_segments s hp _ _ _ _ Live L Wide b k S).
- exact(directory_piece_bounds s hp dir parts records zones Dir b k Piece).
- exact PacketRange.
- unfold sourceBase in Low;lia. }
assert(Away:apart_from(with_builder_buffer pinned buf)index).
{ intros b k q m [[A|[P|(-> & ->)]]|S] Seg.
- exact(Apart b k q m A Seg).
- destruct(Safe q m Seg)as(Cov & Rows & Lists).
exact(catalog_pieces_apart s hp dir parts records zones q m (proj2(proj2(proj2(proj2(proj2 Dir))))) Cov Rows Lists b k P).
- destruct(IX q m Seg);[right|left];assumption.
- exact(Scratch b k q m S Seg). }
destruct(index_allocation_updates_row_origin initial s t hp index buf rv pinned M Base Root H Al ltac:(lia) Max Width Ready Away Range Align ltac:(pose proof(w2n_lt tx);lia) KB Name Run)
as(top & arrays & Ptr & A & Span & New & Kept & Origin & Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
set(more:=external_regions parts hp top).
assert(Shape:more=parts \/(more=with_builder_region parts hp top /\w2n hp+24<=w2n top))
by(unfold more,external_regions;destruct(decide _);auto).
assert(Ext:forall b k,parts b k ->more b k)by(intros b k P;destruct Shape as[->|(-> & _)];[exact P|left;exact P]).
assert(Ret:forall b k,catalog_protected_region parts records zones b k ->catalog_protected_region more records zones b k).
{ intros b k ((p & n0 & P & L & U) & Away0);split;[exists p,n0;auto|exact Away0]. }
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
assert(Dt:catalog_directory t top dir more records zones).
{ refine(catalog_directory_piece_frame s t hp top dir parts more records zones Dir (path_mapped _ _ _ _ M Root) Dom Byte Ptr (proj1 Span) Shape
(run_keeps_key _ _ (proj1 fill_preserves_account_directory)(allocation,s) C (proj2 fill_preserves_account_directory) _ _ Run) _).
intros b k P a Cell;apply(Words b k a (or_intror(or_introl P)) Cell).
destruct Regions as(_ & _ & _ & (Cov & Rows & Lists) & _).
pose proof(catalog_pieces_apart s hp dir parts records zones buf 64 (proj2(proj2(proj2(proj2(proj2 Dir))))) Cov Rows Lists b k P).
unfold segment_apart in *;unfold contained_word in Cell;lia. }
assert(OwnBuf:plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold withdrawal_block_regions;cbn[builder_base builder_end];right;right;right;right;left;split;[reflexivity|rewrite frame_slot_offset by(pose proof(w2n_lt tx);lia);lia]. }
assert(RowWords:forall r,List.In r(old++fresh) ->forall b k a,instance_segments r b k ->contained_word b k a ->memory t a=memory s a).
{ intros r I b k a Seg Cell;apply(Words b k a (or_introl(or_intror(or_intror(ex_intro _ r(conj I Seg))))) Cell).
destruct(proj2(proj1 G r I)buf 64 b k OwnBuf Seg);unfold contained_word in Cell;[right|left];lia. }
assert(Fb:forall a,contained_word bs 80 a ->memory t a=memory s a).
{ intros a Cell;apply(Words(n2w 88)(w2n bs+80-88)a (or_introl(or_introl(conj eq_refl eq_refl))));unfold contained_word in *;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia. }
assert(Ft:forall a,contained_word tx 72 a ->memory t a=memory s a).
{ intros a Cell;apply(Words tx 72 a (or_introl(or_intror(or_introl(conj eq_refl eq_refl)))) Cell);unfold contained_word in Cell;right;lia. }
assert(WarmReady:forall q,List.In q ws ->reusable_instance_ready s hp q)by(intros q I;exact(proj1(proj1 Gr q(in_or_app _ _ _ (or_intror I))))).
assert(HeatT:catalog_warm_rows t top more records zones msg).
{ split;[apply Ret;exact(proj1 Heat)|exists ws;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom MsgWords)|exact Warm].
intros row [<-|[<-|[]]];vm_compute;discriminate.
- intros r I;split.
+ destruct(WarmReady r I)as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(reusable_contents_frame s t hp top _ _ _ (table_lanes r)_ Live (proj1 Span) W eq_refl Dom Byte (fun b k a=>WarmWords hp ws H Warm WarmReady r b k a I)).
+ intros b k Seg;apply Ret;exact(catalog_bound_warm_rows s hp parts records zones msg Heat ws Warm WarmReady r I b k Seg). }
assert(BlT:List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Fb)|exact Bl].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->instance_ready t top r).
{ intros r I;assert(I2:List.In r(old++fresh))by(apply in_or_app;left;exact I).
destruct(Strong r I2(or_introl I))as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live(proj1 Span) W eq_refl Dom Byte(RowWords r I2)). }
pose proof(rows_transfer_same_old s t hp top bs arr old Bl BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0)as RowsT.
split;[|exact RowsT].
split;[exact Final|exists top,more,records,zones,old,fresh,(replace_arrays index arrays)].
do 18(split;[shelve|]).
{ intros b k Seg;destruct(Kept packet bytes b k (or_introl(or_intror(or_intror(conj eq_refl eq_refl)))) Seg);[right|left];assumption. }
Unshelve. all:try assumption;try lia.
- apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact(conj Dom Ft)|exact Tr].
intros spec I;unfold tx_rows in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
- exact(runtime_group_data_frame s t hp top _ _ G (proj1 Span) Dom Byte (fun r b k a I=>RowWords r I b k a)).
- intros r I Case;assert(R:instance_ready s hp r).
{ apply(Strong r I);destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold gas_cell in *;rewrite <-Slot;symmetry;apply Ft;unfold contained_word;assert(i+8<=72)by(cbn in Off;lia);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct R as(L & W & Wide & Live);split;[exact L|split;[exact W|split;[exact Wide|]]].
exact(table_contents_frame s t hp top _ _ _ (table_lanes r)_ Live(proj1 Span) W eq_refl Dom Byte (RowWords r I)).
- intros r I b k S;apply Ret;exact(Sep r I b k S).
- rewrite(run_keeps_key _ _ (proj1 fill_preserves_builder_index)(allocation,s) C (proj2 fill_preserves_builder_index) _ _ Run);exact Name.
- intros b k q m O Seg;exact(Kept b k q m (or_introl(or_introl O)) Seg).
- intros b k q m O Seg;exact(Kept b k q m (or_intror O) Seg).
- exact(catalog_relocated_table s t hp top dir parts records zones index (replace_arrays index arrays) Dir Safe New eq_refl Origin).
- destruct Regions as(B & T & X & S & K);exact(conj(Ret _ _ B)(conj(Ret _ _ T)(conj(Ret _ _ X)(conj(Ret _ _ S)(Ret _ _ K))))).
- exact(conj(conj(Ret _ _ Packet)HeatT)(Ret _ _ SlabE)).
Qed.
End Qz26a4.

Module Qz26a5.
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
Import Qz18cb Qz175c Qzf0b Qzd6b Qzd6c Qzd62 Qzd68 Qz1545 Qz1543 Qz1759.
Import Qzdea Qzd66 Qz151a Qz13e6 Qz1d Qz1753 Qz46 Qz50 Qz2ff.
Import Qz11fa Qz1553 Qz18b4 Qz2f5 Qz1758.
Local Abbreviation allocation:=(index_record_alloc false).
Example allocation_record_names:
(forallb(Qz2f5.entry_ok(strlit "bs")builder_fill_member)(functions guestAst)=true /\keeps_key(strlit "bs")builder_fill_member allocation=true) /\
(forallb(Qz2f5.entry_ok(strlit "ts")builder_fill_member)(functions guestAst)=true /\keeps_key(strlit "ts")builder_fill_member allocation=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qz1a03.

Import Qz1a04 Qz1758 Qz211a Qz162.

(* The account index allocation keeps the runtime tables owning the extended regions. *)
Theorem allocation_ext_runtime {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X:word 64->N->Prop):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1d.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
index_message_separation s msg ->runtime_tables_owning s bs tx msg fence first(fun b k=>owns b k \/X b k) ->
evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
(forall hp,heap_ptr_at s hp ->exists top,heap_ptr_at t top /\w2n hp<=w2n top) ->
runtime_tables_owning t bs tx msg fence first(fun b k=>owns b k \/X b k).
Proof.
intros owns M Base Root Low Before Hi Align KB Init Sep Ext Run Grow.
destruct(registered_allocation_runtime_with_words initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv
M Base Root Low Before Hi Align KB Init Sep Run)as(Words & Rt & _).
pose proof Ext as(h & os & fs & ws & H & _ & _ & _ & _ & _ & _ & _ & BsS & TsS & _).
destruct(runtime_group_snapshot s bs tx msg fence first h _ Ext H)as(old & fresh & warm & Bl & Tr & Wa & Gr & Rec).
destruct(Grow h H)as(top & Ht & Le).
pose proof Rt as(h2 & _ & _ & _ & H2 & Al2 & Max2 & _ & _ & _ & _ & _ & BsT & TsT & _).
unfold heap_ptr_at in Ht,H2;rewrite Ht in H2;injection H2 as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(Rec t top Ht Al2(conj Le Max2));[rewrite BsT,BsS;reflexivity|rewrite TsT,TsS;reflexivity|exact Dom|exact Byte|].
intros a C;apply(Words h old fresh warm H Bl Tr Wa);[|exact C].
split;[|exact(proj2 Gr)].
intros r I;destruct(proj1 Gr r I)as(R & A);split;[exact R|intros b k c m O S;exact(A b k c m(or_introl O)S)].
Qed.
End Qz26a5.

Module Qz26a6.
Import Base Classical.
Import words.
Import panSem.
Import Qz1550 Qz154e Qz14f2 Qz14e9 Qz14be Qz151c Qzd62 Qz162 Qz50 Qz14e3 Qz151e.

Open Scope N_scope.

Import finite_map.
Import Qz13e7 Qz1441 Qz14f1.
Import Qz1551 Qz151c Qz14f2 Qzd6c Qzf0b Qzd77 Qz889 Qzc30 Qz6b0 Qz9fd Qzc2d Qz162 Qz4b Qzd64 Qzd63 Qzeb7 Qz6b5 Qzdb.

Import Qz1552 Qz1550 Qz151a Qz211a Qz67b Qzd5f.

(* At the catalog entry the account index is apart from the key buffer and from storage segments lying above the read ceiling. *)
Theorem index_seed_apart {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling sources:
runtime_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
(forall b len,storage_iterator_segments sources b len ->ceiling<=w2n b) ->
exists hp index,heap_ptr_at s hp /\FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address index)) /\
table_bytes index=28 /\instance_ready s hp index /\apart_from(with_builder_buffer(storage_iterator_segments sources)buf)index.
Proof.
intros(hp & segments & records & zones & old & fresh & index & H & Dir & B & T & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & SepI & Floor & FB & Regions & Reads)Above.
exists hp,index;split;[exact H|split;[exact Name|split;[exact Width|split;[exact Ready|]]]].
intros b len c k[Sg|Sb]Seg.
- pose proof(proj2 Reads index Name Ready c k Seg);pose proof(Above b len Sg);unfold segment_apart;lia.
- exact(Scratch b len c k Sb Seg).
Qed.
End Qz26a6.

Module Qz26a7.
Import Base Classical.
Import words.
Import panSem.
Import Qz1550 Qz154e Qz14f2 Qz14e9 Qz14be Qz151c Qzd62 Qz162 Qz50 Qz14e3 Qz151e.

Open Scope N_scope.

Import finite_map.
Import Qz13e7 Qz1441 Qz14f1.
Import Qz1551 Qz151c Qz14f2 Qzd6c Qzf0b Qzd77 Qz889 Qzc30 Qz6b0 Qz9fd Qzc2d Qz4b Qzd64 Qzd63 Qzeb7 Qz6b5 Qzdb.

Import Qz1552 Qz1550 Qz151a Qz211a Qz67b.

Import Qz26a6 Qz1a20 Qzefa Qz1444 Qzd5f Qz162.

(* Every named ready account index is apart from the given regions and the key buffer. *)
Definition index_apart_kai {F}(s:state 64 F)(segs:word 64->N->Prop)(buf:word 64):=
forall h r,heap_ptr_at s h ->instance_ready s h r ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address r)) ->
apart_from(with_builder_buffer segs buf)r.

Lemma kai_origin {F}(s t:state 64 F)segs buf:
builder_index_origin s t ->index_apart_kai s segs buf ->index_apart_kai t segs buf.
Proof. intros O K h r H R N;destruct(O h r H R N)as(hp & Hs & Rs & Ns);exact(K hp r Hs Rs Ns). Qed.

(* The same account index named and ready before and after a step preserves the index origin. *)
Lemma same_index_origin {F}(s t:state 64 F)hp top ix:
heap_ptr_at s hp ->instance_ready s hp ix ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
heap_ptr_at t top ->instance_ready t top ix ->FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address ix)) ->
builder_index_origin s t.
Proof.
intros H R N Ht Rt Nt h q P Rq Nq.
assert(A:table_address q=table_address ix)by(rewrite Nt in Nq;injection Nq as E;symmetry;exact E).
assert(E:q=ix)by exact(reusable_address_unique t h top q ix(fresh_instance_is_reusable t h q Rq)(fresh_instance_is_reusable t top ix Rt)A).
subst q;exists hp;exact(conj H(conj R N)).
Qed.

(* The seed at the catalog entry. *)
Lemma kai_seed {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling sources:
runtime_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
(forall b len,storage_iterator_segments sources b len ->ceiling<=w2n b) ->
index_apart_kai s(storage_iterator_segments sources)buf.
Proof.
intros C Above h r Hh Rr Nr.
destruct(index_seed_apart s bs pl rows n bo arr tx log buf cell directory floor ceiling sources C Above)as(hp & ix & H & N & _ & R & Ap).
assert(h=hp)by(unfold heap_ptr_at in Hh,H;rewrite H in Hh;now injection Hh);subst h.
assert(A:table_address r=table_address ix)by(rewrite N in Nr;injection Nr as E;symmetry;exact E).
assert(E:r=ix)by exact(reusable_address_unique s hp hp r ix(fresh_instance_is_reusable s hp r Rr)(fresh_instance_is_reusable s hp ix R)A).
subst r;exact Ap.
Qed.
End Qz26a7.

Module Qz26a8.
Import Base Classical.
Import words.
Import panSem.
Import Qz1550 Qz154e Qz14f2 Qz14e9 Qz14be Qz151c Qzd62 Qz162 Qz50 Qz14e3 Qz151e.

Open Scope N_scope.

Import finite_map.
Import Qz13e7 Qz1441 Qz14f1.
Import Qz1551 Qz151c Qz14f2 Qzd6c Qzf0b Qzd77 Qz889 Qzc30 Qz6b0 Qz9fd Qzc2d Qz4b Qzd64 Qzd63 Qzeb7 Qz6b5 Qzdb.

Import Qz1552 Qz1550 Qz151a Qz211a Qz67b.

Import Qz26a6 Qz1a20 Qzefa Qz1444 Qzd5f Qz162.

Import Qz26a7.

(* One named ready account index apart from the regions gives the apartness for every named ready index. *)
Lemma kai_unique {F}(t:state 64 F)(segs:word 64->N->Prop)(buf:word 64)top ix:
heap_ptr_at t top ->instance_ready t top ix ->FLOOKUP(globals t)(builder_index_name false)=Some(ValWord(table_address ix)) ->
apart_from(with_builder_buffer segs buf)ix ->index_apart_kai t segs buf.
Proof.
intros H R N Ap h r Hh Rr Nr.
assert(h=top)by(unfold heap_ptr_at in Hh,H;rewrite H in Hh;now injection Hh);subst h.
assert(A:table_address r=table_address ix)by(rewrite N in Nr;injection Nr as E;symmetry;exact E).
assert(E:r=ix)by exact(reusable_address_unique t top top r ix(fresh_instance_is_reusable t top r Rr)(fresh_instance_is_reusable t top ix R)A).
subst r;exact Ap.
Qed.
End Qz26a8.

Module Qz26a9.
Import Qz151a.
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
Import Qz18cb Qz175c Qzf0b Qzd6b Qzd6c Qzd62 Qzd68 Qz1545 Qz1543 Qz1759.
Import Qzdea Qzd66 Qz151a Qz13e6 Qz1d Qz1753 Qz46 Qz50 Qz2ff.
Import Qz11fa Qz1553 Qz18b4 Qz2f5 Qz1758.
Local Abbreviation allocation:=(index_record_alloc false).
Import Qz14a4 Qz14be Qz14e8 Qz1759 Qz151c Qz151a Qz1a05 Qz1514 Qz14f1 Qz14e7 Qz1756 Qzd78 Qz1429 Qz14d5 Qz9fa Qz1757 Qz150d.

Import Qz1a06 Qz1444 Qz19ae Qz9ec.

Import Qz269a Qz19b6 Qz14f3.


Import Qz26a4 Qz26a5 Qz211b Qz26a7 Qz26a8 Qz211a Qz1654 Qzd5f.
(* Keep the original sources and their separation even when allocation relocates the index. *)
Theorem allocation_carry {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(fence0:word 64)(len0:N)(sources:word 64->N->Prop)(b0:state 64 F):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) in
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1d.entry_call initial allocation s ->
sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->has_word s(strlit "kb")buf ->
let segs:=sources in
let ext:=fun p k=>owns p k \/ segs p k in
Tables s ->index_message_separation s msg ->rows_at_base s bs arr ->
runtime_tables_owning s bs tx msg fence first ext ->owns_kept segs b0 s ->
index_apart_kai s segs buf ->(forall p k,segs p k ->w2n buf+64<=w2n p) ->
evaluate(allocation,s)=(Some(panSem.Return rv),t) ->
Tables t /\rows_at_base t bs arr /\runtime_tables_owning t bs tx msg fence first ext /\
owns_kept segs b0 t /\index_apart_kai t segs buf.
Proof.
intros owns Tables M Base Root Low Before Hi Align KB segs ext Init Sep R0 Ex Keep Kai Above Run.
destruct(registered_account_index_allocation_slab initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv fence0 len0 M Base Root Low Before Hi Align KB Init Sep R0 Run)as(Final & Rows).
pose proof(registered_scan_with_tables s bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns _ Init)as Plain.
pose proof Plain as(_ & hp & parts & records & zones & old & fresh & ix & H & Dir & Bl & Tr & G & Strong & SX & Name & Width & Order & Ready & _).
pose proof Ex as(h & os & fs & ws & Ph & Al & Max & BTx & Tx & Fence & After & Top & Bg & Tg & Br & Trow & Warm & Gr & Unique & Bounds).
assert(h=hp)by(unfold heap_ptr_at in Ph,H;rewrite H in Ph;now injection Ph);subst h.
assert(Range:forall p n,with_builder_buffer segs buf p n ->88<=w2n p /\24<=n /\w2n p+n<=w2n hp).
{ intros p len [S|(-> & ->)];[exact(Bounds p len (or_intror S))|unfold sourceBase in Low;lia]. }
destruct(index_allocation_updates_row_origin initial s t hp ix buf rv segs M Base Root H Al ltac:(lia) Max Width Ready
(Kai hp ix H Ready Name) Range Align ltac:(pose proof(w2n_lt tx);lia) KB Name Run)
as(top & arrays & Ptr & A & Span & New & Ap & Origin & Words).
pose proof(proj1 Span)as Grow.
assert(Kt:owns_kept segs b0 t).
{ intros b len a S C;pose proof(Above b len S);destruct C as(Lo & End).
rewrite(Words b len a S(conj Lo End)ltac:(right;lia));exact(Keep b len a S(conj Lo End)). }
refine(conj Final(conj Rows(conj _(conj Kt _)))).
- apply(allocation_ext_runtime initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv segs M Base Root Low Before Hi Align KB Plain Sep Ex Run).
intros p P;unfold heap_ptr_at in P,H;rewrite H in P;injection P as <-;exists top;auto.
- refine(kai_unique t segs buf top (replace_arrays ix arrays) Ptr New _ Ap).
pose proof(path_code _ _ (proj1 M) _ _ Root)as C.
rewrite(run_keeps_key _ _ (proj1 fill_preserves_builder_index)(allocation,s) C (proj2 fill_preserves_builder_index) _ _ Run);exact Name.
Qed.
End Qz26a9.

Module Qz26aa.
Import Qzd62.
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
Import Qz15c0 Qz151c Qz14f1 Qz14d5 Qz1514 Qz14f2 Qz14be Qz1441 Qz13e7 Qz1444 Qz15bf.
Import alignment.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).

Import Qz15c6 Qz15c4 Qzf0b Qzd6c Qzd6b Qz1554 Qz15bb Qzefa Qz1444 Qzd68 Qz15c7 Qz154f Qz1553 Qz14f3 Qz154e.
Import Qz15ce Qz18ac Qz18e8.
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz175c Qz18e9 Qz1759 Qz18eb.
Import Qz18ec Qz18aa Qz994 Qzdfa Qz15ce Qz9dc Qz50 Qz6b0 Qz1.
Import Qz1a12 Qzcfa Qz9b7.
Import SourceSemantics Parameters.
Import Qz18d1 Qz1a13 Qz18d2 Qz891 Qz29d Qz9e3 Qz436 Qz22 Qz60f Qz9ff.
Import Qz1e52 Qz1458 Qz13e6.
Import alignment.
Import Qz1a06 Qz1e53 Qz437.

Import Qz2653 Qz2699 Qz269a Qz19ae Qz9ec.

Import Qz19bb Qz1a07 Qz1e55.
Import Qz1a0b Qz1e56 Qz1444 Qzefa Qz1a20 Qz1e57 Qz19b6 Qz19e2 Qz19fe Qz1e54 Qz18b4 Qz19b5.
Import Qz1a0f Qz1e58 Qz1967.
Import Qz1a35 Qz1a22 Qz1a27 Qz1a28 Qz1a2e Qz1a34 Qz1a29 Qz843 Qz1e59.
Import Qzd78 Qz1e5a Qz1654 Qzc77 Qz316 Qz31a Qz2f4 Qz5dd Qz78e Qzcfa Qzefd Qzd0d Qzd19 Qz151a Qzd5f.

Import Qz26a3 Qz26a9 Qz26a7 Qz211a Qz14f3.

Definition source_carry {F}(b0 u:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 (sources:word 64->N->Prop) :=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let segs:=sources in
registered_scan_with u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun _ parts records zones=>catalog_protected_region parts records zones fence0 len0) /\
runtime_tables_owning u bs tx msg fence first(fun b k=>owns b k \/ segs b k) /\
owns_kept segs b0 u /\ index_apart_kai u segs buf.

Lemma source_carry_frame {F}(u v b0:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 (sources:word 64->N->Prop):
state_frame v=state_frame u ->
source_carry b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources ->
source_carry b0 v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources.
Proof.
intros E (S & Ex & K & A).
destruct(triple_frame u v b0 bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first _ _ fence0 len0 sources E (conj S(conj Ex K)))as(Sv & Ev & Kv).
exact(conj Sv(conj Ev(conj Kv(kai_origin _ _ _ _ (builder_index_origin_frame u v E) A)))).
Qed.

Theorem miss_carry input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret
(X:word 64->N->Prop) prefix (fence0:word 64)(len0:N)(sources:word 64->N->Prop)(b0:state 64 HostMemory.HostMemory):
let Carry:=fun u=>source_carry b0 u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources in
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out (builder_read_bind false) s ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n sponge_frontier) in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
Tables s ->has_word s(strlit "addr")addr ->gas_cell s tx 16=Word aw ->indexed_row_key s aw addr ->has_word s(strlit "kb")buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->index_message_separation s msg ->
rows_at_base s bs arr ->88<=w2n(block_key_address bs) ->w2n(block_key_address bs)+24<=w2n bo ->w2n bo<=w2n arr+128 ->w2n arr+128<=w2n buf ->
X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,heap_ptr_at s h ->instance_ready s h r ->gas_cell s bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len) ->
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(indexed_storage_scan_ownership X s dir packet) ->
named_storage_index_span s dir buf ->scan_index_separation s bs ->
(forall p k,sources p k ->w2n buf+64<=w2n p) ->Carry s ->
evaluate(builder_read_bind false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Carry t.
Proof.
intros Carry owns Tables D start Root At Nib lo L F I U P Init Arg Slot Row KB Low Hi Align Stable R0 K88 KBo BoArr ArrBuf Old EndPrefix Block Indexed Span InitialSep Above Cs Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(C:code s=guest_table)by exact(path_code _ _ (proj1 M) _ _ Full).
assert(Frame:forall u v,state_frame v=state_frame u ->Tables u ->Tables v).
{ intros u v Eq;exact(registered_scan_tables_frame u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Eq). }
destruct(builder_after_getter false _ s s t addr buf ret C (reached_root _ _) Arg KB Run)
as(g & m & a & z & v & G & En & Ga & Read & A & After & Key & Alloc & Exit & Cl & Time).
assert(Sg:gas_cell g tx 16=Word aw)by(change(gas_cell(state_frame g)tx 16=Word aw);now rewrite En).
assert(Rg:indexed_row_key g aw addr)by(change(indexed_row_key(state_frame g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)nibble_key=Some(ValWord nib))by(change(FLOOKUP(globals(state_frame g))nibble_key=Some(ValWord nib));now rewrite En).
pose proof(initialized_prior_account_separation input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root
(reached_trans _ _ _ _ _ _ At G) Ng L F I U P (Frame s g En Init) (index_separation_same_frame s g msg En Stable) Low Hi Ga Sg Rg Read ltac:(lia))as Safe.
pose proof(index_separation_same_frame m a msg After Safe)as Sa.
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n sponge_frontier)with 2701132496 in L;unfold sourceBase;lia).
pose proof(reached_trans _ _ _ _ _ _ Full A)as AR.
destruct(initialized_prior_account_rows input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root
(reached_trans _ _ _ _ _ _ At G) Ng L F I U P (Frame s g En Init) Ga Sg Rg Read ltac:(lia)(represented_rows_frame s g bs _ En R0)K88 KBo BoArr)as(RowsM & XM).
assert(SgT:=indexed_storage_ownership_frame s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Indexed).
assert(BlockG:forall h r,heap_ptr_at g h ->instance_ready g h r ->gas_cell g bs 72=Word(table_address r) ->forall b len,instance_segments r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(heap_ptr_at(state_frame g)hp)in Hp;now rewrite En in Hp|change(instance_ready(state_frame g)hp r)in R;now rewrite En in R|change(gas_cell(state_frame g)bs 72=Word(table_address r))in S;now rewrite En in S]. }
destruct(initialized_prior_account_indexed_scan input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root (reached_trans _ _ _ _ _ _ At G) Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg (named_storage_span_frame s g dir buf En Span)(scan_index_separation_frame s g bs En InitialSep) Read ltac:(lia))as(OriginM & SpanM & SepM & WM & Y & Ext & Track & Origin & BlockM & Reg).

destruct(source_carry_frame s g b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources En Cs)as(Sl & Ex & Ke & Ka).
destruct(prior_account_triple input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v fence0 len0 sources b0 D Root
(reached_trans _ _ _ _ _ _ At G) Ng L F I U P (conj Sl(conj Ex Ke)) Ga Sg Rg
ltac:(intros p k1 Seg;specialize(Above p k1 Seg);lia) Read ltac:(lia))as(Sm & Em & Km).
assert(Cm:Carry m)by exact(conj Sm(conj Em(conj Km(kai_origin _ _ _ _ Origin Ka)))).
destruct(source_carry_frame m a b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources After Cm)as(SlA & Ea & Ka0 & Ka1).
destruct(allocation_carry start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret fence0 len0 sources b0 M
(declaration_base _ _ _ D) AR B Low Hi Align Key SlA Sa (represented_rows_frame m a bs _ After RowsM) Ea Ka0 Ka1 Above Alloc)
as(Sz & _ & Ez & Kz & Iz).
exact(source_carry_frame z t b0 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence0 len0 sources Exit (conj Sz(conj Ez(conj Kz Iz)))).
Qed.
End Qz26aa.

Module Qz26ab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz20dc Qz2692 Qz25eb Qz2693 Qz2694 Qzd62 Qz146a Qzdb Qz2f5 Qzd68 Qz46 Qzd64 Qz19bb Qz17 Qzd63 Qz7e Qz67b Qz9fd Qz9ae Qz1654 Qz5f6 Qz9f7.
Open Scope N_scope.
Import alignment.

Import Parameters.

Lemma scan_data_above_payload {F}(s t:state 64 F)ws bs pl msg X item:
88<=w2n pl ->memaddrs t=memaddrs s ->be t=be s ->
owns_kept X s t ->(forall a,w2n pl+64<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->
scan_cache_data s ws bs pl msg X item ->scan_cache_data t ws bs pl msg X item.
Proof.
intros Low Dom Byte Keep Early (PW & Placed & (D & Slot) & Size & Older & (h & L & W & Wide & Live) & Loc & High).
pose proof Placed as(lo & hi & Min & Forest).
pose proof Forest as(tab & bound & kinds & live & child & At & End & _).
unfold gas_cell in Slot;rewrite Slot in At;injection At as <-.
split;[exact PW|split].
- exists lo,hi;split;[exact Min|].
refine(cache_bounded_frame s t ws bs lo hi _ Forest Slot Older _).
intros a A B;apply Early;lia.
- split;[split;[now rewrite Dom|unfold gas_cell;rewrite Early;[exact Slot|rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia|rewrite frame_slot_offset by(pose proof(w2n_lt bs);lia);lia]]|].
refine(conj Size(conj Older(conj _ (conj Loc High)))).
exists h;refine(conj L(conj W(conj Wide _))).
refine(table_contents_frame s t h h _ _ _ (table_lanes item)_ Live(N.le_refl _)W eq_refl Dom Byte _).
intros b len a J C;destruct(Loc b len J)as[(P & E)|A].
+ unfold contained_word in C;apply Early;lia.
+ exact(Keep b len a(High b len(conj J A))C).
Qed.

Definition scan_input_words (pl bs a:word 64):=w2n pl+64<=w2n a /\w2n a+8<=w2n bs.

Lemma scan_input_word_owned bs pl rows n bo arr tx log buf fence first packet stop lo a:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
88<=w2n a ->lo<=w2n a ->w2n bs<=w2n buf ->
scan_input_words pl bs a ->index_scan_word owns lo bs arr buf a.
Proof.
intros owns L A B (Start & End);split;[lia|split;[lia|split;[now left|split;[left;lia|]]]].
exists(n2w 88),(w2n bs+80-88);split.
- unfold owns,add_interval,message_table_regions,plus_tx_record,withdrawal_block_regions.
left;left;left;right;right;right;right;right;auto.
- unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Qz26ab.

Module Qz26ac.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz90 Qz1553 Qzf0b Qz5 Qz162.
Open Scope N_scope.
Import Ast.
Import Qz2640 Qz25eb Qz2692 Qz2694 Qz26aa Qz1654 Qz9fd Qz13e7 Qz26a7 Qzd5f Qzd6b Qzd68 Qzd62.
Local Opaque guestAst guest_table.

Definition initial_scan_cache {F}(s:state 64 F)bs pl tx msg fence first X:=
88<=w2n pl /\exists ws item,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\
scan_cache_data s ws bs pl msg X item /\
runtime_tables_owning s bs tx msg fence first(scan_high_arrays msg item).

Definition account_ceiling {F}(s:state 64 F)(fence:word 64):=
forall h ix,heap_ptr_at s h ->instance_ready s h ix ->
FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
forall p k,instance_segments ix p k ->w2n p+k<=w2n fence.

Lemma carry_cache_arrays {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first len0 X R (Used:Prop):
source_carry s s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 R ->
account_ceiling s fence ->(forall hp,heap_ptr_at s hp ->w2n hp<=w2n fence+len0) ->
(Used ->initial_scan_cache s bs pl tx msg fence first X) ->
exists Y:word 64->N->Prop,
source_carry s s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence len0 (fun b len=>R b len \/Y b len) /\
(forall p k,Y p k ->w2n fence<=w2n p /\w2n p+k<=w2n fence+len0) /\
(Used ->exists ws item,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\
scan_cache_data s ws bs pl msg X item /\Y=scan_high_arrays msg item).
Proof.
intros (Slab & RT & Keep & Kai) Ceiling Limit Seed.
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(Choose:exists Y:word 64->N->Prop,runtime_tables_owning s bs tx msg fence first Y /\
(forall p k,Y p k ->w2n msg+176<=w2n p) /\
(Used ->exists ws item,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\
scan_cache_data s ws bs pl msg X item /\Y=scan_high_arrays msg item)).
{ destruct(classic Used)as[A|No].
- destruct(Seed A)as(_ & ws & item & W & Data & Live).
exists(scan_high_arrays msg item);split;[exact Live|split;[intros p k J;exact(proj2 J)|]].
intros _;exists ws,item;auto.
- exists(fun _ _=>False);split;[exact(runtime_subset s bs tx msg fence first (fun _ _=>False) _ RT ltac:(intros p k C;contradiction))|].
split;[intros p k C;contradiction|contradiction]. }
destruct Choose as(Y & Live & Start & Bind).
pose proof Live as(h & os & fs & ws & H & _ & _ & _ & _ & FM & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
exists Y;split;[|split;[|exact Bind]].
- refine(conj Slab(conj(runtime_combine s bs tx msg fence first owns R Y RT Live)(conj(fun _ _ _ _ _=>eq_refl)_))).
intros hp ix P Ready Named b len c k [[S|Z]|B] J.
+ exact(Kai hp ix P Ready Named b len c k(or_introl S)J).
+ right;pose proof(Ceiling hp ix P Ready Named c k J);pose proof(Start b len Z);lia.
+ exact(Kai hp ix P Ready Named b len c k(or_intror B)J).
- intros p k Z;pose proof(Start p k Z);pose proof(Bounds p k Z);pose proof(Limit h H);lia.
Qed.

Import Qz50 Qz1a51 Qz1657 Qzefa Qz1444 Qz1552 Qz26ab Qz19bb.

Lemma initial_cache_enter {F}(s t:state 64 F)bs pl tx msg fence first X:
state_frame t=state_frame s ->initial_scan_cache s bs pl tx msg fence first X ->
initial_scan_cache t bs pl tx msg fence first X.
Proof.
intros E (L & ws & item & W & Data & RT).
assert(G:globals t=globals s)by exact(f_equal (@globals 64 F) E).
split;[exact L|exists ws,item;split;[now rewrite G|]].
split;[exact(scan_data_frame s t ws bs pl msg X item L E Data)|].
refine(runtime_tables_heap_frame s t bs tx msg fence first _ RT (f_equal (@memaddrs 64 F) E)(f_equal (@be 64 F) E) _ _).
- intros k _;now rewrite G.
- intros a _;exact(f_equal(fun z=>memory z a)E).
Qed.

Lemma account_ceiling_entry {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor fence:
state_frame t=state_frame s ->runtime_catalog_before s bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->
account_ceiling t fence.
Proof.
intros E (hp & segments & records & zones & old & fresh & index & H & Dir & B & T & G & Strong & Sep & Name & Width & Order & Ready & Apart & Scratch & SepI & Floor & FB & Regions & Reads)
h ix P R N.
rewrite(f_equal (@globals 64 F) E:globals t=globals s),Name in N;injection N as A.
assert(ix=index)by exact(reusable_address_unique s h hp ix index
(fresh_instance_is_reusable _ _ _(Qz1657.ready_frame t s h ix (eq_sym E)R))
(fresh_instance_is_reusable _ _ _ Ready)(eq_sym A)).
subst ix;exact(proj2 Reads index Name Ready).
Qed.

Import Qz2693 Qz17 Qz7e Qz146a Qz5f6 Qz2f5 Qz9ae.
Lemma scan_arrays_after_accounts {F}(s t:state 64 F)bs pl tx msg X ws item:
mapped s ->reached builder_incorporation_call s storage_outer_tail t ->
88<=w2n pl ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
scan_cache_data s ws bs pl msg X item ->memaddrs t=memaddrs s ->be t=be s ->
index_scan_observations s t tx (scan_input_words pl bs) ->
owns_kept(scan_high_arrays msg item)s t ->scan_payload t t bs pl msg X.
Proof.
intros M At L W Data Dom Byte (_ & Keep) High.
split;[exact L|exists ws,item;split].
- rewrite(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) builder_incorporation_call s _ _ (proj1 M)
ltac:(vm_compute;reflexivity) At));exact W.
- pose proof Data as(_ & _ & _ & _ & _ & _ & _ & InX).
refine(scan_data_extend t ws bs pl msg (scan_high_arrays msg item) X item _ (fun b len J _=>InX b len J)).
exact(scan_data_above_payload s t ws bs pl msg _ item L Dom Byte High
(fun a A E=>Keep a(conj A E))(scan_data_extend s ws bs pl msg X _ item Data(fun b len J _=>J))).
Qed.
End Qz26ac.

Module Qz26ad.
Import list.
Import pan_commonProps.
Import Qz1758 Qz11fa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qz1460 Qz67b Qz183 Qz162 Qz46 Qz9fd Qz39b Qz5f5 Qz5f6 Qz1d Qz17 Qz3 Qz5 Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz1532 Qz14bc Qz152b Qz1530 Qz1523 Qz14bb Qz1525 Qz14f3 Qz14be Qz14f2 Qz14bd Qz66d Qz14eb Qz1467 Qz148f Qz153b Qz1490 Qz9dc Qz13e6 Qz5f7.
Open Scope N_scope.
Import Qz174c Qzf0b Qz1554 Qz889 Qzc30 Qz6b0 Qzd66 Qz183 Qz154e Qz150d Qz14f3 Qzc2d Qz6b5 Qzd6c Qz67e Qz1430 Qz14f2 Qzefa Qzdb Qz1444 Qzd63.
Import Qz14ef Qz1753 Qz174d Qz1751.
Import Qz1754 Qz153c Qz154c Qz14d5 Qz14e3 Qz152b.
Import Qz1757 Qz1756 Qz1755 Qz1531 Qz146a Qz13e7 Qz1752 Qz1443 Qz14e9.
Import Qz1759 Qz175b Qzd6b Qz14f1.
Import Qz175c Qz18aa Qz19b2 Qz15cb Qz109f Qz12dd Qz100d Qz65a Qz659.
Import Qz19b3 Qz19b4 Qz18b4 Qz19b5.
Import Qz19b6 Qz19e2.
Import Qz1a02.
Import Qz1a0b Qz1a0d.
Import Qz1a0f Qz1a10.
Import Qz1a11 Qz1968 Qz1a0e Qz1a0c Qz7f.
Import Qz9f7.
Import Qz13e5 Qz6b3 Qz1a3b Qz1445 Qz19fe Qz2f5 Qz1427.
Import Qz1a3c.
Import Qzdea Qzd68 Qzd64 Qzd62 Qz2645 Qz1441 Qz2649 Qzd54.
Import Qz264b Qz1642 Qz1a03.
Import Qzd78 Qz15ce Qz264d.

Import Qz264e Qz1967 Qz11fa Qz9fd Qz67b Qz1654 Qz46.

(* With the packet interval owned, every runtime lookup cell lies in a region apart from the 96-byte packet window. *)
Lemma lookup_cells_apart_packet {F}(s:state 64 F)bs tx msg(owns:word 64->N->Prop)(packet:word 64)(len:N):
owns packet len ->96<=len ->w2n bs+80<=w2n packet ->w2n tx+72<=w2n packet ->w2n msg+176<=w2n packet ->
covers_runtime_lookup s bs tx msg owns(fun b n=>segment_apart b n packet 96).
Proof.
intros Own Len Bs Tx Msg hp old fresh warm _ _ _ _(Ready & _) a Cell.
destruct Cell as[C|[C|[C|(r & b & k & I & S & W)]]].
- exists bs,80;split;[unfold segment_apart;lia|exact C].
- exists tx,72;split;[unfold segment_apart;lia|exact C].
- exists msg,176;split;[unfold segment_apart;lia|exact C].
- exists b,k;split;[|exact W].
destruct(Ready r I)as(_ & Ap);specialize(Ap packet len b k Own S);unfold segment_apart in *;lia.
Qed.

(* The Publish step keeps the transaction outer words (tx+32 cell and the outer table segments). *)
Theorem publish_outer_words {F}(tailfin before:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)(packet:word 64)(len:N):
runtime_tables_owning tailfin bs tx msg fence first owns ->owns packet len ->96<=len ->
w2n bs+80<=w2n packet ->w2n tx+72<=w2n packet ->w2n msg+176<=w2n packet ->w2n packet+96<=dimword 64 ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) ->
transaction_outer_words tailfin before tx.
Proof.
intros Tables Own Len Bs Tx Msg Fit0 Keep.
apply(transaction_outer_from_workspace tailfin before bs tx msg fence first owns _ Tables
(lookup_cells_apart_packet tailfin bs tx msg owns packet len Own Len Bs Tx Msg)).
intros b n a Ap(Lo & Hi);apply Keep;intros i Li E;subst a.
rewrite frame_slot_offset in Lo,Hi by lia;unfold segment_apart in Ap;lia.
Qed.
End Qz26ad.

Module Qz26ae.
Import list.
Import pan_commonProps.
Import Qz1758 Qz11fa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qz1460 Qz67b Qz183 Qz162 Qz46 Qz9fd Qz39b Qz5f5 Qz5f6 Qz1d Qz17 Qz3 Qz5 Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz1532 Qz14bc Qz152b Qz1530 Qz1523 Qz14bb Qz1525 Qz14f3 Qz14be Qz14f2 Qz14bd Qz66d Qz14eb Qz1467 Qz148f Qz153b Qz1490 Qz9dc Qz13e6 Qz5f7.
Open Scope N_scope.
Import Qz174c Qzf0b Qz1554 Qz889 Qzc30 Qz6b0 Qzd66 Qz183 Qz154e Qz150d Qz14f3 Qzc2d Qz6b5 Qzd6c Qz67e Qz1430 Qz14f2 Qzefa Qzdb Qz1444 Qzd63.
Import Qz14ef Qz1753 Qz174d Qz1751.
Import Qz1754 Qz153c Qz154c Qz14d5 Qz14e3 Qz152b.
Import Qz1757 Qz1756 Qz1755 Qz1531 Qz146a Qz13e7 Qz1752 Qz1443 Qz14e9.
Import Qz1759 Qz175b Qzd6b Qz14f1.
Import Qz175c Qz18aa Qz19b2 Qz15cb Qz109f Qz12dd Qz100d Qz65a Qz659.
Import Qz19b3 Qz19b4 Qz18b4 Qz19b5.
Import Qz19b6 Qz19e2.
Import Qz1a02.
Import Qz1a0b Qz1a0d.
Import Qz1a0f Qz1a10.
Import Qz1a11 Qz1968 Qz1a0e Qz1a0c Qz7f.
Import Qz9f7.
Import Qz13e5 Qz6b3 Qz1a3b Qz1445 Qz19fe Qz2f5 Qz1427.
Import Qz1a3c.
Import Qzdea Qzd68 Qzd64 Qzd62 Qz2645 Qz1441 Qz2649 Qzd54.
Import Qz264b Qz1642 Qz1a03.
Import Qzd78 Qz15ce Qz264d.

Import Qz264e Qz1967 Qz11fa Qz9fd Qz67b Qz1654 Qz46.

Import Qz26ad Qz1758 Qz162.

(* The Publish step keeps the runtime tables owning any regions that include the packet interval. *)
Theorem publish_runtime_tables {F}(tailfin before:state 64 F)bs tx msg fence first(owns:word 64->N->Prop)(packet:word 64)(len:N):
runtime_tables_owning tailfin bs tx msg fence first owns ->owns packet len ->96<=len ->
w2n bs+80<=w2n packet ->w2n tx+72<=w2n packet ->w2n msg+176<=w2n packet ->w2n packet+96<=dimword 64 ->
FLOOKUP(globals before)(strlit "heap_ptr")=FLOOKUP(globals tailfin)(strlit "heap_ptr") ->
FLOOKUP(globals before)(strlit "bs")=FLOOKUP(globals tailfin)(strlit "bs") ->
FLOOKUP(globals before)(strlit "ts")=FLOOKUP(globals tailfin)(strlit "ts") ->
memaddrs before=memaddrs tailfin ->be before=be tailfin ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) ->
runtime_tables_owning before bs tx msg fence first owns.
Proof.
intros Tables Own Len Bs Tx Msg Fit0 Kh Kbs Kts Dom Byte Keep.
pose proof Tables as(h & os & fs & ws & H & Ah & Hi & _).
destruct(runtime_group_snapshot tailfin bs tx msg fence first h owns Tables H)as(old & fresh & warm & Bl & Tr & Wa & G & Rec).
assert(Hb:heap_ptr_at before h)by(unfold heap_ptr_at in *;rewrite Kh;exact H).
apply(Rec before h Hb Ah(conj(N.le_refl _)Hi)Kbs Kts Dom Byte).
intros a C;destruct(lookup_cells_apart_packet tailfin bs tx msg owns packet len Own Len Bs Tx Msg h old fresh warm H Bl Tr Wa G a C)as(b & k & Ap & W).
apply Keep;intros i Li E;subst a;destruct W as(Lo & Up);rewrite frame_slot_offset in Lo,Up by lia;unfold segment_apart in Ap;lia.
Qed.
End Qz26ae.

Module Qz26af.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz1cc4 Qz1f40 Qz2640 Qz2692 Qz25eb Qz2693 Qz26ac Qz1f39 Qzd62 Qz3 Qz2f5 Qzd68 Qz1a01 Qz46 Qz17 Qz26ae Qz155e Qz19d Qz7e Qz4b9 Qzf0b Qz67b Qz9ae Qz5f5 Qz162 Qz9f7.
Open Scope N_scope.

Import lemmas.
Import list.
Import extra.
Definition scan_exit_cache {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet :=
exists ws item kb,w2n pl+64<=w2n ws /\cache_prefix s ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first /\
cache_placed s ws bs /\cache_locations pl bs msg item /\
forall b len,scan_high_arrays msg item b len ->segment_apart b len packet 96.

Lemma publish_scan_cache {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet (stop dir:word 64):
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
runtime_tables_owning s bs tx msg fence first owns ->
88<=w2n pl ->w2n buf+64<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory s a) ->
(forall k,List.In k startup_catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
scan_exit_cache s bs pl rows n bo arr tx log buf msg fence first packet ->
initial_scan_cache t bs pl tx msg fence first (first_beacon_physical_regions t dir buf packet).
Proof.
intros owns RT L B Packet End D Byte Keep Keys World
(ws & item & kb & PW & (Live & _ & _ & hp & old & fresh & warm & Layout & Away) & Placed & Loc & Gap).
pose proof Live as(h & Ptr & _ & _ & _ & W & Slot & Width & Older & Ready).
destruct Layout as(H & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Bl & Tr & Wa & G & ND & _).
assert(h=hp)by(unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
assert(Bounds:forall b len,scan_high_arrays msg item b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ destruct Ready as(Base & _ & Wide & R).
intros b len (J & _);exact(table_contents_segments s hp _ _ _ _ R Base Wide b len J). }
assert(RH:runtime_tables_owning s bs tx msg fence first(scan_high_arrays msg item)).
{ exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 G)]|exact(conj ND Bounds)].
intros r I;split;[exact(proj1(proj1 G r I))|].
intros b len c k (J & _) C;exact(Away r I b len c k(or_intror J)C). }
assert(Fit:w2n packet+96<=dimword 64)by(pose proof(w2n_lt stop);lia).
assert(RU:=runtime_combine s bs tx msg fence first owns (fun _ _=>False) (scan_high_arrays msg item)
(runtime_subset s bs tx msg fence first (fun p k=>owns p k \/False) _ RT ltac:(intros b k [J|[]];exact J)) RH).
pose proof(publish_runtime_tables s t bs tx msg fence first _ packet (w2n stop-w2n packet) RU
(or_introl(or_intror(conj eq_refl eq_refl))) ltac:(lia) ltac:(lia) ltac:(lia) Packet Fit
(Keys (strlit "heap_ptr") ltac:(cbn;tauto)) (Keys (strlit "bs") ltac:(cbn;tauto))
(Keys (strlit "ts") ltac:(cbn;tauto)) D Byte Keep)as After.
split;[exact L|exists ws,item;split;[now rewrite World|split]].
- assert(Data:scan_cache_data s ws bs pl msg (scan_high_arrays msg item) item).
{ exact(conj PW(conj Placed(conj Slot(conj Width(conj Older(conj(ex_intro _ hp Ready)(conj Loc(fun _ _ J=>J)))))))). }
refine(scan_data_extend t ws bs pl msg (scan_high_arrays msg item) _ item _ _).
+ refine(scan_cache_data_kept s t ws bs pl msg _ item L D Byte _ _ Data).
* intros b len a J C;apply Keep;intros i I E;subst a.
pose proof(Gap b len J)as Apart;unfold contained_word in C;unfold segment_apart in Apart.
rewrite frame_slot_offset in C by lia;lia.
* intros a _ E;apply Keep;intros i I Eq;subst a;rewrite frame_slot_offset in E by lia;lia.
+ intros b len J _;destruct(Bounds b len J)as(Start & Size & Top).
left;refine(conj Start(conj Size(conj _ (conj(Gap b len J)_)))).
* intros q Q;unfold heap_ptr_at in Q,H;rewrite Keys in Q by(cbn;tauto);rewrite H in Q;injection Q as <-;exact Top.
* right;pose proof(proj2 J);lia.
- exact(runtime_subset t bs tx msg fence first _ _ After(fun _ _ J=>or_intror(or_intror J))).
Qed.

Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Lemma publish_world_key {F}(sys after tailfin before:state 64 F) child:
mapped sys ->reached sys_body sys process_child_tail after ->
evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord child)),tailfin) ->
reached sys_body sys system_incorporate_then_mark before ->
FLOOKUP(globals before)(strlit "ws")=FLOOKUP(globals tailfin)(strlit "ws").
Proof.
intros M At Child Tail.
destruct(reached_keeps_key _ _ (proj1 decoder_keeps_ws) sys_body sys _ _ (proj1 M)
ltac:(vm_compute;reflexivity) At)as(Safe & Key).
rewrite(run_keeps_key _ _ (proj1 decoder_keeps_ws)(process_child_tail,after)
(path_code _ _ (proj1 M) _ _ At) Safe _ _ Child);cbn [snd];rewrite Key.
exact(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) sys_body sys _ _ (proj1 M)
ltac:(vm_compute;reflexivity) Tail)).
Qed.
End Qz26af.

Module Qz26b0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz1cc4 Qz1f40 Qz2640 Qz2692 Qz25eb Qz2693 Qz26ac Qz1f39 Qzd62 Qz3 Qz2f5 Qzd68 Qz1a01 Qz46 Qz17 Qz26ae Qz155e Qz19d Qz7e Qz4b9 Qzf0b Qz67b Qz9ae Qz5f5 Qz162 Qz9f7.
Open Scope N_scope.

Import lemmas.
Import list.
Import extra.
Import Qz26af Qz1ef1 Qz20dc Qze5f Qz2f5 Qz25f Qz2c3 Qz50 Qz17 Qz1cc4 Qz13e7.

Lemma scan_exit_root {F}(s t last:state 64 F)bs pl rows n bo arr tx log buf msg fence first packet:
mapped s ->evaluate(root_finish,s)=(None,t) ->state_frame last=state_frame t ->
scan_exit_cache s bs pl rows n bo arr tx log buf msg fence first packet ->
scan_exit_cache last bs pl rows n bo arr tx log buf msg fence first packet.
Proof.
intros M Run E (ws & item & kb & PW & Prefix & Placed & Loc & Gap).
pose proof(eq_trans(f_equal (@memory 64 F) E)(root_restore_memory s t Run))as Mem.
change(memory last=memory s)in Mem.
assert(Key:forall k,List.In k table_global_keys \/k=strlit "ws" ->
FLOOKUP(globals last)k=FLOOKUP(globals s)k).
{ intros k I;rewrite(f_equal (@globals 64 F) E:globals last=globals t).
refine(run_keeps_key k(fun _=>false)_ (root_finish,s)(proj1 M) _ _ _ Run).
- apply forallb_forall;intros row _;reflexivity.
- change(keeps_key k(fun _=>false)root_finish=true).
destruct I as[[<-|[<-|[<-|[]]]]| ->];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exists ws,item,kb;split;[exact PW|split;[|split;[|exact(conj Loc Gap)]]].
- refine(cache_prefix_data ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s last
(fun k I=>Key k(or_introl I))(Key _(or_intror eq_refl)) _ _ _ Prefix).
+ exact(eq_trans(f_equal (@memaddrs 64 F) E)D).
+ exact(eq_trans(f_equal (@be 64 F) E)B).
+ intros a _;now rewrite Mem.
- destruct Placed as(lo & hi & L & Forest).
destruct Prefix as((_ & _ & _ & _ & _ & _ & (_ & Slot) & _ & Older & _) & _).
exists lo,hi;split;[exact L|].
refine(cache_bounded_frame s last ws bs lo hi _ Forest Slot Older _).
intros a _ _;now rewrite Mem.
Qed.
End Qz26b0.

Module Qz26b1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz18a Qz3 Qz13c0 Qz1bf Qz1c1 Qz1c5 Qz4be Qz10 Qz3c Qz7e Qz50 Qz5f2 Qz5 Qzc.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation system_body := (function_body guestFn_process_unchecked_system_transaction).

Section Resume.
Context {F:Type}.
Definition resumed (p:prog 64)(x t:state 64 F):Prop:=
exists y,evaluate(p,x)=(None,y) /\state_frame y=state_frame t /\clock y=clock t /\
forall name,name=strlit "done" \/name=strlit "go" ->
FLOOKUP(locals y)name=FLOOKUP(locals x)name.

Lemma resume_if g p q x z t:
child_run(If g p q)x q z ->resumed q z t ->resumed(If g p q)x t.
Proof.
intros Edge (y & Eval & Fr & T & Keys).
inversion Edge;subst;exists y;split;[|auto].
rewrite evaluate_eqn;cbn[evaluate_body].
match goal with H:eval _ _=_ |- _=>rewrite H end.
cbn;destruct(negb _);congruence.
Qed.

Lemma resume_decl key sh e p x z t:
key<>strlit "done" ->key<>strlit "go" ->
child_run(Dec key sh e p)x p z ->resumed p z t ->resumed(Dec key sh e p)x t.
Proof.
intros D G Edge (y & Eval & Fr & T & Keys).
inversion Edge;subst;exists(leave_local x y key);split.
- rewrite evaluate_eqn;cbn[evaluate_body].
match goal with H:eval _ _=_ |- _=>rewrite H end.
match goal with |- context[bool_decide ?D]=>rewrite (proj2(bool_decide_spec D)eq_refl) end.
unfold set_var in Eval;now rewrite Eval.
- split;[exact Fr|split;[exact T|]].
intros name I;assert(N:key<>name)by(destruct I as[-> | ->];assumption).
specialize(Keys name I);unfold leave_local;cbn[set_locals locals res_var].
destruct(FLOOKUP(locals x)key);rewrite FLOOKUP_UPDATE || rewrite DOMSUB_FLOOKUP_THM;
rewrite Keys;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;
repeat destruct(decide _);congruence.
Qed.

Lemma resume_dispatch (x t:state 64 F):
code x=guest_table ->evaluate(frame_dispatch_call,x)=(None,t) ->resumed frame_dispatch_call x t.
Proof.
intros C Run;exists t;split;[exact Run|split;[reflexivity|split;[reflexivity|]]].
intros key I.
destruct(source_work_total statement_steps frame_dispatch_call x)as(k & W).
destruct(frame_fetch_byte x t Run)as(b & B).
destruct(frame_call_execution _ _ _ _ C B Run W)as(z & j & J & [(rv & R & -> & _)|(exn & h & R & Handler & H & _)]).
- reflexivity.
- destruct(discard_returned_grade _ _ _ _ _ Handler H)as(vs & pc & ls & sh & rv & fin & n & _ & _ & _ & _ & -> & _).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[-> | ->];reflexivity.
Qed.
End Resume.

Lemma resume_before {F}(x z:state 64 F) p:
child_run(Dec(strlit "done")One(Const(n2w 0))p)x p z ->z=before_selection x.
Proof. intros Edge;inversion Edge;subst;match goal with H:eval _ _=_ |- _=>injection H as <-;reflexivity end. Qed.

Lemma resume_selection {F}(u x y:state 64 F):
follows_route dispatch_edges frame_iteration u frame_dispatch_call x ->
code x=guest_table ->evaluate(frame_dispatch_call,x)=(None,y) ->
resumed frame_step_select (before_selection u) y.
Proof.
intros R Code Run.
destruct R as(q & a & Q & A & R);injection Q as <-.
destruct R as(q & b & Q & B & R);injection Q as <-.
assert(a=before_selection u).
{ exact(resume_before _ _ _ A). }
subst a.
destruct(seq_child_cases _ _ _ _ _ B)as[(_ & ->)|(Bad & _)];[|discriminate Bad].
destruct R as(q & c & Q & C & R);injection Q as <-.
destruct R as(q & d & Q & D & R);injection Q as <-.
destruct R as(q & e & Q & E & R);injection Q as <-.
destruct R as(q & f & Q & F0 & R);injection Q as <-.
destruct R as(q & g & Q & G & _ & ->);injection Q as <-.
pose proof(resume_dispatch _ _ Code Run)as L0.
pose proof(resume_decl (strlit "err") _ _ _ _ _ y ltac:(discriminate) ltac:(discriminate) G L0)as L1.
pose proof(resume_if _ _ _ _ _ y F0 L1)as L2.
pose proof(resume_decl (strlit "pc") _ _ _ _ _ y ltac:(discriminate) ltac:(discriminate) E L2)as L3.
pose proof(resume_if _ _ _ _ _ y D L3)as L4.
exact(resume_if _ _ _ _ _ y C L4).
Qed.
End Qz26b1.

Module Qz26b2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz13c1 Qz9ff Qz26b1 Qz3 Qz1 Qz159 Qz13c0 Qz1bf Qz1c1 Qz1c5 Qz1c6 Qz4be Qzf43 Qzf Qz2a3 Qz2c4 Qz10 Qz3c Qz19d Qz7e Qz50 Qz10f1 Qz1a3 Qz5 Qz1d Qzc Qz1d5b Qz1221.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation system_body := (function_body guestFn_process_unchecked_system_transaction).

Lemma resume_iteration {F}(u x y:state 64 F):
follows_route dispatch_edges frame_iteration u frame_dispatch_call x ->
code x=guest_table ->evaluate(frame_dispatch_call,x)=(None,y) ->
exists z,evaluate(frame_iteration,u)=(None,z) /\state_frame z=state_frame y /\
clock z=clock y /\eval z frame_guard=eval u frame_guard.
Proof.
intros Path Code Call.
destruct(resume_selection u x y Path Code Call)as(v & Step & Frame & T & Keys).
assert(Done:has_word v(strlit "done")(n2w 0)).
{ unfold has_word;rewrite(Keys _ (or_introl eq_refl));apply bind_same. }
assert(Skip:evaluate(frame_finish_select,v)=(None,v)).
{ cbv [frame_finish_select frame_iteration function_body guestFn_run_frames body].
rewrite evaluate_eqn;cbn[evaluate_body].
lazymatch goal with |- context[eval v ?g]=>assert(Off:eval v g=Some(ValWord(n2w 0)))by
(cbn[eval];rewrite Done;reflexivity);rewrite Off end.
change (negb(bool_decide((n2w 0:word 64)=n2w 0))) with false.
rewrite evaluate_eqn;reflexivity. }
exists(leave_local u v(strlit "done"));split.
- change(evaluate(Dec(strlit "done")One(Const(n2w 0))(Seq frame_step_select frame_finish_select),u)=(None,leave_local u v(strlit "done"))).
assert(Both:evaluate(Seq frame_step_select frame_finish_select,before_selection u)=(None,v)).
{ rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Step;exact Skip. }
rewrite evaluate_eqn;cbn[evaluate_body eval].
unfold before_selection,set_var in Both;rewrite Both;match goal with |- context[bool_decide ?D]=>rewrite (proj2(bool_decide_spec D)eq_refl) end;reflexivity.
- split;[exact Frame|split;[exact T|]].
cbn[frame_guard eval];unfold leave_local;cbn[set_locals locals res_var].
destruct(FLOOKUP(locals u)(strlit "done"));rewrite FLOOKUP_UPDATE || rewrite DOMSUB_FLOOKUP_THM;
rewrite(Keys _ (or_intror eq_refl));cbn[before_selection set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Lemma prefix_trace {F}(head last x:state 64 F) j:
frame_trace (initial_frames head) last j ->Qzf43.driver_prefix head x ->
exists k,frame_trace x last k.
Proof.
intros Trace P;induction P as[|a b P IH On Step];[now exists j|].
destruct IH as(k & T);inversion T;subst.
- unfold enters_loop in On.
match goal with H:eval _ frame_guard=_ |- _=>rewrite H in On end;discriminate On.
- match goal with H:frame_trace ?u _ _ |- _=>assert(u=b)by congruence;subst u;eauto end.
Qed.

Theorem system_dispatch_successor {F}(start sys head x y last:state 64 F) rv:
code start=guest_table ->reached Qz1d.entry_call start system_body sys ->
reached system_body sys driver head ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->
reached driver head frame_dispatch_call x ->evaluate(frame_dispatch_call,x)=(None,y) ->
exists z,Qzf43.driver_prefix head z /\enters_loop frame_guard z=true /\state_frame z=state_frame y /\clock z=clock y.
Proof.
intros C Base Hd Drive At Run.
destruct(recover_relative_route _ _ _ _ system_body start sys x dispatch_iteration_route
ltac:(vm_compute;reflexivity) C Base (reached_trans _ _ _ _ _ _ Hd At))as(iter & I & R).
destruct(system_iteration_prefix start sys iter C Base I)as(h & pre & Visit & Past & On & Eq).
assert(h=head)by(exact(unique_system_driver sys h head (path_code _ _ C _ _ Base) Visit Hd)).
subst h iter.
destruct(resume_iteration _ x y R (path_code _ _ C _ _ (reached_trans _ _ _ _ _ _ Base (reached_trans _ _ _ _ _ _ Hd At))) Run)
as(z & Step & Frame & T & Guard).
pose proof(prefix_next head pre z Past On Step)as Next.
exists z;split;[exact Next|split;[|auto]].
destruct(source_work_total statement_steps driver head)as(k & Work).
destruct(run_frames_trace _ _ _ _ Drive Work)as(fin & j & Trace & _).
destruct(prefix_trace head fin z j Trace Next)as(cost & Rest).
inversion Rest;subst;try assumption.
destruct(frame_loop_enter pre On)as(w & G & Pos & _).
change(eval(dec_clock pre)frame_guard=Some(ValWord w))in G.
match goal with H:eval _ frame_guard=Some(ValWord(n2w 0)) |- _=>rewrite Guard,G in H;injection H as EqW;contradiction end.
Qed.

Lemma successor_above_cut {F}(head z:state 64 F) lower:
lower<=clock(snd(evaluate(driver,head))) ->
Qzf43.driver_prefix head z ->enters_loop frame_guard z=true ->lower<clock z.
Proof.
intros Time Prefix On.
destruct(frame_loop_enter z On)as(w & G & Pos & Tick).
pose proof(reached_child _ _ _ _ _ _ (buffer_prefix_reached head z Prefix)(while_body_run _ _ _ w G Pos Tick))as Iter.
pose proof(reached_return_time _ _ _ _ Iter)as End.
destruct(evaluate(frame_iteration,dec_clock z))as[r last]eqn:Run.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock last<=clock z-1)in Le.
change(clock(snd(evaluate(driver,head)))<=clock last)in End;lia.
Qed.
End Qz26b2.

Module Qz26b3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qz1953 Qzf43 Qz1c6 Qz1c5 Qzf Qz1c2 Qz1c1 Qz2a3 Qz19d Qz7e Qz3 Qz5 Qz2f4 Qz1bcb Qz31f Qz100d Qz942 Qz2bf Qz1247 Qz1684 Qz1bca Qz50.
Open Scope N_scope.
Definition finish_header(p:prog 64):bool:=match p with
|If(Cmp NotEqual(Var Local x)(panLang.Const _))(Seq panLang.Skip(Seq(panLang.Call _ f [])_))_ =>
bool_decide(x=strlit "done" /\f=strlit "frame_epilogue")
|_=>false end.
Definition iteration_callees:=Eval vm_compute in call_closure 5000 [](Qz942.callees frame_iteration).
Definition iteration_member:=member_name iteration_callees.
Local Example iteration_scope:
forallb(excluded_entry finish_header iteration_member)(functions guestAst)=true /\
forallb(excluded_entry(fun _=>false)iteration_member)(functions guestAst)=true /\
excludes_site(fun _=>false)iteration_member frame_iteration=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Lemma no_finish_inside {F} p (s t:state 64 F):
forallb(fun q=>negb(finish_header q))(subs p)=true ->lreach p s frame_finish_select t ->False.
Proof.
intros Check L;pose proof(proj1(forallb_forall _ _)Check _ (lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
Qed.

Theorem reached_finish_selection {F}(head mid:state 64 F):
code head=guest_table ->reached driver head frame_finish_select mid ->
exists x,Qzf43.driver_prefix head x /\enters_loop frame_guard x=true /\
evaluate(frame_step_select,before_selection(dec_clock x))=(None,mid).
Proof.
intros C At;destruct(driver_site_split head _ mid At)as[(Bad & _)|[(Bad & _)|[Bad|[(Bad & _)|(x & Past & On & Inside)]]]];try discriminate Bad.
destruct iteration_scope as(Marks & Calls & Safe).
assert(Cx:code(dec_clock x)=guest_table).
{ change(code x=guest_table);clear Inside On At;induction Past as[|a b P IH G E];[exact C|].
exact(eq_trans(evaluate_code_invariant _ _ _ _ E) IH). }
pose proof(reached_mark_is_lexical _ _ _ _ _ _ Marks Calls Safe Cx Inside eq_refl)as L.
change(lreach(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq frame_step_select frame_finish_select))(dec_clock x)frame_finish_select mid)in L.
apply lreach_dec_inv in L as[(Bad & _)|(v & V & _ & L)];[discriminate Bad|].
change(Some(ValWord(n2w 0))=Some v)in V;injection V as <-.
apply lreach_seq_inv in L as[(Bad & _)|[Wrong|(u & Step & End)]];[discriminate Bad|exfalso;eapply no_finish_inside;[|exact Wrong];vm_compute;reflexivity|].
apply lreach_if_inv in End as[(_ & ->)|(w & Guard & Child)].
- exists x;auto.
- destruct(negb(bool_decide(w=n2w 0)));exfalso;refine(no_finish_inside _ _ _ _ Child);vm_compute;reflexivity.
Qed.
End Qz26b3.

Module Qz26b4.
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
Import Qzf38 Qzf3a Qzf1e Qzf23 Qzf36 Qzf41 Qzf3f Qzf2b Qzef9 Qzd6c.
Import Qzf42.
Import Qzf43 Qz1207 Qz1205 Qz11d3.

Lemma frame_trace_supplies_prefix {F}(s x z:state 64 F) j:
frame_trace x z j ->driver_prefix s x ->driver_prefix s z.
Proof.
intros T;induction T;intro P;[exact P|apply IHT;eapply prefix_next;eassumption].
Qed.
End Qz26b4.

Module Qz26b5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz26b2 Qz454 Qz3 Qz455 Qz1 Qz1c1 Qz1c5 Qz1c6 Qzf43 Qz1c29 Qzf Qz2a3 Qz2c4 Qz10 Qz3c Qz26b3 Qz7e Qz50 Qz5 Qzc.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Local Abbreviation system_body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz1bf Qz26b4 Qz25f Qz9ff Qz13c1 Qz1972 Qz1c2 Qz457 Qz19d.

Lemma leave_go {F}(s t:state 64 F) k:k<>strlit "go" ->
FLOOKUP(locals(leave_local s t k))(strlit "go")=FLOOKUP(locals t)(strlit "go").
Proof.
intros D;unfold leave_local;cbn[set_locals locals res_var].
destruct(FLOOKUP(locals s)k);[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];
repeat match goal with |- context[decide ?P]=>destruct(decide P);[congruence|] end;reflexivity.
Qed.

Lemma terminal_root_iteration {F}(head last:state 64 F)rv:
code head=guest_table ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->
exists x mid ep fin,Qzf43.driver_prefix head x /\enters_loop frame_guard x=true /\
clock last<clock x /\state_frame mid=state_frame x /\
evaluate(Qz455.epilogue_call,mid)=(None,ep) /\
evaluate(root_finish,ep)=(None,fin) /\state_frame last=state_frame fin.
Proof.
intros C Run;destruct(source_work_total statement_steps driver head)as(k & Work).
destruct(run_frames_trace _ _ _ _ Run Work)as(z & j & Trace & E & _).
assert(Off:eval z frame_guard=Some(ValWord(n2w 0))).
{ clear E;induction Trace;assumption. }
pose proof(frame_trace_supplies_prefix head (initial_frames head) z j Trace (prefix_entry head))as Past.
clear Trace;inversion Past as[|x v Prefix On Step];subst.
- cbn[frame_guard eval initial_frames set_var set_locals locals]in Off.
rewrite FLOOKUP_UPDATE in Off;discriminate Off.
- destruct(frame_loop_enter x On)as(w & Guard & Pos & Cl).
pose proof(buffer_prefix_reached head _ Past)as Here.
pose proof(reached_return_time _ _ _ _ Here)as Time;rewrite Run in Time.
destruct(evaluate(frame_loop,z))as[res final]eqn:Loop;cbn[snd]in Time.
pose proof(evaluate_clock _ _ _ _ Loop).
pose proof(evaluate_clock _ _ _ _ Step)as Clock;change(clock z<=clock x-1)in Clock.
assert(Cx:code(dec_clock x)=guest_table)by exact(path_code _ _ C _ _ (buffer_prefix_reached head x Prefix)).
assert(NotGo:FLOOKUP(locals z)(strlit "go")<>FLOOKUP(locals x)(strlit "go")).
{ intros Q;cbn[frame_guard eval]in Off,Guard;rewrite Q,Guard in Off;injection Off as Eq;contradiction. }
destruct(normal_iteration_output (dec_clock x) z Cx Step)as[(mid & fin & Sel & Done & Frame & Finish & Eq)|(pc & u & _ & Call & Eq)].
+ destruct(finish_branches_root mid fin Done Finish)as(ep & _ & Epi & [(_ & Root)|(_ & _ & Arm)]).
* exists x,mid,ep,fin;split;[exact Prefix|split;[exact On|split;[lia|]]].
refine(conj Frame(conj Epi(conj Root _)));rewrite Eq in E;exact E.
* exfalso;apply NotGo;rewrite Eq;unfold leave_local;cbn[set_locals locals res_var].
destruct(FLOOKUP(locals(dec_clock x))(strlit "done"));[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];rewrite(framed_h_sound (strlit "go") child_arm eq_refl _ _ _ Arm Logic.I),
(framed_h_sound (strlit "go") Qz455.epilogue_call eq_refl _ _ _ Epi Logic.I),
(framed_h_sound (strlit "go") frame_step_select eq_refl _ _ _ Sel Logic.I);
cbn[before_selection set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+ exfalso;apply NotGo;rewrite Eq;unfold leave_dispatch.
do 3(rewrite leave_go by discriminate).
rewrite(framed_h_sound (strlit "go") frame_dispatch_call eq_refl _ _ _ Call Logic.I);
cbn[frame_call_state before_selection set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz26b5.

Module Qz26b6.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz1434 Qz9fd Qzd65 Qz67e Qz665 Qz65e Qz9f7 Qz67b Qz17 Qz1d Qz7e Qz19d Qz1a3 Qz50 Qz2ff Qz1 Qz4b Qz162 Qz3 Qz5.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz15c1 Qz15c2 Qzd6c Qz15b9.
Import Qz15c3.
Import Qz15c4 Qz66d.
Import Qz183 Qzdb Qz15c.
Import Qz15ce.
Import lemmas.
Import Qzdea Qz9fa Qz46.
Lemma indexed_row_key_segment_frame {F}(s t:state 64 F)hp r key:
reusable_instance_ready s hp r ->indexed_row_key s(table_address r)key ->
memaddrs t=memaddrs s ->(forall b n a,instance_segments r b n ->contained_word b n a ->memory t a=memory s a) ->
indexed_row_key t(table_address r)key.
Proof.
intros(Base & Width & Wide & Rep)(i & count & keys & stride & ord & j & C & I & K & S & O & L & ->) Dom Keep.
pose proof(reusable_table_contents_segments s hp _ _ _ _ Rep Base Wide (table_address r)88 (or_introl(conj eq_refl eq_refl)))as(_ & _ & Head).
destruct Rep as(Min & Ak & An & Ao & End & pos & next & live & slots & Lay & _).
destruct Lay as((_ & _ & _) & _ & _ & Pc & _ & _ & _ & _ & _ & Count & Ord).
pose proof(proj2 Count)as Count';rewrite(proj2 C)in Count';injection Count' as <-.
pose proof(proj2 Ord)as Ord';rewrite(proj2 O)in Ord';injection Ord' as Eq.
assert(Slot:forall off v,off<=48 ->leaf_table_slot s(table_address r)off v ->leaf_table_slot t(table_address r)off v).
{ intros off v Off [D V];split;[rewrite Dom;exact D|unfold gas_cell;rewrite(Keep (table_address r) 88 _ (or_introl(conj eq_refl eq_refl)));[exact V|unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia]]. }
exists i,count,keys,stride,ord,j;split;[exact(Slot 24 _ ltac:(lia) C)|split;[exact I|split;[exact(Slot 32 _ ltac:(lia) K)|split;[exact(Slot 8 _ ltac:(lia) S)|split;[exact(Slot 48 _ ltac:(lia) O)|split;[|reflexivity]]]]]].
rewrite(Keep (array_order(table_arrays_at r)) ((array_capacity(table_arrays_at r)+1)*8) _ (or_intror(or_intror(or_intror(conj eq_refl eq_refl)))));[exact L|]. unfold contained_word,order_slot;rewrite Eq;split;rewrite <-(n2w_w2n i) at 1;rewrite word_mul_n2w,frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
Qed.


Import panLang.
Import Qz5f6 Qz146a Qz1469 Qz1966.
End Qz26b6.

Module Qz26b7.
Import panProps.
Import Qz6b0.
Import Qz67b.
Import Qzdb Qz162 Qz9fa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1660 Qz165f Qz1661 Qz1662 Qz1663 Qz1665 Qz1664 Qz146a Qz1469 Qz9fd Qz9f7 Qz183 Qz15c Qz157 Qz67e Qz50 Qz1 Qz1d Qz17 Qz5 Qz3 Qz19d Qz7e Qz1a3.
Open Scope N_scope.

Import Qz1666 Qz1966 Qz15c2 Qzd6c Qz1232 Qz665.
Import Qz26b6 Qz15ce Qz5f6 Qz1667 Qz183.
Import Qz662 Qz663 Qz264d Qz264e Qz2658 Qzf0b Qz1642 Qz889 Qz9fa.
Definition storage_outer_snapshot {F}(s t:state 64 F)tx:=
memaddrs t=memaddrs s /\be t=be s /\transaction_outer_words s t tx.
Lemma storage_outer_snapshot_start {F}(s:state 64 F)tx:storage_outer_snapshot s s tx.
Proof. split;[reflexivity|split;[reflexivity|split;[reflexivity|intros h r R B p n a S W;reflexivity]]]. Qed.
Lemma storage_outer_snapshot_frame {F}(s u v:state 64 F)tx:state_frame v=state_frame u ->storage_outer_snapshot s u tx ->storage_outer_snapshot s v tx.
Proof. intros E (D & B & Field & Keep);split;[exact(eq_trans(f_equal (@memaddrs 64 F)E) D)|split;[exact(eq_trans(f_equal (@be 64 F)E)B)|split]].
- exact(eq_trans(f_equal(fun z=>gas_cell z tx 32)E)Field).
- intros hp src R Slot p n a Seg W;exact(eq_trans(f_equal(fun z=>memory z a)E)(Keep hp src R Slot p n a Seg W)).
Qed.
Lemma storage_outer_snapshot_step {F}(s u v:state 64 F)p res tx:storage_outer_snapshot s u tx ->evaluate(p,u)=(res,v) ->transaction_outer_words u v tx ->storage_outer_snapshot s v tx.
Proof. intros (D & B & O) Run Next;destruct(evaluate_invariants _ _ _ _ Run)as(Dv & _ & Bv & _);exact(conj(eq_trans Dv D)(conj(eq_trans Bv B)(transaction_outer_trans s u v tx O D B Next))). Qed.
Lemma storage_outer_key_between {F}(s u v:state 64 F)bs tx msg fence first owns addr:
runtime_tables_owning s bs tx msg fence first owns ->storage_outer_snapshot s u tx ->storage_outer_snapshot s v tx ->
indexed_transaction_address u tx addr ->indexed_transaction_address v tx addr.
Proof.
intros(hp & os & fs & ws & H & Al & Lim & Block & Tx & Bound & Top & Fit & Bs & Ts & Bl & Tr & Wa & G & _) (Du & Bu & U) (Dv & Bv & V) (tab & Slot & Key).
destruct(bound_row_nth _ _ _ 3%nat (Build_record_table 32 20 24 8)Tr eq_refl)as(src & J & (Cell & _)).
assert(Member:List.In src((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact J).
change(leaf_table_slot s tx 32(table_address src))in Cell;pose proof(proj2 Cell)as Fld.
assert(tab=table_address src)by(rewrite(proj1 U),Fld in Slot;now injection Slot);subst tab.
pose proof(proj1(proj1 G src Member))as Ready.
exists(table_address src);split;[exact(eq_trans(proj1 V)Fld)|].
apply(Qz264d.indexed_row_key_segment_frame u v hp src addr(transaction_outer_ready s u tx hp src U Du Bu Ready Fld) Key (eq_trans Dv(eq_sym Du))).
intros b n a R W;exact(eq_trans(proj2 V hp src Ready Fld b n a R W)(eq_sym(proj2 U hp src Ready Fld b n a R W))).
Qed.
End Qz26b7.

Module Qz26b8.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz165f Qz1662 Qz661 Qz2f4 Qz4d1 Qz320 Qz1469 Qz146a Qz5f6 Qz34f Qz4be Qz65c Qz1509 Qz431 Qz7e Qz5 Qz3 Qz19d Qz1a3 Qz1d Qz50 Qz1 Qz1664 Qz1966 Qz15ce Qz162 Qz9fa Qz9f7 Qz9fd Qz183 Qz1666 Qz15c2 Qzd6c Qz1232 Qz665 Qz1464 Qz1660 Qz1665 Qz1663 Qz662 Qz663 Qz15c Qz157 Qz67e Qz67b Qzdb.
Open Scope N_scope.

Lemma reusable_item_returns_indexed_address {F}(s t:state 64 F)hp item index addr value:
reusable_instance_ready s hp item ->has_word s(strlit "t")(table_address item) ->has_word s(strlit "ordinal")index ->
evaluate(function_body guestFn_htab_item,s)=(Some(panSem.Return(panSem.RStruct [ValWord(n2w 1);addr;value])),t) ->
exists key,addr=ValWord key /\indexed_row_key s(table_address item)key.
Proof.
intros Ready T I Run;destruct Ready as(_ & _ & _ & _ & _ & _ & _ & _ & count & next & live & slots & Lay & _ & _ & _ & _ & _ & Shape).
destruct Lay as(_ & _ & _ & _ & _ & _ & Stride & Keys & Nodes & Count & Order).
destruct(item_return_cases _ _ _ _ _ _ T I Count Run)as[Bad|(Below & Tail)];[discriminate Bad|].
destruct Shape as[(-> & _)|(_ & root & tag & Tree & _)];[change(w2n index<0)in Below;lia|].
destruct Tree as(_ & _ & _ & _ & _ & _ & _ & _ & Rows).
destruct(Rows index Below)as(leaf & Selected & Live).
destruct(storage_item_returns_live_row _ _ _ _ _ _ _ _ _ _ _ T I Count Keys Stride Order Selected Nodes Run)as[Bad|(_ & Values)];[discriminate Bad|].
injection Values as Key Value;exists (array_keys(table_arrays_at item)+leaf*n2w(Qz9fd.table_stride item))%w;split;[exact Key|].
exists index,count,(array_keys(table_arrays_at item)),(n2w(Qz9fd.table_stride item)),(array_order(table_arrays_at item)),leaf.
exact(conj Count(conj Below(conj Keys(conj Stride(conj Order(conj Selected eq_refl)))))).
Qed.
End Qz26b8.

Module Qz26b9.
Import Qz6b0.
Import Qz67b.
Import Qzdb Qz162 Qz9fa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1660 Qz165f Qz1661 Qz1662 Qz1663 Qz1665 Qz1664 Qz146a Qz1469 Qz9fd Qz9f7 Qz183 Qz15c Qz157 Qz67e Qz50 Qz1 Qz1d Qz17 Qz5 Qz3 Qz19d Qz7e Qz1a3.
Open Scope N_scope.

Import Qz1666 Qz1966 Qz15c2 Qzd6c Qz1232 Qz665.
Import Qz26b6 Qz15ce Qz5f6 Qz1667 Qz183.
Import Qz662 Qz663 Qz26b7 Qz264e Qz2658 Qzf0b Qz1642 Qz889 Qz9fa.
Import Qz26b8.
Definition reusable_item_returns_indexed_address {F}:=@Qz26b8.reusable_item_returns_indexed_address F.

Theorem started_storage_inner_address {F}(initial s scan:state 64 F)bs tx msg fence first owns:
code initial=guest_table ->reached Qz1d.entry_call initial storage_outer_tail s ->
reached storage_outer_tail s builder_storage_scan scan ->runtime_tables_owning s bs tx msg fence first owns ->
storage_outer_snapshot s scan tx ->
exists addr,eval scan(RField 1(Var Local(strlit "s2")))=Some(ValWord addr) /\indexed_transaction_address scan tx addr.
Proof.
intros Code Root At (hp & os & fs & ws & H & Al & Lim & Block & Tx & Bound & Top & Fit & Bs & Ts & Bl & Tr & Wa & G & _) (D & B & Snapshot).
destruct(bound_row_nth _ _ _ 3%nat (Build_record_table 32 20 24 8)Tr eq_refl)as(src & J & (Slot & _)).
assert(Member:List.In src((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact J).
change(leaf_table_slot s tx 32(table_address src))in Slot.
pose proof(transaction_outer_ready s scan tx hp src Snapshot D B (proj1(proj1 G src Member))(proj2 Slot))as R.
pose proof(path_code _ _ Code _ _ Root)as C.
destruct(scoped_storage_inner_table_from_outer storage_outer_tail initial s scan storage_outer_scan_scope Code Root At)
as(y & en & done_ & a & ptr & Y & (ls & rt & Call & ->) & Row & Address & Ptr & Frame).
pose proof(captured_storage_outer_table s y tx(table_address src)C Ts Slot Y)as Tab.
destruct(storage_item_call_words y (strlit "outer")(strlit "i")ls rt (table_address src)
(path_code _ _ C _ _ Y) Tab Call)as(i & Arg & Ord).
assert(View:reusable_instance_ready(set_locals ls(dec_clock y))hp src).
{ apply(ready_same_memory scan _ hp src R);[exact(f_equal (@memaddrs 64 F)(eq_sym Frame))|exact(f_equal (@be 64 F)(eq_sym Frame))|exact(f_equal (@memory 64 F)(eq_sym Frame))]. }
destruct(reusable_item_returns_indexed_address _ _ hp src i a ptr View Arg Ord Row)as(addr & -> & Indexed).
exists addr;split;[exact Address|exists(table_address src);split;[exact(eq_trans(proj1 Snapshot)(proj2 Slot))|]].
change(indexed_row_key(state_frame scan)(table_address src)addr);rewrite Frame;exact Indexed.
Qed.
End Qz26b9.

Module Qz26ba.
Import Qz67b Qz696 Qze1d.
Import Qzdb Qz162 Qz9fa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz1660 Qz165f Qz1661 Qz1662 Qz1663 Qz1665 Qz1664 Qz146a Qz1469 Qz9fd Qz9f7 Qz183 Qz15c Qz157 Qz67e Qz50 Qz1 Qz1d Qz17 Qz5 Qz3 Qz19d Qz7e Qz1a3.
Open Scope N_scope.

Import Qz1666 Qz1966 Qz15c2 Qzd6c Qz1232 Qz665.
Import Qz26b6 Qz15ce Qz5f6 Qz1667 Qz183.
Import Qz26b9 Qz26b7 Qz264e Qz1614 Qz15f0 Qze55 Qz15e6 Qz1612 Qz2658 Qzf0b.
Definition storage_iterator_directory {F}(s:state 64 F)tx hp outer sources :=
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\leaf_table_slot s tx 32(table_address outer) /\
truncate_row s hp outer /\owned_terminal_table s(table_address outer)(n2w(table_bytes outer)*n2w 8)%w (registered_storage_table sources).

Lemma transaction_iterator_directory {F}(s:state 64 F)tx hp log kbuf outer sources:
transaction_storage_directory s tx hp log kbuf outer sources ->storage_iterator_directory s tx hp outer sources.
Proof.
intros(Ts & Slot & _ & _ & _ & _ & _ & _ & (R & _) & T).
exact(conj Ts(conj Slot(conj R T))).
Qed.

Lemma storage_iterator_directory_snapshot {F}(s t:state 64 F)tx hp outer sources:
storage_iterator_directory s tx hp outer sources ->storage_outer_snapshot s t tx ->
FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->storage_iterator_directory t tx hp outer sources.
Proof.
intros(_ & Slot & R & Terminal)(Dom & Byte & Outer)Ts.
pose proof(proj2 Outer hp outer (proj1 R)(proj2 Slot))as Words.
split;[exact Ts|split].
- destruct Slot as(D & Field);split;[rewrite Dom;exact D|exact(eq_trans(proj1 Outer)Field)].
- exact(conj(truncate_row_segments s t hp outer R Dom Byte Words)(owned_terminal_segments s t hp outer _ _ R Dom Words Terminal)).
Qed.
Theorem selected_iterator_directory_row {F}(initial s scan:state 64 F)bs tx msg fence first owns hp outer sources inner:
code initial=guest_table ->reached Qz1d.entry_call initial storage_outer_tail s ->
reached storage_outer_tail s builder_storage_scan scan ->runtime_tables_owning s bs tx msg fence first owns ->
storage_iterator_directory s tx hp outer sources ->storage_outer_snapshot s scan tx ->
has_word scan(strlit "inner")inner ->
exists row,List.In row sources /\table_address row=inner /\table_bytes row=32.
Proof.
intros Code Root At Runtime Directory Snap Inner.
destruct(started_storage_inner_address initial s scan bs tx msg fence first owns Code Root At Runtime Snap)as(addr & Addr & _).
destruct Directory as(Ts & Slot & Row0 & Terminal).
destruct Snap as(Dom & Endian & Kept).
pose proof(proj2 Kept hp outer (proj1 Row0)(proj2 Slot))as Words.
pose proof(truncate_row_segments s scan hp outer Row0 Dom Endian Words)as Trunc.
pose proof(owned_terminal_segments s scan hp outer _ _ Row0 Dom Words Terminal)as Values.
pose proof(indexed_values_of_terminals scan hp outer sources Trunc Values)as Which.
pose proof(proj1 Trunc)as Ready.
pose proof(path_code _ _ Code _ _ Root)as C.
destruct(scoped_storage_inner_table_from_outer storage_outer_tail initial s scan storage_outer_scan_scope Code Root At)
as(y & en & done_ & a & ptr & Y & (ls & rt & Call & ->) & Row & Address & Ptr & Frame).
rewrite Addr in Address;injection Address as <-;unfold has_word in Inner;rewrite Inner in Ptr;injection Ptr as <-.
pose proof(captured_storage_outer_table s y tx(table_address outer)C Ts Slot Y)as Tab.
destruct(storage_item_call_words y (strlit "outer")(strlit "i")ls rt (table_address outer)
(path_code _ _ C _ _ Y) Tab Call)as(i & Arg & Ord).
assert(View:reusable_instance_ready(set_locals ls(dec_clock y))hp outer).
{ apply(ready_same_memory scan _ hp outer Ready);[exact(f_equal (@memaddrs 64 F)(eq_sym Frame))|exact(f_equal (@be 64 F)(eq_sym Frame))|exact(f_equal (@memory 64 F)(eq_sym Frame))]. }
destruct(reusable_storage_item _ _ hp outer i addr inner View Arg Ord Row)as(count & leaf & Count & Ix & Selected & Key & Value & _).
assert(Entry:exists count i leaf,leaf_table_slot scan(table_address outer)24 count /\w2n i<w2n count /\memory scan(order_slot(array_order(table_arrays_at outer))i)=Word leaf /\memory scan(node_field_word(array_nodes(table_arrays_at outer))leaf(n2w 8))=Word inner).
{ change(storage_row_selected(state_frame scan)outer inner);rewrite Frame;exists count,i,leaf;auto. }
destruct Entry as(cnt & ord & j & Rd & Lt & Order & V).
destruct(Which ord cnt j inner Rd Lt Order V)as(row & Member & Place & Width).
exists row;exact(conj Member(conj Place Width)).
Qed.
End Qz26ba.

Module Qz26bb.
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
Import Base.
Import panSem.
Import Qz1733 Qz1715 Qzdea Qzd63 Qz1a01 Qz19ff Qz11fa Qz39b Qzd62 Qzd6b Qz1444 Qzefa Qz4b.
Import Qz1713 Qz1a88.
Import Qz194c.
Import Qz1640.
Import Qzd78 Qz1654.
Import Qz67b Qz696 Qze1d.
Import Qzdb Qz162 Qz9fa.
Import Qz1660 Qz165f Qz1661 Qz1662 Qz1663 Qz1665 Qz1664 Qz146a Qz1469 Qz9fd Qz9f7 Qz15c Qz157 Qz67e Qz50 Qz1 Qz1d Qz17 Qz5 Qz3 Qz19d Qz7e Qz1a3.
Import Qz1666 Qz1966 Qz15c2 Qzd6c Qz1232 Qz665.
Import Qz26b6 Qz15ce Qz5f6 Qz1667 Qz183.
Import Qz26b9 Qz26b7 Qz264e Qz1614 Qz15f0 Qze55 Qz15e6 Qz1612 Qz2658 Qzf0b.
Import panProps.
Import Qz6b0.
Import Qz67b.
Import Qz662 Qz663 Qz264d Qz264e Qz2658 Qzf0b Qz1642 Qz889 Qz9fa.
Import list.
Import pan_commonProps.
Import Qz1758 Qz11fa.
Import lemmas.
Import alignment.
Import Qz1460 Qz67b Qz162 Qz9fd Qz39b Qz5f5 Qz5f6 Qz1d Qz1a3 Qz2ff Qz4b Qz1532 Qz14bc Qz1530 Qz1523 Qz14bb Qz1525 Qz14be Qz14bd Qz66d Qz14eb Qz1467 Qz148f Qz153b Qz1490 Qz9dc Qz13e6 Qz5f7.
Import Qz174c Qzf0b Qz1554 Qz889 Qzc30 Qz6b0 Qzd66 Qz154e Qz150d Qz14f3 Qzc2d Qz6b5 Qzd6c Qz67e Qz1430 Qz14f2 Qzefa Qz1444 Qzd63.
Import Qz14ef Qz1753 Qz174d Qz1751.
Import Qz1754 Qz153c Qz154c Qz14d5 Qz14e3 Qz152b.
Import Qz1757 Qz1756 Qz1755 Qz1531 Qz146a Qz13e7 Qz1752 Qz1443 Qz14e9.
Import Qz1759 Qz175b Qzd6b Qz14f1.
Import Qz175c Qz18aa Qz19b2 Qz15cb Qz109f Qz12dd Qz100d Qz65a Qz659.
Import Qz19b3 Qz19b4 Qz18b4 Qz19b5.
Import Qz19b6 Qz19e2.
Import Qz1a02.
Import Qz1a0b Qz1a0d.
Import Qz1a0f Qz1967 Qz1a10.
Import Qz1a11 Qz1968 Qz1a0e Qz1a0c.
Import Qz9f7.
Import Qz13e5 Qz6b3 Qz1a3b Qz1445 Qz19fe Qz2f5 Qz1427.
Import Qz1a3c.
Import Qzdea Qzd68 Qzd64 Qzd62 Qz2645 Qz1441 Qz2649 Qzd54.
Import Qz264b Qz1642 Qz1a03.
Import Qzd78 Qz15ce Qz264d.
Import Qza4 Qza3 Qz3 Qz63 Qz1 Qz46 Qz8c Qze5 Qz3c Qz5 Qz17 Qza8 Qz7f Qz4c Qz4d Qz159.
Import Qzc Qz10 Qz1a4 Qz49 Qz183 Qzdb Qz64 Qz1a5 Qz1a8 Qz1a9 Qz1bd Qz1a7 Qz152.
Import Qz1be Qz90 Qz170 Qz18a Qz11.
Import Qz1bf Qz1c0 Qz131.
Import Qz50 Qz60.
Import Qz1c2 Qz1c4 Qz1b.
Import Qz1c5 Qz6f Qzf.
Import Qz1c6 Qz1c1 Qz1c3.
Import Qz250 Qz7d Qz8f.
Import Qz25f Qz2bd Qz2b7 Qz2a5 Qz19d ProtectedGlobal Qz2b5 Qz7e.
Import Qz1975 Qz211a Qz26ba Qz26b7 Qz264e Qz1654 Qz2c3 Qz194c.

Section DriverReturnLive.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>rollback_live x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.

(* Both driver return cases give a live state with the same memory, domain and byte order as the returned state. *)



(* Extract the storage directory, iterator rows and pure source facts once at the live state, then carry them across the equal memory. *)


End DriverReturnLive.
End Qz26bb.

Module Qz26bc.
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
Import Base.
Import panSem.
Import Qz1733 Qz1715 Qzdea Qzd63 Qz1a01 Qz19ff Qz11fa Qz39b Qzd62 Qzd6b Qz1444 Qzefa Qz4b.
Import Qz1713 Qz1a88.
Import Qz194c.
Import Qz1640.
Import Qzd78 Qz1654.
Import Qz67b Qz696 Qze1d.
Import Qzdb Qz162 Qz9fa.
Import Qz1660 Qz165f Qz1661 Qz1662 Qz1663 Qz1665 Qz1664 Qz146a Qz1469 Qz9fd Qz9f7 Qz15c Qz157 Qz67e Qz50 Qz1 Qz1d Qz17 Qz5 Qz3 Qz19d Qz7e Qz1a3.
Import Qz1666 Qz1966 Qz15c2 Qzd6c Qz1232 Qz665.
Import Qz26b6 Qz15ce Qz5f6 Qz1667 Qz183.
Import Qz26b9 Qz26b7 Qz264e Qz1614 Qz15f0 Qze55 Qz15e6 Qz1612 Qz2658 Qzf0b.
Import panProps.
Import Qz6b0.
Import Qz67b.
Import Qz662 Qz663 Qz264d Qz264e Qz2658 Qzf0b Qz1642 Qz889 Qz9fa.
Import list.
Import pan_commonProps.
Import Qz1758 Qz11fa.
Import lemmas.
Import alignment.
Import Qz1460 Qz67b Qz162 Qz9fd Qz39b Qz5f5 Qz5f6 Qz1d Qz1a3 Qz2ff Qz4b Qz1532 Qz14bc Qz1530 Qz1523 Qz14bb Qz1525 Qz14be Qz14bd Qz66d Qz14eb Qz1467 Qz148f Qz153b Qz1490 Qz9dc Qz13e6 Qz5f7.
Import Qz174c Qzf0b Qz1554 Qz889 Qzc30 Qz6b0 Qzd66 Qz154e Qz150d Qz14f3 Qzc2d Qz6b5 Qzd6c Qz67e Qz1430 Qz14f2 Qzefa Qz1444 Qzd63.
Import Qz14ef Qz1753 Qz174d Qz1751.
Import Qz1754 Qz153c Qz154c Qz14d5 Qz14e3 Qz152b.
Import Qz1757 Qz1756 Qz1755 Qz1531 Qz146a Qz13e7 Qz1752 Qz1443 Qz14e9.
Import Qz1759 Qz175b Qzd6b Qz14f1.
Import Qz175c Qz18aa Qz19b2 Qz15cb Qz109f Qz12dd Qz100d Qz65a Qz659.
Import Qz19b3 Qz19b4 Qz18b4 Qz19b5.
Import Qz19b6 Qz19e2.
Import Qz1a02.
Import Qz1a0b Qz1a0d.
Import Qz1a0f Qz1967 Qz1a10.
Import Qz1a11 Qz1968 Qz1a0e Qz1a0c.
Import Qz9f7.
Import Qz13e5 Qz6b3 Qz1a3b Qz1445 Qz19fe Qz2f5 Qz1427.
Import Qz1a3c.
Import Qzdea Qzd68 Qzd64 Qzd62 Qz2645 Qz1441 Qz2649 Qzd54.
Import Qz264b Qz1642 Qz1a03.
Import Qzd78 Qz15ce Qz264d.
Import Qza4 Qza3 Qz3 Qz63 Qz1 Qz46 Qz8c Qze5 Qz3c Qz5 Qz17 Qza8 Qz7f Qz4c Qz4d Qz159.
Import Qzc Qz10 Qz1a4 Qz49 Qz183 Qzdb Qz64 Qz1a5 Qz1a8 Qz1a9 Qz1bd Qz1a7 Qz152.
Import Qz1be Qz90 Qz170 Qz18a Qz11.
Import Qz1bf Qz1c0 Qz131.
Import Qz50 Qz60.
Import Qz1c2 Qz1c4 Qz1b.
Import Qz1c5 Qz6f Qzf.
Import Qz1c6 Qz1c1 Qz1c3.
Import Qz250 Qz7d Qz8f.
Import Qz25f Qz2bd Qz2a5 Qz19d ProtectedGlobal Qz2b5 Qz7e.
Import Qz1975 Qz211a Qz26ba Qz26b7 Qz264e Qz1654 Qz2c3 Qz194c.
Import Qz1242 Qz1647 Qz5dc Qz43b Qz2f4 Qz78e Qzc77 Qz40a Qz1677 Qz3a5 Qz2b7.
Import alist.
Import SourceSemantics Parameters.
Import SourceSemantics.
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

Import Qzdd6 Qz63 Qz7 Qz93 Qz17e Qz196 Qz1686 Qz100e Qz16db Qz101c Qz93e Qz45.

Import Qz400 Qz401 Qz3fc Qz3fa Qz436.
Import Qz16f4 Qz1a8 Qz1a6 Qz1016 Qz1015 Qz7f Qz1a4 Qz464.
Import Qz16ef Qz16ee Qz6b5.
Import Qz1704 Qz16ff Qz16f5 Qzf0a Qz843 Qze5 Qz941 Qz2f4 Qz3a5 Qz16f2 Qzdfe Qz6b7 Qzd57.
Import Qz1705 Qz170d Qzf1d Qz170e Qz170f Qz16f3 Qz8c Qzefc Qzf80 Qzf11 Qza4 Qz16ea Qzf16.
Import Qz1710 Qz16f8 Qz16f7 Qz16f6 Qz16e4 Qz1247 Qz16e9 Qzd62 Qzded.
Import Qz1711 Qz15f3 Qz15f2 Qz3c Qz1626 Qz465 Qz161c Qz161a Qz1621 Qz2ff Qz161f Qz1614.
Import Qz16f0.
Import Qzd6b Qzd68 Qzd64 Qzd63.
Import Qzf0b Qzefa Qze1d.
Import Qz1714.
Import Qz15d4 Qz6ae.
Import Qzddf Qz15fb Qz15fc Qz1605 Qzd59 Qz99a Qz2f5 Qz1604 Qz2a0 Qz15db.
Import Qz1717.
Import Qzf78 Qzf7a Qz1227 Qzf76.
Import Qz1719.

Import Qze55 Qze58.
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
Import Qz6b1 Qz681 Qz6b2.
Import Qz1730 Qz1715 Qz1716 Qz1713 Qz11fa.
Import Qz172f Qz1640 Qz1622 Qz1639 Qz1684 Qz16f1 Qz1712 Qz260.
Import Qz1732 Qz1731 Qz1724 Qz171b Qz1615 Qz15f0 Qz1618 Qz15f1 Qz1617 Qzdd7 Qzde9.
Import Qz1733 Qz191d.
Import Qz15d1 Qz15cc Qz6af Qzc30 Qzc2d Qz9f7 Qz9fd Qzd6c Qzdea Qz9fa Qz684 Qz183 Qz4b Qz3 Qz1 Qz17 Qz5 Qz63c Qz6ac Qz50 Qz6b0 Qz31f Qz889 Qz7e Qz67b Qz46 Qz162 Qz19d Qz1a3.
Import Qz15d2 Qz15d3 Qz15ce Qz5f7 Qz654.
Import Qz15d5 Qz15d6 Qz15c2.
Import Qz686 Qz15c3 Qz15b9.
Import Qz15c4 Qz68d Qz100d Qz12dd Qz15d7.
Import Permutation.
Import Qz15d9 Qz157.
Import Qz15da Qz15cf Qz9fa Qz186.
Import Qz52c Qz683 Qz52b Qz15c Qz161.
Import Qzddf Qzdd9 Qzd57 Qzda5 Qzd5c Qzdb Qz39b.

Import Qz15db.
Import Qze0f Qze1d Qz15e5 Qz696 Qz68e.
Import Qz15e6.
Import Qz26bb Qz191e Qz191d Qz194c.

(* rollback_iterator_separation_w_floor also exporting the registered equivalence of the sources with prior. *)
Theorem rollback_iterator_separation_w_reg {F}(s:state 64 F)bs pl rows count bo arr tx floor log kbuf address builder msg fence first rn prior L heap old0 fresh0 warm0:
rollback_live_w s bs pl rows count bo arr tx floor log kbuf address builder msg fence first rn prior L heap old0 fresh0 warm0 ->
exists hp outer sources,transaction_storage_directory s tx hp log kbuf outer sources /\
(forall ptr,registered_storage_table sources ptr <->registered_storage_table prior ptr) /\
(forall row,List.In row sources ->table_bytes row=32 ->List.In row L) /\
(forall row,List.In row sources ->w2n tx+72<=w2n(table_address row)) /\
(forall r q,List.In r sources ->List.In q sources ->table_address r<>table_address q ->apart_from(instance_segments r)q) /\
forall h old fresh warm,runtime_lookup_layout s bs pl rows count bo arr tx log builder msg fence first h old fresh warm ->
forall row,List.In row sources ->table_bytes row=32 ->reusable_instance_ready s h row /\
apart_from(layout_regions(message_table_regions bs pl rows count bo arr tx log builder fence first)((old++fresh)++warm))row /\
forall b len,instance_segments row b len ->w2n bs+80<=w2n b.
Proof.
intros(_ & _ & (hp & outer & sources & Reg & _ & _ & Dir & _ & _ & Hist) & _ & Lay0 & _ & Ext & Cv).
exists hp,outer,sources;split;[exact Dir|split;[exact Reg|split;[|split;[intros row I;exact(proj1(Hist row I))|split;[pose proof Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & _ & Pw) & _);exact Pw|]]]]].
- intros row I Width;destruct(Cv _ (proj1(Reg _)(ex_intro _ row(conj I(conj eq_refl Width)))))as(q & J & Addr).
pose proof Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & Rows & _) & _).
destruct(inner_extended_sep s bs pl rows count bo arr tx log builder msg fence first L q Ext J heap old0 fresh0 warm0 Lay0)as(Rq & _).
assert(q=row)by exact(reusable_address_unique s heap hp q row Rq (proj1(proj1(Rows row I))) Addr);now subst q.
-
intros h old fresh warm Lay row I Width.
destruct Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (_ & _ & Rows & _) & _).
assert(Registered:registered_storage_table prior(table_address row)).
{ apply(proj1(Reg _));exists row;auto. }
destruct(Cv _ Registered)as(q & J & Addr).
destruct(inner_extended_sep s bs pl rows count bo arr tx log builder msg fence first L q Ext J h old fresh warm Lay)as(Rq & Aq).
pose proof(proj1(proj1(Rows row I)))as R.
assert(q=row)by exact(reusable_address_unique s h hp q row Rq R Addr);subst q.
split;[exact Rq|split;[exact Aq|]].
intros b len Seg;exact(extended_row_above_block s bs pl rows count bo arr tx log builder msg fence first h old fresh warm L row b len Lay Ext (in_or_app _ _ _ (or_introl J)) Seg).
Qed.

Section FlooredReturnLive.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).

(* rollback_return_extract for the floored invariant: every 32-byte source also lies at or above lo. *)


End FlooredReturnLive.
End Qz26bc.

Module Qz26bd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzdb Qz11fa Qz2c3 Qz1713 Qz50 Qz1654 Qz26bc Qz1a85 Qz191e Qz26ba Qz211a Qz26b7 Qz194c Qz191d Qz15e6 Qzd62 Qz25f Qz162 Qz7e Qz2f5 Qz17 Qzd6b Qzd6c Qz67b Qz9fd Qz26bb Qz1640.
Open Scope N_scope.

(* Retain a caller-selected fact about every inner row. This avoids
   identifying two arbitrary existential storage registries afterwards. *)
Section FlooredReturnLive.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qzd62.builder_region)(msg fence first:word 64).


Variable Good : table_instance ->Prop.
Definition selected_live (live:state 64 F)(lo:N):=
exists L,floored_rows live bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L /\
forall r,List.In r L ->Good r.

Theorem selected_return_extract(t live:state 64 F)(lo:N):selected_live live lo ->memory t=memory live ->memaddrs t=memaddrs live ->be t=be live ->
FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->
exists hp0 outer sources hp old fresh warm,
heap_ptr_at live hp0 /\storage_iterator_directory t tx hp0 outer sources /\storage_iterator_rows t hp0 sources(storage_iterator_segments sources) /\
(forall row,List.In row sources ->table_bytes row=32 ->Good row) /\
(forall row,List.In row sources ->w2n tx+72<=w2n(table_address row)) /\
(forall r q,List.In r sources ->List.In q sources ->table_address r<>table_address q ->apart_from(instance_segments r)q) /\
runtime_lookup_layout live bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\
forall row,List.In row sources ->table_bytes row=32 ->
lo<=w2n(table_address row) /\
apart_from(layout_regions(message_table_regions bs pl rows n bo arr tx log builder fence first)((old++fresh)++warm))row /\
forall b len,instance_segments row b len ->w2n bs+80<=w2n b.
Proof.
intros(L & (prior & (rn & Nk & Cap & D & Tg & (hp & old & fresh & warm & Lay0) & O & E & Cv) & Fl) & All) Mem Dom Byte Ts.
assert(W:rollback_live_w live bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm)by exact(conj Nk(conj Cap(conj D(conj Tg(conj Lay0(conj O(conj E Cv))))))).
pose proof W as W2.
destruct(rollback_iterator_separation_w_reg live bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm W)as(hp0 & outer & sources & Dir & Reg & Included & Floor & Pair & Sep).
destruct W2 as(_ & _ & _ & _ & Lay & _).
exists hp0,outer,sources,hp,old,fresh,warm.
assert(Kept:forall X:word 64->N->Prop,owns_kept X live t)by(intros X b len a _ _;rewrite Mem;reflexivity).
assert(Snap:storage_outer_snapshot live t tx).
{ split;[exact Dom|split;[exact Byte|split]].
- unfold gas_cell;rewrite Mem;reflexivity.
- intros hq src _ _;exact(Kept _). }
split;[pose proof Dir as(_ & _ & _ & _ & HpL & _);exact HpL|].
split;[exact(storage_iterator_directory_snapshot live t tx hp0 outer sources(transaction_iterator_directory _ _ _ _ _ _ _ Dir)Snap Ts)|].
split;[exact(storage_iterator_rows_kept live t hp0 sources _
(storage_iterator_rows_seed live tx hp0 log kbuf outer sources _ Dir(fun row I B b len S=>ex_intro _ row(conj I(conj B S))))Dom Byte(Kept _))|].
split;[intros r I B;exact(All r(Included r I B))|].
split;[exact Floor|split;[exact Pair|split;[exact Lay|]]].
intros row I B;destruct(Sep hp old fresh warm Lay row I B)as(_ & A & Lo);split;[|exact(conj A Lo)].
apply Fl;apply(proj1(Reg _));exists row;auto.
Qed.
Lemma selected_live_heap (t:state 64 F) (lo:BinNums.N):
(selected_live t lo \/exists ep fin,mapped ep /\selected_live ep lo /\evaluate(root_finish,ep)=(None,fin) /\state_frame t=state_frame fin) ->
exists live:state 64 F,selected_live live lo /\memory t=memory live /\memaddrs t=memaddrs live /\be t=be live /\
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals live)(strlit "heap_ptr").
Proof.
intros[Pt|(ep & fin & Me & Pe & RunR & E)];[exists t;split;[exact Pt|split;[reflexivity|split;[reflexivity|split;reflexivity]]]|exists ep;split;[exact Pe|]].
destruct(evaluate_invariants _ _ _ _ RunR)as(Dom & _ & Byte & _).
assert(KK:keeps_key(strlit "heap_ptr")(fun _=>false)root_finish=true)by reflexivity.
assert(Hk:FLOOKUP(globals fin)(strlit "heap_ptr")=FLOOKUP(globals ep)(strlit "heap_ptr")).
{ refine(run_keeps_key(strlit "heap_ptr")(fun _=>false)_ (root_finish,ep)(proj1 Me) KK _ _ RunR).
apply forallb_forall;intros item _;reflexivity. }
split;[exact(eq_trans(f_equal (@memory 64 F) E)(root_restore_memory _ _ RunR))|split;[|split]].
- refine(eq_trans(f_equal (@memaddrs 64 F) E)_);first[exact Dom|exact(eq_sym Dom)].
- refine(eq_trans(f_equal (@be 64 F) E)_);first[exact Byte|exact(eq_sym Byte)].
- exact(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))(f_equal (@globals 64 F) E))Hk).
Qed.
End FlooredReturnLive.
End Qz26bd.

Module Qz26be.
Import Qzef9 Qz51.
Import Qz2e3.
Import Qz2017 Qz2018 Qz2016.
Import Qz201f Qz195b.
Import Qz1a7d.
Import Qz1924.
Import Qz1a57.
Import Qz1c99.
Import Qz1a59.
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
Import Qz5 Qz17 Qz1a55 Qzd62 Qz3 Qz34d Qz13e8 Qze5f.
Open Scope N_scope.
Local Opaque guest_table evaluate.

Import Qzf0b Qz204f Qz1f55 Qzdb Qz1a6b Qz1979 Qzd57 Qz2054 Qz50 Qz7e Qz2048 Qz12c7 Qz454 Qz1c5 Qz455 Qz1972 Qz1911 Qz1 Qz44c.
Import Qz205e Qz1f41 Qz21ae Qz22f7 Qz22f8.
Import Qz2302 Qz2063 Qz2064 Qz20b5 Qz197c Qz1f4f Qzf0a Qz150 Qz1218 Qz39b Qz1ad0.
Import Qzd6b Qz21b0.
Import Qz26b0 Qz26b5 Qz26af Qz25eb Qz21b1 Qz1cba Qz67b Qzf43 Qz2a3 Qz13c1 Qz2ff Qzf Qz1a3 Qz1c6 Qz2c4 Qzc.

Import Qz26bd Qz9fd Qz1ef1 Qz2f5 Qz2c3 Qze5f Qz25f Qz1cc4 Qz13e7.
Definition cache_safe_row {F}(last:state 64 F) row:=
forall ws item,live_cache last ws item ->apart_from(instance_segments row)item.
Lemma root_keeps_cache {F}(s t last:state 64 F)ws item kb bs pl rows n bo arr tx log buf msg fence first:
mapped s ->evaluate(root_finish,s)=(None,t) ->state_frame last=state_frame t ->
cache_prefix s ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
live_cache last ws item.
Proof.
intros M Run E Prefix.
pose proof(eq_trans(f_equal (@memory 64 F) E)(root_restore_memory s t Run))as Mem.
change(memory last=memory s)in Mem.
assert(Key:forall k,List.In k table_global_keys \/k=strlit "ws" ->
FLOOKUP(globals last)k=FLOOKUP(globals s)k).
{ intros k I;rewrite(f_equal (@globals 64 F) E:globals last=globals t).
refine(run_keeps_key k(fun _=>false)_ (root_finish,s)(proj1 M) _ _ _ Run).
- apply forallb_forall;intros row _;reflexivity.
- change(keeps_key k(fun _=>false)root_finish=true).
destruct I as[[<-|[<-|[<-|[]]]]| ->];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(proj1(cache_prefix_data ws item kb bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first s last
(fun k I=>Key k(or_introl I))(Key _(or_intror eq_refl)) _ _ _ Prefix)).
- exact(eq_trans(f_equal (@memaddrs 64 F) E)D).
- exact(eq_trans(f_equal (@be 64 F) E)B).
- intros a _;now rewrite Mem.
Qed.

Section Exit.
Context {F:Type}(start head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let G:=beacon_state head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Layout := (fun x kb=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb).

Theorem selected_scan_driver_exit endrun tailfin ret lower:
mapped head ->evaluate(driver,head)=(Some(panSem.Return ret),endrun) ->
state_frame tailfin=state_frame endrun ->lower<=clock endrun ->
w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
88<=w2n log ->w2n tx+72<=w2n address ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
G x /\beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) x /\exists kb,Layout x kb) ->
(forall x,Qzf43.driver_prefix head x ->enters_loop frame_guard x=true ->lower<clock x ->
forall ws item,live_cache x ws item ->forall b len,scan_high_arrays msg item b len ->segment_apart b len packet 96) ->
scan_exit_cache tailfin bs pl rows n bo arr tx log buf msg fence first packet /\
exists ep fin,mapped ep /\
selected_live bs pl rows n bo arr tx first log(n2w 0)address (BuilderKeyBuffer buf) msg fence first
(cache_safe_row tailfin) ep (w2n packet+96) /\
evaluate(root_finish,ep)=(None,fin) /\state_frame tailfin=state_frame fin.
Proof.
intros Mh Run Exit Time Fit Before After Low Addr Ready Away.
destruct(terminal_root_iteration head endrun ret (proj1 Mh) Run)as(x & mid & ep & fin & Pr & On & Lt & Frame & Epi & Root & End).
destruct(Ready x Pr On ltac:(lia))as(Gx & Live & kb & Cx).
pose proof(path_mapped _ _ _ _ Mh(buffer_prefix_reached head x Pr))as Mx.
assert(M:mapped mid)by(change(mapped(state_frame mid));rewrite Frame;exact Mx).
pose proof(beacon_state_frame head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid Frame Gx)as Gm.
assert(Lm:beacon_live bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) mid).
{ eapply beacon_live_frame;[exact Frame|exact Live]. }
pose proof(storage_layout_frame start x mid bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb Before After Frame Cx)as Cm.
destruct(beacon_restore_step head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
mid ep M Gm Lm Fit Before After Low Addr Epi)as((Ge & Pres) & High & Replay & Words & Pass).
destruct(storage_epilogue start mid ep bs pl rows n bo arr tx log buf address msg fence first (w2n packet+96) kb
M Low Before After Addr Epi High Pass Pres Cm)as(Ce & ws & item & Old & New & Loc).
pose proof(mapped_preserved _ _ _ _ Epi M)as Me.
split.
2:{ exists ep,fin;split;[exact Me|split;[|exact(conj Root(eq_trans Exit End))]].
destruct Ce as(w & q & L & _ & _ & _ & _ & Prefix & Gap & Rows).
exists L;split;[exact Rows|].
intros r I w' q' Fresh.
pose proof(root_keeps_cache ep fin tailfin w q kb bs pl rows n bo arr tx log buf msg fence first
Me Root(eq_trans Exit End)Prefix)as Here.
destruct(live_cache_unique tailfin w q w' q' Here Fresh)as(-> & ->).
intros p l c m S T;apply(Gap p l c m);[|exact T].
do 7 right;exists r;exact(conj I S). }
apply(scan_exit_root ep fin tailfin bs pl rows n bo arr tx log buf msg fence first packet
(mapped_preserved _ _ _ _ Epi M) Root (eq_trans Exit End)).
destruct Ce as(w & q & _ & _ & PW & Placed & Location & Prefix & _).
destruct(live_cache_unique ep ws item w q New(proj1 Prefix))as(-> & ->).
exists ws,item,kb;refine(conj PW(conj Prefix(conj Placed(conj Loc _)))).
apply(Away x Pr On ltac:(lia) ws item).
change(live_cache(state_frame x) ws item);rewrite <-Frame;exact Old.
Qed.


End Exit.
End Qz26be.

Module Qz26bf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz155a Qz3a4 Qzdfd Qz155b Qz67b Qzd77 Qzd6b Qz1551 Qzd62 Qz155e ProtectedGlobal Qz2f5 Qz2a5 Qz162 Qz4b Qz1 Qz46 Qz17 Qz1d Qz5 Qz3 Qz7e Qz19d.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz155f Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981.

(* Pair (account + storage index) version of WrapperResultCatalog. *)

Theorem wrapper_results_keep_catalog_pair {F}(s t:state 64 F) packet rv bs pl rows n bo arr tx log buf cell directory floor msg fence first owns protected bytes:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
owns protected bytes ->w2n protected<=w2n packet ->w2n packet+96<=w2n protected+bytes ->
mapped s ->has_word s(strlit "out")packet ->
w2n msg+176<=w2n packet ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(frame_results,s)=(Some(panSem.Return rv),t) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover Owned Low End M Out AfterMsg Tables Catalog Run.
pose proof Tables as(hp & os & fs & ws & Ptr & Align & High & BsEnd & TxEnd & Fence & _ & FirstEnd & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Keys:forall k,List.In k startup_catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
exact(full_globals_sound k _ (preserves_key_sound k 5) frame_results (Check k K) s t _ (proj1 M) Run). }
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
pose proof(proj2(proj2(Bounds protected bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+96<=w2n a) ->
memory t a=memory s a).
{ intros a Bound Apart;refine(frame_results_avoid s t packet a rv (proj1 M) Out _ Run).
intros i I E;subst a;rewrite frame_slot_offset in * by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(owned_message_region_frame s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover hp hp
packet 96 protected bytes Tables Ptr Top Align (conj(N.le_refl _)High) _ _ Domain Byte Owned Low End _ _ _ _).
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ unfold segment_apart;right;lia.
+ unfold segment_apart;right;lia.
+ unfold segment_apart;right;lia.
+ intros a _;exact(Keep a).
- refine(catalog_outside_message_region_frame_pair s t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns
packet protected 96 bytes Cover M Tables Catalog Ptr Top Domain Byte _ _ _ Owned ltac:(lia) Low End Keep).
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ exact(full_globals_sound(Qz13e7.builder_index_name true)_ (preserves_key_sound _ 5) frame_results ltac:(vm_compute;reflexivity) s t _ (proj1 M) Run).
Qed.
End Qz26bf.

Module Qz26c0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz154e Qz155d Qz1562 Qzd77 Qzeb7 Qz13e7 Qzd6a Qzd62 Qz1557 Qz1551 Qz183 Qz1567 Qzd6b Qzde9 Qze89 Qz9e0 Qzdc9 Qz4c6 Qze7a Qz4b9 Qz2a3 Qze77 Qzebc Qze8e Qz2e4 Qzebd Qz390 Qz2a5 Qz38f Qz4ab Qzd8a Qz51 Qz797 Qz1c8 Qz162 Qzdb Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz2ff Qz1a3 Qz50.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1575 Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf.

(* Pair (account + storage index) version of SystemPrepareDispatchOutcome. *)

Theorem system_prepare_dispatch_with_outcome_pair {F}(s t:state 64 F)child msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns:
mapped s ->opened_child_layout s child ->gas_cell s child 112=Word msg ->empty_message s msg te ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(process_child_tail,s)=(Some(panSem.Return(ValWord child)),t) ->
journal_child_exit false s s t (ValWord child) \/
exists raised dispatch ended val finish,
(reached process_child_tail s dispatch_body dispatch /\
evaluate(dispatch_body,dispatch)=(preparation_outcome raised val,ended) /\state_frame finish=state_frame ended /\
journal_child_exit raised s finish t (ValWord child) /\
FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) /\gas_cell dispatch child 112=Word msg /\
system_recipient_inputs dispatch msg bs /\message_warm_handle dispatch child msg /\
active_block_transaction_tables dispatch bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
message_tables_owning dispatch bs tx msg fence first owns /\
withdrawal_catalog_before_pair dispatch bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(leaf_table_slot s msg 152 first ->leaf_table_slot dispatch msg 152 first) /\
active_child finish child /\
FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n") /\
(exists depth,reached process_child_tail s preparation s /\
reached preparation s depth_prepare depth /\memory_globals depth=memory_globals s /\
reached depth_prepare depth dispatch_body dispatch /\state_frame dispatch=state_frame depth)) /\
(raised=true ->evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t)).
Proof.
intros M (Rec & Ev & _) Link (Size & Gap & Env & Zero) Inputs Handle Cover Warm C Run.
destruct(journal_child_preparation_path_with_outcome s t (ValWord child)(proj1 M) Run)
as[Skip|(raised & depth & finish & rv & Prep & Visit & Eq & PrepRun & Exit & Outcome)];[now left|right].
pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as Depth.
pose proof(path_mapped _ _ _ _ M Depth)as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem.
pose proof(f_equal snd Eq:globals depth=globals s)as Globals.
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(scalar_frame_access depth child 112 Md Rec);[lia|reflexivity]).
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Globals).
assert(L:gas_cell depth child 112=Word msg)by(unfold gas_cell;now rewrite Mem).
assert(E:gas_cell depth msg 8=Word te)by(unfold gas_cell;now rewrite Mem).
assert(Z:gas_cell depth te 152=Word(n2w 0))by(unfold gas_cell;now rewrite Mem).
destruct(empty_depth_finished_dispatch raised depth finish child msg te rv (proj1 Md) Ed Dom L E Z PrepRun)
as(dispatch & ended & val & At & Frame & Eval & End).
pose proof Warm as(hp & old & fresh & warm & Ptr & Align & Hi & _).
assert(Top:heap_ptr_at depth hp)by(unfold heap_ptr_at;now rewrite Globals).
pose proof(reached_domain _ _ _ _ Depth)as Domain.
pose proof(Qz797.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Fr:table_heap_frame s depth hp hp).
{ constructor.
- exact Ptr.
- exact Top.
- exact Align.
- exact(conj(N.le_refl _)Hi).
- now rewrite Globals.
- now rewrite Globals.
- exact Domain.
- exact Byte.
- intros;now rewrite Mem. }
pose proof(owned_catalog_heap_frame_before_pair s depth hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first ceiling owns Cover M Warm C Fr
(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Globals)
(f_equal(fun g=>FLOOKUP g(builder_index_name false))Globals)
(f_equal(fun g=>FLOOKUP g(builder_index_name true))Globals))as Kept.
destruct(@catalog_message_before_at_frame_pair F bs pl rows n bo arr tx log buf cell directory msg fence first floor owns
ceiling depth dispatch Frame Kept)as(WarmE & Bound).
pose proof(message_group_block_rows dispatch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover WarmE)as Active.
assert(Ready:system_recipient_inputs dispatch msg bs).
{ change(system_recipient_inputs(state_frame dispatch)msg bs);rewrite Frame;change(system_recipient_inputs depth msg bs).
unfold system_recipient_inputs,gas_cell in *;now rewrite Mem. }
assert(WarmHandle:message_warm_handle dispatch child msg).
{ change(message_warm_handle(state_frame dispatch)child msg);rewrite Frame;change(message_warm_handle depth child msg).
unfold message_warm_handle,gas_cell in *;now rewrite Globals,Mem. }
assert(De:FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child))
by(change(FLOOKUP(globals(state_frame dispatch))(strlit "ev")=Some(ValWord child));rewrite Frame;assumption).
assert(Dl:gas_cell dispatch child 112=Word msg)by(change(gas_cell(state_frame dispatch)child 112=Word msg);now rewrite Frame).
assert(FirstAtDispatch:leaf_table_slot s msg 152 first ->leaf_table_slot dispatch msg 152 first).
{ intros Slot;change(leaf_table_slot(state_frame dispatch)msg 152 first);rewrite Frame.
change(leaf_table_slot depth msg 152 first).
destruct Slot as [D F'];split;[now rewrite Domain|unfold gas_cell in *;now rewrite Mem]. }
assert(ChildFinish:active_child finish child).
{ unfold active_child.
rewrite(full_globals_sound _ _ (@checked_keys_sound F _) _ (proj1 depth_frame_keys) depth finish _ (proj1 Md) PrepRun);exact Ed. }
assert(DepthSlots:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access depth child _ Md Rec);[lia|reflexivity|lia|reflexivity]. }
assert(Journal:FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n")).
{ rewrite <-Globals;apply(empty_depth_keeps_journal depth finish child msg te _ Md Ed Rec DepthSlots L Size E Z PrepRun).
destruct raised;reflexivity. }
exists raised,dispatch,ended,val,finish;split;[|exact Outcome].
split;[exact(reached_trans _ _ _ _ _ _ Depth At)|].
split;[exact Eval|].
split;[exact End|].
split;[exact Exit|].
split;[exact De|].
split;[exact Dl|].
split;[exact Ready|].
split;[exact WarmHandle|].
split;[exact Active|split;[exact WarmE|split;[exact Bound|split;[exact FirstAtDispatch|]]]].
split;[exact ChildFinish|split;[exact Journal|exists depth;exact(conj Prep(conj Visit(conj Eq(conj At Frame)))) ]].
Qed.
End Qz26c0.

Module Qz26c1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz156e Qz156a Qz14f7 Qz154e Qz1557 Qzd6a Qzd62 Qzd6b Qzd67 Qz13e7 Qzdfe Qz147d Qz29d Qz99a Qze68 Qze69 Qze6b Qze6c Qz516 Qz9b6 Qz4d1 Qz4be Qz1c8 Qz797 Qz1d Qz5 Qz3 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz22 Qz2a0 Qz60f Qz1 Qz9ec Qz50 Qz162 Qz437 Qz436 Qz1551 Qz183 Qzdb Qz10f1 Qzce4 Qz4bf Qz1136.
Import Qz156d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz156f Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0.

(* Pair (account + storage index) version of SystemCatalogAtWrapper. *)
Example system_constructor_catalog_globals_keys5:
forallb(fun k=>tail_key_check k 6 path_after_ext system_ext_tail)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true]=true.
Proof. vm_compute;reflexivity. Qed.
End Qz26c1.

Module Qz26c2.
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
Import Qzd63.
Import Qz1433 Qz1442 Qz1441 Qzc2d Qz13e7.
Import alignment.
Import Qz1443 Qz14f4 Qz14be Qz14e9 Qz14f3 Qz9ec Qz436.


Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1596 Qz14f7 Qzd5c Qzd46 Qz1d Qzce4 Qzcdb Qz19b Qzce6 Qz1113 Qz9bc Qz9be Qzd05 Qzced Qzcef Qz99a Qz2f5 Qz17 Qz22 Qz19d Qz7e Qz5 Qz3 Qz2ff Qz50 Qz1a3 Qz1 Qz437 Qz60f Qz436 Qz9ec Qzd57 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1596 Qz193f Qz193d Qz192c Qz1940 Qz1926.


(* The first beacon entry seeds the pair catalog: prior_withdrawal_catalog with the storage index. *)
Theorem first_beacon_catalog_pair input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
exists b first bo arr pl rows n bs,reached Qz1d.entry_call start beacon_call_site b /\
reached beacon_call_site b(function_body guestFn_process_unchecked_system_transaction)first /\
state_frame first=state_frame b /\(first=sys \/after_system_return beacon_args b after_beacon first sys) /\
journal_output_state first bo arr(n2w 0) /\withdrawal_inputs b pl rows n bs /\
indexed_block_tables first bs pl rows n bo arr /\
indexed_storage_block first bs arr /\builder_indices_apart first /\
exists hp directory parts buf,
block_storage_view first hp parts(fun _=>False)(fun _ _ _ _=>False) /\
catalog_directory first hp directory parts (fun _=>False)(fun _ _ _ _=>False) /\
catalog_address_floor directory (fun _=>False)(fun _ _ _ _=>False)(w2n arr+128) /\
w2n arr+128<=w2n hp /\
FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord buf) /\
block_catalog_views first hp bs parts (fun _=>False)(fun _ _ _ _=>False) /\
catalog_protected_region parts (fun _=>False)(fun _ _ _ _=>False)bs 80 /\
catalog_protected_region parts (fun _=>False)(fun _ _ _ _=>False)buf 64 /\
catalog_protected_region parts (fun _=>False)(fun _ _ _ _=>False)(block_key_address bs)52 /\
forall cell,w2n sponge_frontier<=w2n cell ->w2n cell+8<=w2n bs ->
catalog_protected_region parts (fun _=>False)(fun _ _ _ _=>False)cell 8.
Proof.
intros D start Sys Cut U P.
destruct(first_beacon_table_groups input ctxt s0 k sys lower D Sys Cut U P)
as(b & first & hdr & bo & arr & pl & rows & n & bs & Visit & At & Frame & Which & J & W & KeyEnd & Low & Group & Builder).
pose proof(initialized_system_key_address input ctxt s0 k first _ first D (reached_trans _ _ _ _ _ _ Visit At)(reached_root _ _))as Key.
pose proof(prepare_block_instances b first hdr bs pl rows n bo arr Frame W Group KeyEnd Low Key J Builder)as Prepared.
pose proof W as(_ & _ & _ & _ & Rlow & Rhi & _);pose proof(proj1(proj2 Group))as Gap.
pose proof J as(hp & key & log & owner & tab & _ & _ & _ & _ & _ & _ & _ & After & _).
pose proof(prepared_indexed_block first bs pl rows n bo arr ltac:(lia) ltac:(lia) Builder Prepared)as Indexed.
destruct(prepared_block_catalog_storage first bs pl rows n bo arr ltac:(lia) Gap ltac:(lia) Prepared)as(front & directory & last & buf & Catalog).
exists b,first,bo,arr,pl,rows,n,bs;split;[exact Visit|split;[exact At|split;[exact Frame|split;[exact Which|split;[exact J|split;[exact W|split;[exact Indexed|]]]]]]].
split;[exact(proj1(prepared_indexed_storage first bs pl rows n bo arr ltac:(lia) ltac:(lia) Prepared))|].
split;[exact(proj2(prepared_indexed_storage first bs pl rows n bo arr ltac:(lia) ltac:(lia) Prepared))|].
exists front,directory,(Qz14aa.directory_segments directory last front),buf;exact Catalog.
Qed.
End Qz26c2.

Module Qz26c3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz1566 Qz1551 Qz1560 Qzd6a Qz9fd Qzd62 Qzd82 Qz9ec Qzdf9 Qzd66 Qzd64 Qzd63 Qz889 Qzc30 Qz6b0 Qz6b5 Qz162 Qz66d Qz67b Qz993 Qz994 Qz183 Qz50 Qzdb Qz1 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz157b Qz1926 Qz192d Qz192e Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0 Qz26c1 Qz26c2 Qz192f Qz1930.

(* Pair (account + storage index) version of CatalogCodeMarkReadBound. *)

Theorem catalog_code_mark_before_pair {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
let builder:=BuilderKeyBuffer buf in
let addr:=block_key_address bs in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n addr+64<=w2n tx ->
has_word s(strlit "k")addr ->evaluate(mark_read_call 40 "k",s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder addr M Group Catalog Cell Buf Key Addr Run.
pose proof Group as(hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & _).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(row_binding_member s tx tx_rows fresh row Tr Member)as(pre & item & post & Cut & (Slot & _)).
destruct(returning_mark_read s t 40 "k" tx (table_address item) addr (proj1 M) Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:active_block_transaction_tables en bs pl rows n bo arr tx log builder)
by(change(active_block_transaction_tables(state_frame en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
assert(Se:gas_cell en tx(record_offset row)=Word(table_address item))
by(change(gas_cell(state_frame en)tx(record_offset row)=Word(table_address item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,query_words addr(record_key_size row)a ->exists b len,owns b len /\contained_word b len a).
{ intros a(j & J & ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold contained_word;rewrite(query_cell_address addr 52 j ltac:(pose proof(w2n_lt tx);lia) J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
pose proof(withdrawal_catalog_before_same_frame_pair s en bs pl rows n bo arr tx log buf cell directory floor ceiling Entry Catalog)as Before.
pose proof(proj1(active_record_set en fin bs pl rows n bo arr tx log builder false row _ addr (n2w 1) rv
Ge Member Se Me T K V Fit Query Body))as Updated.
destruct(withdrawal_catalog_owned_record_set_before_pair en fin bs pl rows n bo arr tx log buf cell directory floor
false row (table_address item) addr(n2w 1)rv (fun _ _=>False) ceiling Ge Before Cell Buf ltac:(change(w2n addr+52<=w2n tx);lia)
Member Se Me T K V Fit
ltac:(intros h os fs Bo Tx All a Q;destruct(Query a Q)as(b & len & R & W);exists b,len;exact(conj(or_introl R)W))
ltac:(intros;contradiction) ltac:(intros h os fs H Bo Tx All r I b l c k FalsePiece;contradiction) Body)as(Final & _).
split.
- change(active_block_transaction_tables(state_frame t)bs pl rows n bo arr tx log builder);now rewrite Exit.
- exact(withdrawal_catalog_before_same_frame_pair fin t bs pl rows n bo arr tx log buf cell directory floor ceiling Exit Final).
Qed.
End Qz26c3.

Module Qz26c4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qzed0 Qz155c Qzd8e Qz155d Qzd77 Qz1551 Qzd6b Qzd6a Qzd62 Qz13e7 Qzeb7 Qzde9 Qz162 Qze5 Qz2b2 Qz17 Qz5 Qz3 Qz19d Qz7e ProtectedGlobal Qz2f5 Qz2a5 Qz2d9.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz155e Qz1932 Qz197e Qz1980 Qz1981 Qz1982.
Definition startup_catalog_keys_pair:=
[strlit "bs";strlit "ts";strlit "heap_ptr";strlit "bal_accounts";builder_index_name false;builder_index_name true].
Example handler_catalog_keys_pair:forallb(fun k=>call_global_check k(preserves_key k 5)exception_fn)startup_catalog_keys_pair=true.
Proof. vm_compute;reflexivity. Qed.

Theorem quiet_start_retains_owned_catalog_pair {F}(s t:state 64 F) child rec ret bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->frame_record child ->
scratchStart<=w2n rec ->w2n rec+104<=w2n child ->quiet_system_message s child ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(function_body guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M Empty Ev Cur Fr Floor Gap Q Group Catalog Run.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & _).
destruct(quiet_start_heap_frame s t child rec ret hp startup_catalog_keys_pair handler_catalog_keys_pair
ltac:(intros k I;cbn[startup_table_keys startup_catalog_keys_pair List.In List.map]in *;tauto)
M Empty Ev Cur Fr Floor Gap Q Ptr Align High Run)as(Frame & Keys).
apply(owned_catalog_heap_frame_pair s t hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover M Group Catalog Frame);apply Keys;cbn;tauto.
Qed.
End Qz26c4.

Module Qz26c5.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15a9 Qz322 Qz191 Qz2a0 Qz155d Qzd77 Qz13e7 Qz1551 Qzd6b Qzd6a Qzd62 Qzeb7 Qzde9 Qz162 Qz4b9 Qz2a3 Qz22 Qz2ff Qz5 Qz3 Qz19d Qz7e Qz17 Qz1d Qz50 Qz1a3 Qz60f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Qz15aa Qz1932 Qz197e Qz1980 Qz1981 Qz1982.
Theorem snapshot_launch_owned_catalog_pair input ctxt s0 k lower s u bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start prepared s ->lower<=clock s ->
caller_path(before_call "frame_start") process_launch_tail u prepared s ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
globals u=globals s /\
message_tables_owning u bs tx msg fence first owns /\
withdrawal_catalog_before_pair u bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros D start U P Site Time Path Cover Group Catalog.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof Group as(hp & old & fresh & warm & Ptr & Align & High & _).
destruct(snapshot_table_heap_frame input ctxt s0 k lower s u hp D U P Site Time Path Ptr Align High)as(Gl & Frame).
split;[exact Gl|].
exact(owned_catalog_heap_frame_pair s u hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover Ms Group Catalog Frame
(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Gl)
(f_equal(fun g=>FLOOKUP g(builder_index_name false))Gl)
(f_equal(fun g=>FLOOKUP g(builder_index_name true))Gl)).
Qed.
End Qz26c5.

Module Qz26c6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz158a Qz158b Qz155b Qz1551 Qz1557 Qzd6b Qzd6a Qzd62 Qz13e7 Qz60f Qzd8a Qzf3b Qz38f Qze01 Qz4b Qz162 Qze5 Qz46 Qzd77 Qz2a5 ProtectedGlobal Qz2f5 Qz1 Qz1d Qz17 Qz2ff Qz5 Qz3 Qz19d Qz7e Qz50 Qz1a3.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz158c Qz1932 Qz197e Qz1980 Qz1981 Qz1982.
Definition cleanup_catalog_keys_pair:=[strlit "heap_ptr";strlit "bal_accounts";builder_index_name false;builder_index_name true].
Example cleanup_checks_catalog_pair:forallb(fun k=>call_global_check k(preserves_key k 4)cleanup_stores)cleanup_catalog_keys_pair=true.
Proof. vm_compute;reflexivity. Qed.
End Qz26c6.

Module Qz26c7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qze96 Qze83 Qz1557 Qzd6a Qz1551 Qz154e Qzd62 Qze5 Qz46 Qz49 Qz162 Qz4b Qz17 Qz1d Qz5 Qz7e Qz19d.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz157f Qz1926 Qz192d Qz192e Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0 Qz26c1 Qz26c2 Qz192f Qz1930 Qz26c3 Qz197f Qz1982 Qz26c4 Qz26c5 Qz26c6.

(* Pair (account + storage index) version of DelegationFeeCatalog. *)

Theorem returning_delegation_fee_catalog_before_pair {F}(s t:state 64 F) child fee bs pl rows n bo arr tx log buf cell directory floor ceiling:
mapped s ->frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(fee_for fee,s)=(None,t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros M Fr Ev G C Run.
destruct(returning_delegation_fee s t child fee M Ev Run)as(_ & Globals & Words).
pose proof G as(hp & old & fresh & Ptr & A & Limit & _).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;now rewrite Globals).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
refine(active_catalog_older_frame_before_pair s t hp hp bs pl rows n bo arr tx log buf cell directory floor ceiling
M G C Ptr Top A (conj(N.le_refl _)Limit) Domain Byte _ ltac:(intros;now rewrite Globals)).
intros a _ Bound;change(w2n hp<=scratchStart)in Limit.
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;
pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;
rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz26c7.

Module Qz26c8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz155b Qz1551 Qz13e7 Qze9e Qzea0 Qzebe Qze95 Qz4c6 Qz4ab Qze5 Qz46 Qze83 Qze81 Qz2f5 ProtectedGlobal Qz2a5 Qzdb Qzd77 Qzd6b Qzd62 Qz1c8 Qz162 Qz4b Qz50 Qz60f Qz2a0 Qz39b Qz2ff Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz1a3 Qz1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1585 Qz1926 Qz192d Qz192e Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0 Qz26c1 Qz26c2 Qz192f Qz1930 Qz26c3 Qz197f Qz26c4 Qz26c5 Qz26c6 Qz26c7 Qz1982.

(* Pair (account + storage index) version of CatalogDispatchStores. *)

Local Definition catalog_keys:=[strlit "heap_ptr";strlit "bal_accounts";builder_index_name false;builder_index_name true].
Example delegated_catalog_globals:
forallb(fun k=>call_global_check k(preserves_key k 0)delegated_result_tail)catalog_keys=true.
Proof. vm_compute;reflexivity. Qed.
Example final_catalog_globals:
forallb(fun k=>call_global_check k(preserves_key k 6)after_delegation_test)catalog_keys=true.
Proof. vm_compute;reflexivity. Qed.
Section DispatchCatalog.
Context {F} (en:state 64 F) (child msg bs pl rows n bo arr tx log buf cell directory:word 64) (floor:N) (fence first:word 64).
Context (owns:word 64->N->Prop).
Hypothesis Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis M:mapped en.
Hypothesis Ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child).
Hypothesis Cells:handler_frame_cells child.
Hypothesis Fr:frame_record child.
Hypothesis Link:gas_cell en child 112=Word msg.
Local Lemma dispatch_catalog_message_frame (s t:state 64 F) p res depth:
forallb(fun k=>call_global_check k(preserves_key k depth)p)catalog_keys=true ->
reached dispatch_body en p s ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(p,s)=(res,t) ->
(forall a,w2n a<scratchStart ->(forall i,i<=168 ->a<>(msg+n2w i)%w) ->
(forall i,i<=192 ->a<>(child+n2w i)%w) ->memory t a=memory s a) ->
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Check At G Bound Run Keep.
pose proof G as(hp & old & fresh & warm & Ptr & A & Hi & _ & _ & _ & MsgEnd & End & _).
assert(Names:forall k,List.In k catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;rewrite forallb_forall in Check.
exact(full_globals_sound k _ (preserves_key_sound k depth) p (Check k In) s t _ (path_code _ _ (proj1 M) _ _ At) Run). }
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Names by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
apply(catalog_outside_message_frame_pair s t hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover (path_mapped _ _ _ _ M At) G Bound Ptr Top Domain Byte
(Names _ (or_intror(or_introl eq_refl))) (Names _ (or_intror(or_intror(or_introl eq_refl)))) (Names _ (or_intror(or_intror(or_intror(or_introl eq_refl)))))).
intros a Old Outside;change(w2n hp<=scratchStart)in Hi.
apply Keep;[lia| |].
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia.
Qed.
Theorem delegated_result_catalog_before_pair (s t:state 64 F):
reached dispatch_body en delegated_result_tail s ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(delegated_result_tail,s)=(None,t) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros At G Bound Run.
assert(Region:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split;[exact(delegated_result_tables en s t child bs tx msg fence first owns M Ev Cells Fr Link At Region G Run)|].
refine(dispatch_catalog_message_frame s t _ _ 0 delegated_catalog_globals At G Bound Run _).
intros a Below Outside Above;refine(delegated_result_away en child msg a (memory s a) M Ev Cells Link _ Above s _ t At eq_refl Run Logic.I).
intros i [<-|[<-|[<-|[<-|[]]]]];apply Outside;lia.
Qed.
Theorem final_dispatch_catalog_before_pair (start s t:state 64 F) lower rv:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start dispatch_body en ->
reached dispatch_body en after_delegation_test s ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Mapped Base Un Saved AtDispatch At G Bound Run Time.
assert(Region:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split.
- exact(finished_dispatch_tables start en s t lower child bs tx msg fence first owns rv
Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Region G Run Time).
- refine(dispatch_catalog_message_frame s t _ _ 6 final_catalog_globals At G Bound Run _).
intros a Low Outside _.
exact(final_dispatch_heap_word start en s t lower child msg rv a
Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Low
(Outside 112 ltac:(lia)) (Outside 120 ltac:(lia)) Run Time).
Qed.
End DispatchCatalog.
End Qz26c8.

Module Qz26c9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1513 Qz156a Qz157b Qz14ef Qz151d Qz14f2 Qz154e Qz1550 Qz1551 Qz14e7 Qz14be Qz151c Qz13e7 Qz14f3 Qzdf9 Qzd6a Qzd62 Qz9ec Qzc2d Qz9f7 Qz9fd Qz67b Qza4 Qz162 Qz147d Qz29d Qz22 Qz51 Qz5 Qz3 Qz7e Qz19d Qz1 Qz17 Qz1d Qz2ff Qz1a3.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz157c Qz1926 Qz192d Qz192e Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0 Qz26c1 Qz26c2 Qz192f Qz1930 Qz26c3 Qz197f Qz26c4 Qz26c5 Qz26c6 Qz26c7 Qz1982 Qz26c8.

(* Pair (account + storage index) version of CatalogGetCodeReadBound. *)

Lemma active_catalog_storage_key_before_pair {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
let builder:=BuilderKeyBuffer buf in
let key:=block_key_address bs in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->w2n key+64<=w2n arr+128 ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->unchanged_around_bytes s t(w2n key)52 ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder key M Group (hp & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
Low End Early Globals Domain Byte Around.
pose proof Group as(h & old & fresh & Ptr & _ & _ & _ & TxFit & _).
unfold heap_ptr_at in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
pose proof Regions as(_ & _ & _ & _ & Covered & Disjoint).
assert(DirKeep:forall b len,directory_read_piece s hp directory parts records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len D a (L & H).
pose proof(catalog_pieces_apart s hp directory parts records zones key 52
(proj2(proj2(proj2(proj2(proj2 Dir))))) Covered (proj1 Disjoint) (proj2 Disjoint) b len D)as Away.
apply Around;destruct Away;lia. }
split;[exact(active_storage_key_frame s t bs pl rows n bo arr tx log builder Group Low End Globals Domain Byte Around)|].
exists hp,parts,records,zones;split.
- exact(catalog_directory_storage_key_frame s t hp directory parts records zones key M Dir Globals Domain Byte Around Covered Disjoint).
- split;[exact(catalog_snapshot_frame s t hp bs pl rows n bo arr tx log builder parts records zones Snap Low End TxFit Domain Byte Around)|].
split;[exact(separated_storage_key_index_frame_pair s t bs pl rows n bo arr tx log builder buf parts records zones Low End Early Group Ix Globals Domain Byte Around)|].
split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
destruct Snap as(os & fs & Bs & Tx & Full & _).
destruct(proj1 Ix hp os fs (proj1 Dir) Bs Tx Full)as(item & Name & _ & Order & Ready & _).
destruct(proj1(proj2 Ix) hp os fs (proj1 Dir) Bs Tx Full)as(sitem & SName & _ & SOrder & SReady & _).
refine(catalog_reads_before_frame_pair s t hp hp directory parts parts records zones ceiling item sitem
Dir Reads DirKeep Name ltac:(now rewrite Globals) Ready _ SName ltac:(now rewrite Globals) SReady _).
{ pose proof Ready as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes item) _ Content (N.le_refl _) Width eq_refl Domain Byte).
intros b len a Seg (Lo & Hi);pose proof(instance_span s hp item b len Ready Seg)as(L & H).
apply Around;right;lia. }
{ pose proof SReady as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame s t hp hp _ _ _ (table_lanes sitem) _ Content (N.le_refl _) Width eq_refl Domain Byte).
intros b len a Seg (Lo & Hi);pose proof(instance_span s hp sitem b len SReady Seg)as(L & H).
apply Around;right;lia. }
Qed.
Theorem output_active_catalog_get_code_before_pair input ctxt s0 k out s t rv
bs pl rows n bo arr tx log buf cell directory floor ceiling:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out (function_body guestFn_get_code)s ->
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(function_body guestFn_get_code,s)=(Some(panSem.Return rv),t) ->
active_block_transaction_tables t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cell Buf Early End D start Out Site Group Catalog Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
destruct(output_storage_key_binding input ctxt s0 k out _ s D Out Site)as(owner & Bs & Sk).
pose proof Group as(h & old & fresh & Ptr & A & Max & BsEnd & TxEnd & B & _).
rewrite B in Bs;injection Bs as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
assert(Fit:w2n(block_key_address bs)+52<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(get_code_storage_key_transition s t (block_key_address bs) rv Ms Sk Fit Run)
as[(Data & Domain & Byte)|(u & mid & At & Key & Globals & Domain & Byte & Around & Mark & Final & DomainFinal & ByteFinal)].
- exact(active_catalog_storage_key_before_pair s t bs pl rows n bo arr tx log buf cell directory floor ceiling
Ms Group Catalog ltac:(lia) ltac:(lia) Early (f_equal snd Data) Domain Byte (fun a _=>f_equal(fun m=>m a)(f_equal fst Data))).
- destruct(active_catalog_storage_key_before_pair s u bs pl rows n bo arr tx log buf cell directory floor ceiling
Ms Group Catalog ltac:(lia) ltac:(lia) Early Globals Domain Byte Around)as(Gr & Before).
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(catalog_code_mark_before_pair u mid bs pl rows n bo arr tx log buf cell directory floor ceiling
Mu Gr Before Cell Buf ltac:(lia) Key Mark)as(Marked & Done).
pose proof(mapped_preserved _ _ _ _ Mark Mu)as Mm.
exact(active_catalog_storage_key_before_pair mid t bs pl rows n bo arr tx log buf cell directory floor ceiling
Mm Marked Done ltac:(lia) ltac:(lia) Early (f_equal snd Final) DomainFinal ByteFinal (fun a _=>f_equal(fun m=>m a)(f_equal fst Final))).
Qed.
End Qz26c9.

Module Qz26ca.
Import Base Classical.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1543 Qz1545 Qz154e Qz1551 Qz1550 Qz14e9 Qz14e7 Qz14be Qz14f2 Qz151c Qz13e7 Qzd6a Qzd62 Qz9fd Qz67b Qz9f7 Qz162 Qz4b Qz9e3 Qzd0d Qzd19 Qz9b7 Qz1544 Qze63 Qz436 Qz22 Qz60f Qz2a0 Qz5 Qz3 Qz19d Qz7e Qz1 Qz17 Qz1d Qz2ff Qz1a3 Qz2f5.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1929 Qz1578 Qz1926 Qz192d Qz192e Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0 Qz26c1 Qz26c2 Qz192f Qz1930 Qz26c3 Qz197f Qz26c4 Qz26c5 Qz26c6 Qz26c7 Qz1982 Qz26c8.

(* Pair (account + storage index) version of CatalogWitnessReadBound. *)

Theorem returning_catalog_witness_before_pair input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor ceiling nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start after_block_read en ->
FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
active_block_transaction_tables en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
w2n sponge_frontier<=w2n bs ->w2n bs<=floor ->
withdrawal_catalog_before_pair en bs pl rows n bo arr tx log buf cell directory floor ceiling ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
withdrawal_catalog_before_pair last bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros D start At Nib Nlo U P G Front Floor C Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as Code.
destruct C as(hp & parts & records & zones & Dir & Snap & Ix & Address & Bound & Regions & Reads).
pose proof G as(h & old & fresh & Ptr & _ & Hi & _).
unfold heap_ptr_at in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
assert(Geo:forall b len,directory_read_piece en hp directory parts records zones b len ->
w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b).
{ intros b len Piece.
pose proof(catalog_read_piece_floor en hp directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Address b len Piece);lia. }
destruct(catalog_account_witness input ctxt s0 k en last lower hp directory parts records zones bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) nib rv D At Nib Nlo U P G Front Dir Snap Geo Run Time)
as(top & Span & Final & Snapshot & _).
pose proof(catalog_index_witness_return_pair input ctxt s0 k en last lower bs pl rows n bo arr tx log (BuilderKeyBuffer buf)
nib rv buf parts records zones D At Nib Nlo U P G Ix Front Run Time)as Index.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(witness_word_kept en last a rv Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At (proj1 Dir) Hi Top Nib A B U P Run Time). }
assert(DirKeep:forall b len,directory_read_piece en hp directory parts records zones b len ->
forall a,contained_word b len a ->memory last a=memory en a).
{ intros b len Piece a (Lo & End).
destruct(Geo b len Piece)as(Nibble & Sponge).
pose proof(directory_piece_bounds en hp directory parts records zones Dir b len Piece)as(_ & _ & Cap).
apply Keep;lia. }
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[exact Index|]]].
split;[exact Address|split;[lia|split;[exact Regions|]]].
destruct Snap as(os & fs & Bs & Tx & Group & _).
destruct(proj1 Ix hp os fs (proj1 Dir) Bs Tx Group)as(item & Name & _ & _ & Ready & Apart & _).
destruct(proj1(proj2 Ix) hp os fs (proj1 Dir) Bs Tx Group)as(sitem & SName & _ & _ & SReady & SApart & _).
assert(SameName:FLOOKUP(globals last)(builder_index_name false)=FLOOKUP(globals en)(builder_index_name false)).
{ exact(run_keeps_key _ _ (proj1 witness_preserves_index)(after_block_read,en) Code
(proj2 witness_preserves_index) _ _ Run). }
assert(SameNameS:FLOOKUP(globals last)(builder_index_name true)=FLOOKUP(globals en)(builder_index_name true)).
{ exact(run_keeps_key _ _ (proj1 witness_preserves_storage_index)(after_block_read,en) Code
(proj2 witness_preserves_storage_index) _ _ Run). }
refine(catalog_reads_before_frame_pair en last hp top directory parts parts records zones ceiling item sitem
Dir Reads DirKeep Name SameName Ready _ SName SameNameS SReady _).
{ pose proof Ready as(Base & Width & Wide & Content).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame en last hp top _ _ _ (table_lanes item) _ Content Span Width eq_refl Domain Byte).
intros b len a Seg (Lo & End).
pose proof(table_contents_segments _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin & _ & Cap).
pose proof(Apart (n2w 88)(w2n bs+80-88)b len (or_introl(conj eq_refl eq_refl)) Seg)as Away.
unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away.
destruct Away;apply Keep;unfold sourceBase in Base;lia. }
{ pose proof SReady as(Base & Width & Wide & Content).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame en last hp top _ _ _ (table_lanes sitem) _ Content Span Width eq_refl Domain Byte).
intros b len a Seg (Lo & End).
pose proof(table_contents_segments _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin & _ & Cap).
pose proof(SApart (n2w 88)(w2n bs+80-88)b len (or_introl(conj eq_refl eq_refl)) Seg)as Away.
unfold segment_apart in Away;change(w2n(n2w 88:word 64))with 88 in Away.
destruct Away;apply Keep;unfold sourceBase in Base;lia. }
Qed.
End Qz26ca.

Module Qz26cb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz1562 Qzd6b Qzd62 Qz993 Qz9ec Qzde5 Qz9b7 Qzcfa Qz2a0 Qz9ff Qz50 Qz7 Qz5 Qz3 Qz19d Qz7e Qz1 Qz17 Qz1d Qz2ff Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Import Qz1577 Qz1926 Qz192d Qz192e Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0 Qz26c1 Qz26c2 Qz192f Qz1930 Qz26c7 Qz26c8 Qz26c9 Qz26ca Qz26c3 Qz197f Qz1982 Qz26c4 Qz26c5 Qz26c6.

(* Pair (account + storage index) version of OwnedCatalogOptionalAccount. *)

Section OwnedAccountLookup.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Lemma owned_catalog_optional_observer(Catalog:state 64 F->Prop)
(AtFrame:forall s t,state_frame t=state_frame s ->Catalog s ->Catalog t)
(TransactionMark:forall s t addr,mapped s ->Catalog s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->Catalog t)
(BlockMark:forall s t addr ret,mapped s ->Catalog s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Catalog t)
(s t:state 64 F) addr rv:
mapped s ->Catalog s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->Catalog en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->Catalog last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->Catalog t.
Proof.
intros M W Ticket A Witness Run.
destruct(returning_sequence(mark_read_call 8 "addr") _ s t rv eq_refl Run)as(u & Mark & Tail).
pose proof(TransactionMark s u addr M W Ticket A Mark)as U.
assert(Au:has_word u(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Mark);exact A).
assert(Here:reached opt s (after_account_mark opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(mapped_preserved _ _ _ _ Mark M)as Mu.
destruct(optional_tail_reached_or_mark _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact(AtFrame u t Frame U).
- assert(Mm:mapped m)by(change(mapped(state_frame m));rewrite Frame;exact Mu).
pose proof(TransactionMark m z addr Mm (AtFrame u m Frame U) Ticket Key Again)as Zt.
assert(Az:has_word z(strlit "addr")addr)by(unfold has_word;rewrite(discard_call_locals _ _ _ _ Again);exact Key).
pose proof(mapped_preserved _ _ _ _ Again Mm)as Mz.
destruct(block_lookup_frame_reached_read _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ exact(AtFrame z t (eq_trans Final Same)Zt).
+ assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact Mz).
pose proof(BlockMark en f addr r Me (AtFrame z en Entry Zt) Ticket Ae Record)as Ft.
pose proof(reached_return_time _ _ _ _ Visit)as Time;rewrite Run,End in Time.
exact(AtFrame last t (eq_trans Final Last)(Witness before last v Visit(AtFrame f before Exit Ft)End Time)).
Qed.


Theorem owned_catalog_optional_account_before_pair ceiling(s t:state 64 F) addr rv:
mapped s ->catalog_message_before_pair bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->catalog_message_before_pair bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->catalog_message_before_pair bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->catalog_message_before_pair bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
exact(owned_catalog_optional_observer (catalog_message_before_pair bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)
(catalog_message_before_at_frame_pair bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)
(owned_catalog_mark_transaction_before_pair bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling)
(owned_catalog_mark_block_before_pair bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling)
s t addr rv).
Qed.
End OwnedAccountLookup.
End Qz26cb.

Module Qz26cc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1562 Qz1577 Qz1578 Qzd6b Qzeb7 Qze90 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qzd62 Qzd6a Qz151c Qz14f2 Qz9ec Qz9b7 Qz146f Qz29d Qz22 Qz436 Qz9e3 Qz60f Qz2a0 Qz5 Qz3 Qz19d Qz7e Qz1 Qz17 Qz1d Qz2ff Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

Import Qz1579 Qz1926 Qz192d Qz192e Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0 Qz26c1 Qz26c2 Qz192f Qz1930 Qz26c7 Qz26c8 Qz26c9 Qz26ca Qz26c3 Qz197f Qz1982 Qz26c4 Qz26c5 Qz26c6 Qz26cb.

(* Pair (account + storage index) version of SystemOwnedCatalogOptional. *)

Theorem system_owned_catalog_optional_before_pair input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out opt s ->
reached Qz1d.entry_call start sys_body sys ->reached sys_body sys opt s ->
catalog_message_before_pair bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_before_pair bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
refine(owned_catalog_optional_account_before_pair bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling
s t addr rv (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) St Query A _ Run).
intros en last v Here (Warm & Catalog) End Ct.
pose proof(message_group_block_rows en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(output_nibble_order input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner & nib & B & Nib & Above).
pose proof Group as(h & old & fresh & H & Al & Size & _ & _ & Bs & _);rewrite Bs in B;injection B as <-.
assert(Ct':lower<=clock last)by(lia).
split.
- exact(owned_message_witness_return input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)
msg fence first owns Cover v D Sys (reached_trans _ _ _ _ _ _ Path Here) U P Warm Front End Ct').
- exact(returning_catalog_witness_before_pair input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor
ceiling nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
End Qz26cc.

Module Qz26cd.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1579 Qz1562 Qz1557 Qzae9 Qzc2c Qz1471 Qz437 Qz154e Qzd6b Qzde8 Qzde9 Qzeb7 Qzd62 Qzd6a Qz9ec Qz29d Qz22 Qz436 Qz60 Qz50 Qza12 Qz60f Qz2a0 Qz5 Qz3 Qz19d Qz7e Qz1 Qz17 Qz1d Qz2ff Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).

Import Qz157a Qz1926 Qz192d Qz192e Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0 Qz26c1 Qz26c2 Qz192f Qz1930 Qz26c7 Qz26c8 Qz26c9 Qz26ca Qz26cb Qz26cc Qz250e Qz26c3 Qz197f Qz1982 Qz26c4 Qz26c5 Qz26c6.

(* Pair (account + storage index) version of SystemOwnedCatalogAccount. *)

Theorem system_owned_catalog_account_before_pair input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out sys_body sys ->
reached sys_body sys (function_body guestFn_get_account)s ->
catalog_message_before_pair bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_before_pair bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=catalog_message_before_pair bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@catalog_message_before_at_frame_pair HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
rewrite get_account_shape in Run,Site.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Z:Catalog z).
{ apply(system_owned_catalog_optional_before_pair input ctxt s0 k out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
Cover CellFit BufFit KeyFit D Out (reached_trans _ _ _ _ _ _ Sys Here) SysRoot Here (AtFrame s en eq_refl W)
CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(AtFrame z b eq_refl Z)as B.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
apply(AtFrame mid t (eq_trans Exit(direct_return_frame _ _ _ _ End))).
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact B].
assert(E:reached sys_body sys empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(message_group_block_rows b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame_keys5 start b mid hp M (declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ SysRoot E) Ptr Align Hi ltac:(lia) Call)
as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
split.
- exact(owned_message_tables_frame b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(active_catalog_older_frame_before_pair b mid hp top bs pl rows count bo arr tx log buf cell directory floor ceiling
Mb Group (proj2 B) Hp Top AlignStop Span Dom Byte (fun a _ H=>Keep a H) Keys)).
Qed.
End Qz26cd.

Module Qz26ce.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz157a Qz1562 Qz157c Qz1551 Qzea8 Qz154e Qzd6b Qzdfe Qzeb8 Qz4c6 Qzeb7 Qzd62 Qz9ec Qz29d Qz22 Qz436 Qzc2c Qza12 Qz50 Qz60f Qz2a0 Qz5 Qz3 Qz19d Qz7e Qz1 Qz17 Qz1d Qz2ff Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Local Abbreviation code_body:=(function_body guestFn_get_code).

Import Qz157d Qz1926 Qz192d Qz192e Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0 Qz26c1 Qz26c2 Qz192f Qz1930 Qz26c7 Qz26c8 Qz26c9 Qz26ca Qz26cb Qz26cc Qz26cd Qz250e Qz26c3 Qz197f Qz1982 Qz26c4 Qz26c5 Qz26c6.

(* Pair (account + storage index) version of SystemOwnedCatalogExtCode. *)

Theorem system_owned_catalog_ext_code_before_pair input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out sys_body sys ->
reached sys_body sys dispatch_body dispatch ->reached dispatch_body dispatch ext s ->
lower<=clock(snd(evaluate(sys_body,sys))) ->
catalog_message_before_pair bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_before_pair bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t /\
(forall a,dispatch_recipient_word dispatch msg a ->memory t a=memory s a).
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(reached_trans _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=catalog_message_before_pair bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@catalog_message_before_at_frame_pair HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo (reached_trans _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Entry Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Mid:Catalog mid).
{ apply(system_owned_catalog_account_before_pair input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
Cover CellFit BufFit ltac:(lia) D Out Sys Account (AtFrame s account_entry eq_refl C)
Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo (reached_trans _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm & Cc).
pose proof(message_group_block_rows code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(output_active_catalog_get_code_before_pair input ctxt s0 k out code_entry post v
bs pl rows count bo arr tx log buf cell directory floor ceiling CellFit BufFit KeyEarly ArrEnd
D Out (reached_trans _ _ _ _ _ _ Sys CodeSite) Active Cc CodeRun)as Done.
destruct Query as(Fit & Words).
pose proof(dispatch_ext_code_words input ctxt s0 k sys dispatch s t addr rv lower bs pl rows count bo arr tx log
(BuilderKeyBuffer buf)msg fence first owns Cover D SysRoot Scope Site U P SysTime (proj1 C) Order Front Addr Fit Words Run)as(WarmT & Keep).
split;[split;[exact WarmT|]|exact Keep].
exact(withdrawal_catalog_before_same_frame_pair post t bs pl rows count bo arr tx log buf cell directory floor ceiling
(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))(proj2 Done)).
Qed.
End Qz26ce.

Module Qz26cf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qze84 Qze98 Qz1580 Qzeb7 Qzd77 Qzd6b Qzd6a Qzd62 Qz154e Qz14be Qz14e8 Qz14e7 Qz151c Qz1550 Qz1551 Qz14f2 Qz14e9 Qz14f1 Qz14f0 Qz1444 Qzc30 Qz6b5 Qzd63 Qz889 Qzd64 Qzd66 Qz9fd Qz9f7 Qz66d Qz67b Qz162 Qz4b Qz183 Qze83 Qz657 Qz5d3 Qz356 Qz40a Qz2f5 Qz13e7 Qz50 Qz1 Qzdb Qz5 Qz7e Qz19d Qz17 Qz1d.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1581 Qz1926 Qz192d Qz192e Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0 Qz26c1 Qz26c2 Qz192f Qz1930 Qz26c7 Qz26c8 Qz26c9 Qz26ca Qz26cb Qz26cc Qz26cd Qz26ce Qz250e Qz26c3 Qz197f Qz1982 Qz26c4 Qz26c5 Qz26c6.

(* Pair (account + storage index) version of WarmCatalogPreservation. *)

Example warm_catalog_globals_checked:
forallb(fun k=>forallb(Qz2f5.entry_ok k warm_catalog_family)(functions guestAst) &&
keeps_key k warm_catalog_family delegated_warm)
[strlit "bal_accounts";builder_index_name false;builder_index_name true]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem warm_message_retains_fenced_catalog_pair {F}(s t:state 64 F) child tab key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory ceiling:
(forall b len,message_table_regions bs pl rows n bo arr tx log (BuilderKeyBuffer buf) fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
ceiling<=w2n tab ->
mapped s ->has_word s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot s child 168 tab ->gas_cell s msg 152=Word tab ->
w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(delegated_warm,s)=(None,t) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Cover G (hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
Fence M K Ev Frame Slot Fit Query Run.
set(builder:=BuilderKeyBuffer buf)in *.
set(base:=message_table_regions bs pl rows n bo arr tx log builder fence first)in *.
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
destruct(warm_message_table s t child tab key bs tx msg fence first owns M K Ev Frame Slot G
BsO TxO MsgO Fit Query Run)as(_ & Updated & Kept).
split;[exact Updated|].
destruct(warm_message_setter_view s t child tab key M K Ev Frame Run)
as(setter & last & rv & Input & Output & _ & T & Key & V & SetRun).
assert(Ms:mapped setter)by(change(mapped(state_frame setter));rewrite Input;exact M).
pose proof(proj1 Dir)as Hp.
assert(Front:allocated_through(w2n hp)(globals setter)).
{ pose proof G as(h & os & fs & ws & H & A & Limit & _).
unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
exists hp;split;[change(heap_ptr_at(state_frame setter)hp);rewrite Input;exact Hp|lia]. }
destruct(setter_keeps_frontier (w2n hp) setter last _ Ms Front SetRun Logic.I)as(top & Pt & Span).
assert(Top:heap_ptr_at t top)by(change(heap_ptr_at(state_frame t)top);rewrite Output;exact Pt).
assert(Names:forall name,List.In name[strlit "bal_accounts";builder_index_name false;builder_index_name true] ->
FLOOKUP(globals t)name=FLOOKUP(globals s)name).
{ intros name In;pose proof warm_catalog_globals_checked as Checked.
rewrite List.forallb_forall in Checked;specialize(Checked name In).
apply Bool.andb_true_iff in Checked as(C & P).
exact(run_keeps_key _ _ C (delegated_warm,s)(proj1 M)P _ _ Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Observe:forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n tab ->
forall a,contained_word b len a ->memory t a=memory s a)
by(intros b len Low Length Below;exact(warm_message_observes_segment s t child tab key bs tx msg fence first owns hp b len
M K Ev Frame Slot G Hp Low Length Below Run)).
destruct(warm_message_retains_peers s t child tab key bs tx msg fence first owns M K Ev Frame Slot G Run)
as(h & os & fs & ws & H & Bl & Tr & Warm & Full & Unique & Peers).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
destruct Snap as(old & fresh & Bo & Tx & Group & Sep).
assert(Active:active_block_transaction_tables s bs pl rows n bo arr tx log builder)
by(exact(message_group_block_rows s bs pl rows n bo arr tx log builder msg fence first owns Cover G)).
set(regular:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(RegularGroup:instance_group s hp regular(os++fs)).
{ split.
- intros item In;destruct(proj1 Full item (in_or_app _ _ _ (or_introl In)))as(R & A).
split;[exact R|intros b len c bytes O Region;apply(A b len c bytes);[apply Cover;left;exact O|exact Region]].
- intros r q R Q Ne;exact(proj2 Full r q (in_or_app _ _ _ (or_introl R)) (in_or_app _ _ _ (or_introl Q)) Ne). }
destruct(record_groups_agree s hp hp bs tx _ _ old fresh os fs _ _ Bo Tx Group Bl Tr RegularGroup)as(<- & <-).
assert(OldPeers:forall r,List.In r(old++fresh) ->table_address r<>tab).
{ destruct(row_binding_member _ _ _ _ _ Warm (or_introl eq_refl))as(pre & selected & post & Where & ((_ & Field) & _)).
change(gas_cell s msg 152=Word(table_address selected))in Field;rewrite Slot in Field;injection Field as Addr.
rewrite Where,map_app in Unique;rewrite (map_app table_address pre) in Unique;cbn[map]in Unique.
intros r In Eq;apply(List.NoDup_remove_2 (map table_address(old++fresh)++map table_address pre)
(map table_address post)(table_address selected)).
- now rewrite <-List.app_assoc.
- apply in_or_app;left;apply in_or_app;left;rewrite <-Addr,<-Eq;apply in_map;exact In. }
pose proof Active as(h & oq & fq & H & _ & _ & BoundsBs & BoundsTx & _).
unfold heap_ptr_at in H;rewrite Hp in H;injection H as <-.
destruct(table_groups_data_frame s t hp top bs pl rows n bo arr tx log builder old fresh Bo Tx Group
(proj1 Span) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) Domain Byte
(conj Domain(fun a=>Kept bs 80 a BsO)) (conj Domain(fun a=>Kept tx 72 a TxO))
(fun r b len a In Seg C=>Peers r b len a (in_or_app _ _ _ (or_introl In)) (OldPeers r In) Seg C))
as(AfterBlock & AfterTx & AfterGroup).
assert(DirectoryKeep:forall b len,directory_read_piece s hp directory segments records zones b len ->
forall a,contained_word b len a ->memory t a=memory s a).
{ intros b len D a C;destruct(directory_piece_bounds s hp directory segments records zones Dir b len D)as(L & Size & _).
apply(Observe b len L Size);[pose proof(proj1(proj1 Reads) b len D);lia|exact C]. }
destruct(proj1 Ix hp old fresh Hp Bo Tx Group)as(item & Index & Width & Order & Ready & Apart & Scratch & Separated).
assert(IndexName:FLOOKUP(globals t)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))
by(apply Names;right;left;reflexivity).
assert(IndexReady:instance_ready t top item).
{ pose proof Ready as(B & W & Stride & Content).
split;[exact B|split;[exact W|split;[exact Stride|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes item) _ Content (proj1 Span) W eq_refl Domain Byte).
intros b len a S C;destruct(table_contents_segments _ _ _ _ _ _ Content B Stride b len S)as(L & Size & _).
apply(Observe b len L Size);[pose proof(proj2(proj1 Reads) item Index Ready b len S);lia|exact C]. }
destruct(proj1(proj2 Ix) hp old fresh Hp Bo Tx Group)as(sitem & SIndex & SWidth & SOrder & SReady & SApart & SScratch & SSeparated).
assert(SIndexName:FLOOKUP(globals t)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true))
by(apply Names;right;right;left;reflexivity).
assert(SIndexReady:instance_ready t top sitem).
{ pose proof SReady as(B & W & Stride & Content).
split;[exact B|split;[exact W|split;[exact Stride|]]].
apply(table_contents_frame s t hp top _ _ _ (table_lanes sitem) _ Content (proj1 Span) W eq_refl Domain Byte).
intros b len a S C;destruct(table_contents_segments _ _ _ _ _ _ Content B Stride b len S)as(L & Size & _).
apply(Observe b len L Size);[pose proof(proj2 Reads sitem SIndex SReady b len S);lia|exact C]. }
exists top,segments,records,zones;split.
- exact(catalog_directory_piece_frame s t hp top directory segments segments records zones Dir M Domain Byte Top
(proj1 Span)(or_introl eq_refl)(Names _ (or_introl eq_refl)) DirectoryKeep).
- split;[exists old,fresh;exact(conj AfterBlock(conj AfterTx(conj AfterGroup Sep)))|].
split.
+ refine(conj _(conj _ _));[intros high post fresh' H' B' T' G'..|].
3:{ exact(apart_kept s t item sitem hp hp top top(proj2(proj2 Ix))Index Ready SIndex SReady IndexName SIndexName IndexReady SIndexReady). }
all:unfold heap_ptr_at in H';unfold heap_ptr_at in Top;
rewrite Top in H';injection H' as <-;
destruct(record_groups_agree t top top bs tx _ _ old fresh post fresh' _ _ AfterBlock AfterTx AfterGroup B' T' G')as(<- & <-).
* exists item;split;[now rewrite IndexName|].
exact(conj Width(conj Order(conj IndexReady(conj Apart(conj Scratch Separated))))).
* exists sitem;split;[now rewrite SIndexName|].
exact(conj SWidth(conj SOrder(conj SIndexReady(conj SApart(conj SScratch SSeparated))))).
+ split;[exact Floor|split;[lia|split;[exact Regions|]]].
exact(catalog_reads_before_frame_pair s t hp top directory segments segments records zones ceiling item sitem
Dir Reads DirectoryKeep Index IndexName Ready IndexReady SIndex SIndexName SReady SIndexReady).
Qed.
End Qz26cf.

Module Qz26d0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qz157e Qz154e Qzd6a Qzd62 Qz1557 Qz1551 Qz183 Qz46 Qze89 Qze5 Qz2e4 Qz13e7 Qzdd5 Qze7f Qze83 Qzea1 Qze9a Qze88 Qzd68 Qze7a Qze95 Qz5e6 Qza4 Qz50 Qz1a3 Qz7e Qz19d Qz17 Qz1d Qz5 Qz3 Qz1582 Qzd77 Qz66d Qzd6b Qzdb Qz162 Qz4b Qz797 Qz1c8 Qz1 Qz2ff.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1583 Qz1926 Qz192d Qz192e Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0 Qz26c1 Qz26c2 Qz192f Qz1930 Qz26c7 Qz26c8 Qz26c9 Qz26ca Qz26cb Qz26cc Qz26cd Qz26ce Qz26cf Qz250e Qz26c3 Qz197f Qz1982 Qz26c4 Qz26c5 Qz26c6.

(* Pair (account + storage index) version of DispatchCatalogDelegationCopy. *)

Definition dispatch_catalog_after_address_copy_pair {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns :=
exists gate ended,
reached after_dispatch_recipient_code s delegation_guard_tail gate /\state_frame t=state_frame ended /\
has_word gate(strlit "msg")msg /\leaf_table_slot gate msg 152 first /\
message_tables_owning gate bs tx msg fence first owns /\
evaluate(delegation_guard_tail,gate)=(preparation_outcome raised rv,ended) /\
((raised=false /\delegation_exit gate ended gate false rv /\
active_block_transaction_tables gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before_pair gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence))
\/ exists end_arm key stop copied last,
reached delegation_guard_tail gate dispatch_copy_rest copied /\
evaluate(dispatch_copy_rest,copied)=(delegation_outcome(if raised then Some rv else None),last) /\
state_frame end_arm=state_frame last /\has_word copied(strlit "daddr")key /\aligned 3 key /\
w2n key+24<=w2n stop /\
message_tables_owning copied bs tx msg fence first(add_interval owns key stop) /\
active_block_transaction_tables copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before_pair copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot copied msg 152 first /\message_warm_handle copied child msg /\delegation_exit gate ended end_arm raised rv /\
(raised=false ->exists warmed fin,
reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\
state_frame last=state_frame fin /\has_word warmed(strlit "daddr")key /\
message_tables_owning warmed bs tx msg fence first(add_interval owns key stop) /\
withdrawal_catalog_before_pair warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence))).
End Qz26d0.

Module Qz26d1.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Qz1583 Qze9b Qze9c Qz5e6 Qz1551 Qz1557 Qzd6b Qzd6a Qzd62 Qzd77 Qzeb7 Qz162 Qz4b Qz1d Qz2ff Qz17 Qz5 Qz3 Qz19d Qz7e Qz51 Qz50 Qz1a3.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1588 Qz1926 Qz192d Qz192e Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0 Qz26c1 Qz26c2 Qz192f Qz1930 Qz26c7 Qz26c8 Qz26c9 Qz26ca Qz26cb Qz26cc Qz26cd Qz26ce Qz26cf Qz250e Qz26c3 Qz197f Qz1982 Qz26c4 Qz26c5 Qz26c6 Qz26d0.

(* Pair (account + storage index) version of RaisedDelegationCatalog. *)

Theorem exceptional_delegation_owned_catalog_pair {F}(s t:state 64 F)rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->dispatch_catalog_after_address_copy_pair s t true rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor(w2n fence).
Proof.
intros Cover M (gate & ended & Here & Exit & Name & First & Warm & Guard & Cases).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
split.
- change(message_tables_owning(state_frame t)bs tx msg fence first owns).
rewrite Exit;exact(raised_delegation_tables gate ended rv bs tx msg fence first owns Mg Warm Guard).
- destruct Cases as[(Bad & _)|(end_arm & key & stop & copied & last & At & Tail & End & Addr & Align & Room & Group & Block & Catalog & _ & _ & Back & _)];[discriminate|].
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
change(evaluate(dispatch_copy_rest,copied)=(Some(Exception(strlit "EvmErr")rv),last))in Tail.
pose proof(raised_delegated_access_data copied last rv (proj1 Mc) Tail)as Data.
pose proof(f_equal fst Data:memory last=memory copied)as Memory.
pose proof(f_equal snd Data:globals last=globals copied)as Globals.
destruct(evaluate_invariants _ _ _ _ Tail)as(Dom & _ & Byte & _).
pose proof Group as(h & old & fresh & ws & Ptr & Al & High & _).
assert(Top:heap_ptr_at last h)by(unfold heap_ptr_at;rewrite Globals;exact Ptr).
pose proof(proj2(active_catalog_older_frame_before_pair copied last h h bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) Mc Block Catalog Ptr Top Al (conj(N.le_refl _)High) Dom Byte
(fun a _ _=>f_equal(fun m=>m a)Memory) (fun k _=>f_equal(fun g=>FLOOKUP g k)Globals)))as Last.
change(end_arm=ended)in Back;subst end_arm.
exact(withdrawal_catalog_before_same_frame_pair last t bs pl rows n bo arr tx log buf cell directory floor _ (eq_trans Exit End) Last).
Qed.
End Qz26d1.

Module Qz26d2.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz157a Qz157c Qz1551 Qzea8 Qzdfe Qzeb8 Qz4c6.
Import Qz15a4 Qz1134 Qz156a Qz147d Qz6b7.
Import Qz1579 Qz1557 Qzae9 Qzc2c Qz1471 Qz437 Qzde8 Qzde9 Qz60 Qza12.
Import Qz15a3.
Import Qz1562 Qz1577 Qz1578 Qzd6b Qzeb7 Qze90 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qzd6a Qz151c Qz14f2 Qz9ec Qz9b7 Qz146f Qz29d Qz22 Qz436 Qz9e3 Qz60f Qz2a0 Qz19d Qz2ff Qz1a3.
Import Qzcdb Qz15a2 Qz1595 Qzd0d Qzd19 Qz31c Qzd63 Qzd64 Qz7.
Import Qzd62.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Import Qz9c3 Qz67b Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qzdf9 Qze6f Qzd6a Qz9ec.
Import Qze70.
Import Qz15a5 Qz15a4 Qz15a3 Qz1134 Qzd64 Qzd63.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Local Abbreviation code_body:=(function_body guestFn_get_code).
Local Abbreviation getcode:=(function_body guestFn_get_code).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
(* P5 (A): the owned-word lookup lemmas with the region widened to plus_tx_record, which covers (tx,72). *)
Theorem active_code_region_operand_tx {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret (a:word 64):
let buf:=block_key_address bs in mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall base bytes,
plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx base bytes ->contained_word base bytes a ->
(w2n a+8<=w2n buf \/ w2n buf+52<=w2n a) ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Run base bytes Region Own Apart.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- exact(f_equal(fun pair=>fst pair a) Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(storage_key_result entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt tx);lia) Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(storage_key_range entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt tx);lia) Make)as(Gz & Around);
pose proof(active_storage_key_frame entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz (proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply bind_same).
destruct(mark_active_code_key u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia) Key Write)as(Gm & Keep).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
rewrite Mem,(Keep base bytes a Region Own).
change(memory z a=memory s a);rewrite(Around a Apart);exact(f_equal(fun pair=>fst pair a)Before).
Qed.
End Qz26d2.

Module Qz26d3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qze99 Qz157f Qz1581 Qz1551 Qz1557 Qzd6b Qzd77 Qzeb7 Qzd62 Qze5 Qz183 Qze83 Qz5e6 Qz154e Qz162 Qz66d Qz67b Qzdb Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz1 Qz50 Qz1a3 Qz2ff.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz1582 Qz1926 Qz192d Qz192e Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0 Qz26c1 Qz26c2 Qz192f Qz1930 Qz26c7 Qz26c8 Qz26c9 Qz26ca Qz26cb Qz26cc Qz26cd Qz26ce Qz26cf Qz250e Qz26c3 Qz197f Qz1982 Qz26c4 Qz26c5 Qz26c6.

(* Pair (account + storage index) version of FinishedWarmingCatalog. *)

Import Parameters.
Import Qz67b Qze5 Qz16df Qz46 Qz26c7 Qz26cf Qz114b Qze96 Qze84.
(* P5 (A): the delegation warming keeps the transaction record. *)
Lemma tx_below_child {F}(s:state 64 F)bs tx msg fence first owns child a off:
message_tables_owning s bs tx msg fence first owns ->frame_record child ->contained_word tx 72 a ->off<=280 ->
a<>(child+n2w off)%w.
Proof.
intros(hp & old & fresh & warm & _ & _ & Lim & _ & TF & FM & MF & FH & _)(Lo & Hi & _)(In1 & In2)Off Eq.
apply(f_equal w2n)in Eq;pose proof limit_scratch;change scratchEnd with 2965299200 in Hi.
rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz26d3.

Module Qz26d4.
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
Import Qz157d Qz1562 Qz1551 Qze95 Qzea1 Qz903 Qze83 Qz5e6 Qzd6b Qzd68 Qzd62 Qzd77 Qz66d Qz9ec Qz4c6 Qzdfe Qz29d Qz22 Qz9ff Qz7e Qz19d Qz2ff Qz5 Qz3 Qz1 Qz17 Qz1d Qz1a3 Qz50 Qz60f Qz2a0 Qz436.
Import Qz1584 Qz1926 Qz192d Qz192e Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0 Qz26c1 Qz26c2 Qz192f Qz1930 Qz26c7 Qz26c8 Qz26c9 Qz26ca Qz26cb Qz26cc Qz26cd Qz250e Qz26c3 Qz197f Qz1982 Qz26c4 Qz26c5 Qz26c6 Qz26ce.
Import words.
Import Qz1583 Qz1584 Qz1585 Qz157e Qze81 Qze9a Qze88 Qze95 Qze83 Qz4ab Qz2e4 Qz4c6 Qze7a Qzd6b Qzd77 Qzd68 Qzd62 Qzdfe Qz9ec Qz29d Qz22 Qz437 Qzdb Qz436 Qz60f Qz2a0 Qz9ff Qz50 Qz2ff Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz1a3 Qz1.
Import Qz1586 Qz1926 Qz192d Qz192e Qz1931 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0 Qz26c1 Qz26c2 Qz192f Qz1930 Qz26c7 Qz26c8 Qz26c9 Qz26ca Qz26cb Qz26cc Qz26cd Qz26ce Qz26cf Qz250e Qz26c3 Qz197f Qz1982 Qz26c4 Qz26c5 Qz26c6 Qz26d0.
Import Qz26d2 Qz67b Qze5 Qz16df Qz46 Qz26d3 Qz1562 Qz4b Qz1551 Qz1932 Qzd64 Qzd63 Qzebe Qze9e Qze9c.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
(* P5 (A): the normal system dispatch (delegation guard, copy, warming, delegated code, final stores) keeps the transaction record. *)
Lemma tx_below_msg {F}(s:state 64 F)bs tx msg fence first owns a off:
message_tables_owning s bs tx msg fence first owns ->contained_word tx 72 a ->off<=176 ->
w2n a<scratchStart /\a<>(msg+n2w off)%w.
Proof.
intros(hp & old & fresh & warm & _ & _ & Lim & _ & TF & FM & MF & FH & _)(In1 & In2)Off.
pose proof limit_scratch;pose proof(w2n_lt(heap_limit:word 64)).
split;[lia|intro Eq;apply(f_equal w2n)in Eq;rewrite frame_slot_offset in Eq by lia;lia].
Qed.
Lemma pair_to_base_catalog {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros(hp & segs & recs & zns & Dir & Snap & Ix & Floor & Bound & Regions & Reads).
exists hp,segs,recs,zns;exact(conj Dir(conj Snap(conj(proj1 Ix)(conj Floor(conj Bound(conj Regions(proj1 Reads))))))).
Qed.
End Qz26d4.

Module Qz26d5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qz1589 Qzf3c Qzf3d Qzf3b Qzf3e Qze01 Qz38f Qzd8a Qz60f Qze5 Qz2a5 ProtectedGlobal Qz2f5 Qz659 Qz1 Qz2a0 Qz1d Qz17 Qz2ff Qz5 Qz3 Qz19d Qz7e Qz51 Qz50 Qz1a3.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz19a2 Qz843 Qz46 Qzd77 Qz158b Qze7f Qzdd5 Qze9b Qze9a Qz5e6 Qze7a Qz157e Qzdb Qz162 Qz67b.
Lemma warm_frame_slots {F}(s t:state 64 F)msg:
(forall i: N,152<=i<=160 ->gas_cell t msg i=gas_cell s msg i) ->
message_warm_order s msg ->message_warm_order t msg.
Proof.
intros Keep Order.
change(w2n msg+176<=w2n(theWord(gas_cell t msg 152)) /\w2n(theWord(gas_cell t msg 152))+88<=w2n(theWord(gas_cell t msg 160))).
rewrite !Keep by lia;exact Order.
Qed.

Lemma exceptional_warm_order {F}(s t:state 64 F)rv bs tx msg fence first owns:
mapped s ->has_word s(strlit "msg")msg ->message_tables_owning s bs tx msg fence first owns ->
evaluate(after_dispatch_recipient_code,s)=(preparation_outcome true rv,t) ->
message_warm_order s msg ->message_warm_order t msg.
Proof.
intros M Msg Group Run Order.
destruct(exceptional_delegation_guard _ s s t msg rv (proj1 M)(reached_root code_resume_tail s)Msg Run)
as(gate & ended & Here & Name & Frame & Eval & Exit).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:message_tables_owning gate bs tx msg fence first owns).
{ change(message_tables_owning(state_frame gate)bs tx msg fence first owns);now rewrite Frame. }
destruct(finished_delegated_buffer gate ended true rv bs tx msg fence first owns Mg Gate Eval)
as[(Bad & _)|(end_arm & hp & stop & copied & last & At & Tail & End & Key & (Al & Room & Ptr & Gl & Keep) & New & Back)];[discriminate|].
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
change(evaluate(dispatch_copy_rest,copied)=(Some(Exception(strlit "EvmErr")rv),last))in Tail.
pose proof(raised_delegated_access_data copied last rv (proj1 Mc) Tail)as Data.
pose proof(f_equal fst Data:memory last=memory copied)as Memory.
change(end_arm=ended)in Back;subst end_arm.
pose proof Gate as(h0 & os & fs & ws & H & _ & _ & _ & _ & _ & Fit & End0 & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
change(message_warm_order(state_frame t)msg);rewrite Exit,End.
refine(warm_frame_slots gate last msg _ _).
- intros i R;unfold gas_cell;rewrite Memory;apply Keep;left.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- change(message_warm_order(state_frame gate)msg);now rewrite Frame.
Qed.

Lemma handler_warm_order {F}(start h t:state 64 F) lower child msg rv bs tx fence first owns:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start(lower+1) ->
saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start prep_handler h ->lower<=clock h ->
frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
message_tables_owning h bs tx msg fence first owns ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->
message_warm_order h msg ->message_warm_order t msg.
Proof.
intros M Base U P At Time Fr Ev Msg Snap Group Run.
destruct(matched_handler_footprint start h t lower child msg rv [] eq_refl M Base U P At Time Fr Ev Msg Snap Run)as(_ & Words).
pose proof Group as(hp & old & fresh & warm & Ptr & _ & Hi & _ & _ & _ & MsgTop & FirstEnd & _).
change(w2n hp<=scratchStart)in Hi.
apply warm_frame_slots;intros i R;unfold gas_cell;apply Words.
- rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz26d5.

Module Qz26d6.
Import Qz26d5 Qz19a2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz156a Qz1567 Qz154e Qzd6a Qzd62 Qze77 Qze8f Qz4c6 Qze7a Qzdd4 Qze7e Qz9b6 Qze5 Qz183 Qz2e4 Qz29d Qz436 Qz9ec Qzdb Qz50 Qz2a0 Qz60f Qz9ff Qz22 Qz1 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz2ff Qz1a3 Qzd6b Qzea8 Qz157d Qz1562 Qzeb7 Qz1551 Qz46 Qz941 Qze89 Qz6de Qz4c8 Qz352 Qz2f5 Qzd77 Qzdfe Qzd64 Qz1c8 Qzd75 Qz66d Qz67b Qzd66.
Open Scope N_scope.
Import Qz1944 Qz194a Qz1935 Qz67b.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation ext := (function_body guestFn_ext_code_of).
Import Qz157e Qz1926 Qz192d Qz192e Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0 Qz26c1 Qz26c2 Qz192f Qz1930 Qz26c7 Qz26c8 Qz26c9 Qz26ca Qz26cb Qz26cc Qz26cd Qz250e Qz26c3 Qz197f Qz1982 Qz26c4 Qz26c5 Qz26c6 Qz26ce.

(* Pair (account + storage index) version of SystemDispatchRecipientCatalog. *)

(* P5 head seed: the system recipient dispatch keeps the tx record and journal-target headers. *)
Theorem system_dispatch_recipient_owned_txh input ctxt s0 k out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out dispatch_body s ->
reached output_init out (function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys dispatch_body s ->
lower<=clock(snd(evaluate(function_body guestFn_process_unchecked_system_transaction,sys))) ->
frame_record child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->gas_cell s child 112=Word msg ->
system_recipient_inputs s msg bs ->message_warm_handle s child msg ->dispatch_order s(child+n2w 168)%w ->
storage_key_order bs tx ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->leaf_table_slot s msg 152 first ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(dispatch_body,s)=(preparation_outcome raised rv,t) ->lower<=clock t ->
exists post last code_value,
reached dispatch_body s after_dispatch_recipient_code post /\
evaluate(after_dispatch_recipient_code,post)=(preparation_outcome raised rv,last) /\state_frame t=state_frame last /\
has_word post(strlit "msg")msg /\FLOOKUP(locals post)(strlit "rcode")=Some code_value /\
active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before_pair post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot post msg 152 first /\message_warm_handle post child msg /\
message_tables_owning post bs tx msg fence first owns /\
(message_warm_order s msg ->message_warm_order post msg) /\
(forall a,contained_word tx 72 a \/journal_header s tx a ->memory post a=memory s a).
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:leaf_table_slot s child 112 msg)by(split;[apply(scalar_frame_access s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(finished_system_recipient_site raised _ _ s t child msg rv (reached_root _ _) (proj1 Ms)
Ev Slot (system_recipient_dispatch_inputs s msg bs Inputs) Run)
as(call & end_ & target & Here & Same & Key & Match & Msg & Exit & R).
pose proof Inputs as(ptr & Lo & Hi & Word & _);rewrite Word in Match;injection Match as <-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]
after_dispatch_recipient_code,call)=(preparation_outcome raised rv,end_))in R.
destruct(unary_finished_with_continuation raised dispatch_body s call end_ _ _ _ _ _ _ _ ptr rv
(proj1 Mc) (no_dispatch_nonfee_error (strlit "ext_code_of") eq_refl) Here Fn Key R)
as(ent & ef & val & post & last & Visit & Addr & En & Call & Next & Tail & Frame & End & Code & Names).
assert(Cut:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:has_word post(strlit "msg")msg)by(unfold has_word;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:message_tables_owning ent bs tx msg fence first owns).
{ change(message_tables_owning(state_frame ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp & old & fresh & warm & _ & _ & _ & BsFit & _).
assert(Query:forall a,query_words ptr 20 a ->exists b len,owns b len /\contained_word b len a).
{ intros a A;destruct(preblock_query_covered bs pl rows n log bo arr (BuilderKeyBuffer buf)tx ptr 20
ltac:(unfold sourceBase in Lo;lia) ltac:(lia) ltac:(pose proof(w2n_lt tx);lia) a A)as(b & len & Region & W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(Before:withdrawal_catalog_before_pair ent bs pl rows n bo arr tx log buf cell directory floor(w2n fence)).
{ exact(withdrawal_catalog_before_same_frame_pair s ent bs pl rows n bo arr tx log buf cell directory floor (w2n fence)
(eq_trans En Same) C). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(system_owned_catalog_ext_code_before_pair input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime
(conj Operand Before) Base Front (conj CopyFit Query) Addr U P Call Cut)
as((WarmEnd & Catalog) & Keep).
assert(FinalTables:message_tables_owning post bs tx msg fence first owns).
{ change(message_tables_owning(state_frame post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(message_group_block_rows post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(withdrawal_catalog_before_same_frame_pair ef post bs pl rows n bo arr tx log buf cell directory floor (w2n fence) Frame Catalog)|].
assert(TxRecip:forall a,contained_word tx 72 a \/journal_header s tx a ->memory post a=memory s a).
{ pose proof(message_group_block_rows ent bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Operand)as TablesEnt.
pose proof(withdrawal_catalog_before_forget_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)as ScanEnt.
destruct(ext_code_keeps_txh input ctxt s0 k out ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory floor
CellFit BufFit KeyEarly ArrEnd D Out(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Dispatch Visit))TablesEnt ScanEnt
Base Front Lo ltac:(lia) Addr U P Call Cut)as(_ & TxK).
intros a In;change(memory(state_frame post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
assert(In':contained_word tx 72 a \/journal_header ent tx a).
{ destruct In as[In|Ha];[left;exact In|right;change(journal_header(state_frame ent)tx a);rewrite En,Same;exact Ha]. }
rewrite(TxK a In');change(memory(state_frame ent)a=memory s a);now rewrite En,Same. }
assert(Observed:forall a,dispatch_recipient_word s msg a ->memory post a=memory s a).
{ intros a A;change(memory(state_frame post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(state_frame ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+ now rewrite(reached_domain _ _ _ _ Next).
+ unfold gas_cell in *;rewrite Observed;[exact Value|left;unfold contained_word].
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
- assert(Ordered:message_warm_order s msg ->message_warm_order post msg).
{ apply warm_frame_slots;intros i RangeI;unfold gas_cell;apply Observed;left.
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia. }
split;[|exact(conj FinalTables(conj Ordered TxRecip))].
destruct Handle as(tab & _ & WarmChild & WarmMessage).
exists tab;split.
+ rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ s _ _ (proj1 Ms) dispatch_keeps_ev Next));exact Ev.
+ split;unfold gas_cell in *;rewrite Observed;try assumption.
* right;split;[|exact SlotOrder].
destruct(frame_record_room child Fr)as(High & Low);change scratchEnd with 2965299200 in High.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
* left;unfold contained_word.
pose proof Warm as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & Room & _).
rewrite frame_slot_offset by(pose proof(w2n_lt first);lia);lia.
Qed.
End Qz26d6.

Module Qz26d7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qze99 Qz157f Qz1581 Qz1551 Qz1557 Qzd6b Qzd77 Qzeb7 Qzd62 Qze5 Qz183 Qze83 Qz5e6 Qz154e Qz162 Qz66d Qz67b Qzdb Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz1 Qz50 Qz1a3 Qz2ff.

Open Scope N_scope.
Local Opaque evaluate.

Import Qz1582 Qz1926 Qz192d Qz192e Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0 Qz26c1 Qz26c2 Qz192f Qz1930 Qz26c7 Qz26c8 Qz26c9 Qz26ca Qz26cb Qz26cc Qz26cd Qz26ce Qz26cf Qz250e Qz26c3 Qz197f Qz1982 Qz26c4 Qz26c5 Qz26c6.

(* Pair (account + storage index) version of FinishedWarmingCatalog. *)

Import Parameters.
Import Qz26d3 Qz1935 Qz1937 Qz194a Qz1580 Qzc30 Qz889 Qzd6b Qzd66 Qz9fd Qz6b0 Qz6b5.
Import Qz67b Qze5 Qz16df Qz46 Qz26c7 Qz26cf Qz114b Qze96 Qze84.
(* P5 head seed: the delegation warming keeps the tx record and the journal-target headers. *)
Theorem finished_warming_catalog_txh {F}(copied last:state 64 F) child key bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:
let builder:=BuilderKeyBuffer buf in
(forall b len,message_table_regions bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
mapped copied ->frame_record child ->has_word copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->
leaf_table_slot copied child 168 first ->leaf_table_slot copied msg 152 first ->
message_tables_owning copied bs tx msg fence first owns ->
withdrawal_catalog_before_pair copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
w2n key+20<=dimword 64 ->
(forall a,query_words key 20 a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(dispatch_copy_rest,copied)=(None,last) ->
exists warmed fin,reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\state_frame last=state_frame fin /\
has_word warmed(strlit "daddr")key /\message_tables_owning warmed bs tx msg fence first owns /\
withdrawal_catalog_before_pair warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(forall a,contained_word tx 72 a \/journal_header copied tx a ->memory warmed a=memory copied a).
Proof.
intros builder Cover M Fr K Ev Slot Msg Warm Bound Fit Query Run.
pose proof(message_group_block_rows copied bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Group.
pose proof Warm as(h & old & fresh & ws & Hp & Align & High & _ & TxFit & Mf & Top & _).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(FitW:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
refine(finished_warming_tables_observer copied last child first key bs tx msg fence first owns
(fun s=>withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\(forall a,contained_word tx 72 a \/journal_header copied tx a ->memory s a=memory copied a))
(fun s=>withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\(forall a,contained_word tx 72 a \/journal_header copied tx a ->memory s a=memory copied a))
M Fr K Ev Slot (proj2 Msg) Warm BsO TxO MsgO Fit Query _ _ _ _ Run).
- intros mid Mem Globals Domain Byte.
assert(TopPtr:heap_ptr_at mid h)by(unfold heap_ptr_at;now rewrite Globals).
split;[|intros a _;now rewrite Mem].
exact(proj2(active_catalog_older_frame_before_pair copied mid h h bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) M Group Bound Hp TopPtr Align (conj(N.le_refl _)High) Domain Byte
(fun a _ _=>f_equal(fun m=>m a)Mem) (fun name _=>f_equal(fun g=>FLOOKUP g name)Globals))).
- intros s t fee Ms Es Tables Charge(Before & Kept).
pose proof(message_group_block_rows s bs pl rows n bo arr tx log builder msg fence first owns Cover Tables)as G.
split;[exact(proj2(returning_delegation_fee_catalog_before_pair s t child fee bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) Ms Fr Es G Before Charge))|].
destruct(returning_delegation_fee s t child fee Ms Es Charge)as(_ & _ & Words).
intros a[In|Ha];rewrite Words;[exact(Kept a(or_introl In))|exact(tx_below_child s bs tx msg fence first owns child a 64 Tables Fr In ltac:(lia))|
exact(tx_below_child s bs tx msg fence first owns child a 184 Tables Fr In ltac:(lia))|exact(Kept a(or_intror Ha))| |].
+ exact(header_child_apart s bs pl rows n bo arr tx log builder msg fence first owns a child Cover Tables
(header_slot_kept s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)Fr 64 ltac:(lia)).
+ exact(header_child_apart s bs pl rows n bo arr tx log builder msg fence first owns a child Cover Tables
(header_slot_kept s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)Fr 184 ltac:(lia)).
- intros s t Ms Name Es Ss Field Tables Write(Before & Kept).
split;[exact(proj2(warm_message_retains_fenced_catalog_pair s t child first key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory (w2n fence) Cover Tables Before ltac:(lia) Ms Name Es Ss Field Fit Query Write))|].
destruct(warm_message_table s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables BsO TxO MsgO Fit Query Write)as(_ & _ & Words).
intros a[In|Ha];[rewrite(Words tx 72 a TxO In);exact(Kept a(or_introl In))|].
pose proof(header_slot_kept s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)as(j & tb & Ij & Gj & Ca).
destruct(warm_message_retains_peers s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables Write)
as(hq & oq & fq & wq & Hq & Blq & Trq & Wmq & Grq & NDq & Peer).
destruct(journal_row j Ij)as(r & Ir & Or).
destruct(row_binding_member s tx tx_rows fq r Trq Ir)as(xs & q & ys & Eq & ((_ & Gq) & _)).
change(gas_cell s tx(record_offset r)=Word(table_address q))in Gq;rewrite Or,Gj in Gq;injection Gq as Tq.
destruct(row_binding_member s msg message_access_rows wq(Build_record_table 152 20 24 4)Wmq ltac:(left;reflexivity))
as(xs' & w0 & ys' & Eq' & ((_ & Gw) & _)).
change(gas_cell s msg 152=Word(table_address w0))in Gw;rewrite Field in Gw;injection Gw as Tw.
assert(Iq:List.In q((oq++fq)++wq))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
rewrite(Peer q(table_address q)88 a Iq);[exact(Kept a(or_intror Ha))| |left;split;reflexivity|rewrite<-Tq;exact Ca].
intro Same;rewrite map_app in NDq.
apply(nodup_app_disjoint _ _ (table_address q) NDq).
+ rewrite map_app;apply List.in_or_app;right;apply in_map;rewrite Eq;apply List.in_elt.
+ rewrite Same,Tw,Eq';apply in_map;apply List.in_elt.
- intros s Before;exact Before.
Qed.
End Qz26d7.

Module Qz26d8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qz157e Qz154e Qzd6a Qzd62 Qz1557 Qz1551 Qz183 Qz46 Qze89 Qze5 Qz2e4 Qz13e7 Qzdd5 Qze7f Qze83 Qzea1 Qze9a Qze88 Qzd68 Qze7a Qze95 Qz5e6 Qza4 Qz50 Qz1a3 Qz7e Qz19d Qz17 Qz1d Qz5 Qz3 Qz1582 Qzd77 Qz66d Qzd6b Qzdb Qz162 Qz4b Qz797 Qz1c8 Qz1 Qz2ff.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1583 Qz1926 Qz192d Qz192e Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0 Qz26c1 Qz26c2 Qz192f Qz1930 Qz26c7 Qz26c8 Qz26c9 Qz26ca Qz26cb Qz26cc Qz26cd Qz26ce Qz26cf Qz250e Qz26c3 Qz197f Qz1982 Qz26c4 Qz26c5 Qz26c6.

(* Pair (account + storage index) version of DispatchCatalogDelegationCopy. *)

Import Qz26d0 Qz26d3 Qz26d7 Qz1935 Qz194a Qz67b.
(* P5 head seed: the delegation copy relation with tx-record and journal-header keeps at gate, copied and warmed. *)
Definition dispatch_copy_txh {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns :=
exists gate ended,
reached after_dispatch_recipient_code s delegation_guard_tail gate /\(forall a,contained_word tx 72 a \/journal_header s tx a ->memory gate a=memory s a) /\state_frame t=state_frame ended /\
has_word gate(strlit "msg")msg /\leaf_table_slot gate msg 152 first /\
message_tables_owning gate bs tx msg fence first owns /\
evaluate(delegation_guard_tail,gate)=(preparation_outcome raised rv,ended) /\
((raised=false /\delegation_exit gate ended gate false rv /\
active_block_transaction_tables gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before_pair gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence))
\/ exists end_arm key stop copied last,
reached delegation_guard_tail gate dispatch_copy_rest copied /\(forall a,contained_word tx 72 a \/journal_header gate tx a ->memory copied a=memory gate a) /\
evaluate(dispatch_copy_rest,copied)=(delegation_outcome(if raised then Some rv else None),last) /\
state_frame end_arm=state_frame last /\has_word copied(strlit "daddr")key /\aligned 3 key /\
w2n key+24<=w2n stop /\
message_tables_owning copied bs tx msg fence first(add_interval owns key stop) /\
active_block_transaction_tables copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before_pair copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot copied msg 152 first /\message_warm_handle copied child msg /\delegation_exit gate ended end_arm raised rv /\
(raised=false ->exists warmed fin,
reached dispatch_copy_rest copied after_warming warmed /\evaluate(after_warming,warmed)=(None,fin) /\
state_frame last=state_frame fin /\has_word warmed(strlit "daddr")key /\
message_tables_owning warmed bs tx msg fence first(add_interval owns key stop) /\
withdrawal_catalog_before_pair warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(forall a,contained_word tx 72 a \/journal_header copied tx a ->memory warmed a=memory copied a))).

Theorem dispatch_through_delegation_copy_txh {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->has_word s(strlit "msg")msg ->frame_record child ->message_warm_handle s child msg ->
active_block_transaction_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->leaf_table_slot s msg 152 first ->
message_tables_owning s bs tx msg fence first owns ->
evaluate(after_dispatch_recipient_code,s)=(preparation_outcome raised rv,t) ->
dispatch_copy_txh s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns.
Proof.
intros Cover M Msg Fr Handle G C First Warm Run.
unfold dispatch_copy_txh.
change(evaluate(code_resume_tail,s)=(preparation_outcome raised rv,t))in Run.
assert(Guard:exists gate ended,reached code_resume_tail s delegation_guard_tail gate /\
has_word gate(strlit "msg")msg /\state_frame gate=state_frame s /\
evaluate(delegation_guard_tail,gate)=(preparation_outcome raised rv,ended) /\state_frame t=state_frame ended).
{ destruct raised;[eapply exceptional_delegation_guard|eapply returning_delegation_guard];
[exact(proj1 M)|apply reached_root|exact Msg|exact Run|exact(proj1 M)|apply reached_root|exact Msg|exact Run]. }
destruct Guard as(gate & ended & Here & Name & Frame & Eval & Exit).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:active_block_transaction_tables gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ change(active_block_transaction_tables(state_frame gate)bs pl rows n bo arr tx log(BuilderKeyBuffer buf));now rewrite Frame. }
pose proof(withdrawal_catalog_before_same_frame_pair s gate bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) Frame C)as Catalog.
assert(FirstGate:leaf_table_slot gate msg 152 first).
{ change(leaf_table_slot(state_frame gate)msg 152 first);now rewrite Frame. }
assert(HandleGate:message_warm_handle gate child msg).
{ change(message_warm_handle(state_frame gate)child msg);now rewrite Frame. }
assert(WarmGate:message_tables_owning gate bs tx msg fence first owns)
by(change(message_tables_owning(state_frame gate)bs tx msg fence first owns);rewrite Frame;exact Warm).
assert(TxGate:forall a,contained_word tx 72 a \/journal_header s tx a ->memory gate a=memory s a)
by(intros a _;change(memory(state_frame gate)a=memory s a);now rewrite Frame).
exists gate,ended;split;[exact Here|split;[exact TxGate|split;[exact Exit|split;[exact Name|split;[exact FirstGate|split;[exact WarmGate|split;[exact Eval|]]]]]]].
destruct(finished_delegated_buffer gate ended raised rv bs tx msg fence first owns Mg WarmGate Eval)
as[(Normal & Skip)|(end_arm & hp & stop & copied & last & At & Tail & End & Key & (Al & Room & Ptr & Gl & Keep) & New & Back)].
{ left;exact(conj Normal(conj Skip(conj Gate Catalog))). }
right.
pose proof New as(h & old & fresh & warm & Ptr0 & Aa & Hi & _).
assert(Top:heap_ptr_at copied stop)by(unfold heap_ptr_at;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
unfold heap_ptr_at in Ptr0;rewrite Top in Ptr0;injection Ptr0 as <-.
pose proof(reached_domain _ _ _ _ At)as Domain.
pose proof(Qz797.reached_byte_order _ _ _ _ At)as Byte.
assert(Keys:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true] ->
FLOOKUP(globals copied)k=FLOOKUP(globals gate)k).
{ intros k In;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(active_catalog_older_frame_before_pair gate copied hp stop bs pl rows n bo arr tx log buf cell directory floor (w2n fence) Mg Gate Catalog
Ptr Top Aa ltac:(lia) Domain Byte (fun a _ H=>Keep a(or_introl H)) Keys)as(Gc & Cc).
assert(FirstCopied:leaf_table_slot copied msg 152 first).
{ destruct FirstGate as [D V];split;[now rewrite Domain|].
unfold gas_cell;rewrite Keep;[exact V|left].
pose proof WarmGate as(h0 & os & fs & ws & H & _ & _ & _ & _ & _ & Fit & End0 & _).
unfold heap_ptr_at in H;rewrite Ptr in H;injection H as <-.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
pose proof(copied_warm_handle gate copied child bs tx msg fence first owns hp stop
Fr WarmGate HandleGate (conj Ptr(conj Gl Keep)))as WarmHandle.
assert(TxCopied:forall a,contained_word tx 72 a \/journal_header gate tx a ->memory copied a=memory gate a).
{ intros a[In|Ha];apply Keep;left.
- pose proof WarmGate as(h0 & os0 & fs0 & ws0 & H0 & _ & _ & _ & TF0 & FM0 & MF0 & FH0 & _).
unfold heap_ptr_at in H0;rewrite Ptr in H0;injection H0 as <-;destruct In;lia.
- destruct(header_above_block gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)a Gate Ha)as(h1 & H1 & _ & Hi1).
unfold heap_ptr_at in H1;rewrite Ptr in H1;injection H1 as <-;exact Hi1. }
exists end_arm,hp,stop,copied,last.
split;[exact At|split;[exact TxCopied|split;[exact Tail|split;[exact End|split;[exact Key|split;[exact Al|split;[exact Room|]]]]]]].
split;[exact New|split;[exact Gc|split;[exact Cc|split;[exact FirstCopied|split;[exact WarmHandle|split;[exact Back|]]]]]].
intro Normal;subst raised.
destruct WarmHandle as(tab & Ev & WarmCell & MsgCell).
rewrite(proj2 FirstCopied)in MsgCell;injection MsgCell as <-.
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
assert(Slot:leaf_table_slot copied child 168 first).
{ split;[exact(scalar_frame_access copied child 168 Mc Fr ltac:(lia) eq_refl)|exact WarmCell]. }
refine(finished_warming_catalog_txh copied last child hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first (add_interval owns hp stop) (fun b len Own=>or_introl(Cover b len Own))
Mc Fr Key Ev Slot FirstCopied New Cc ltac:(pose proof(w2n_lt stop);lia) _ Tail).
exact(allocated_message_query hp stop owns Al Room).
Qed.
End Qz26d8.

Module Qz26d9.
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
Import Qzd6b Qzd68.
Inductive message_table_owner:=block_fields|transaction_fields|warm_fields.
Import Qzded Qz67b Qzd77 Qzc30 Qzd65 Qz9fd Qz889.
(* P5 head seed: owned message record sets keep the headers of the other transaction-row tables. *)
Theorem owned_message_record_set_peer {F}(s t:state 64 F)bs tx msg fence first (owns:word 64->N->Prop) o row tab key value ret:
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
message_tables_owning s bs tx msg fence first owns ->List.In row(owner_rows o) ->
gas_cell s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->message_tables_owning t bs tx msg fence first owns /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(forall row' tab' x,List.In row' tx_rows ->gas_cell s tx(record_offset row')=Word tab' ->tab'<>tab ->contained_word tab' 88 x ->memory t x=memory s x).
Proof.
intros BsR TxR MsgR (hp & old & fresh & warm & H & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Group & Unique & Bounds)
Member Slot M T K V Fit Query Run.
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post /\represents_block_row s (owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(row_binding_member _ _ _ _ _ Block Member)as(pre & item & post & -> & Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Tx Member)as(pre & item & post & -> & Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite <-app_assoc;reflexivity|exact Binding].
- destruct(row_binding_member _ _ _ _ _ Warm Member)as(pre & item & post & -> & Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite <-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre & item & post & ListEq & ((_ & Field) & Size & Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(Arg:has_word s(strlit "t")(table_address item))by(congruence).
destruct(set_group_member s t hp owns pre item post key value ret Group Unique Bounds
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b & len & O & C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit) H Al Limit M Arg K V Run)as(stop & a & P & Align & Span & Kept & Keep).
assert(W:forall b len x,owns b len ->contained_word b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
assert(Peer:forall row' tab' x,List.In row' tx_rows ->gas_cell s tx(record_offset row')=Word tab' ->tab'<>tab ->contained_word tab' 88 x ->memory t x=memory s x).
{ intros row' tab' x InR G' Ne Cx.
destruct(row_binding_member s tx tx_rows fresh row' Tx InR)as(xs & q & ys & Eq & ((_ & Gq) & _)).
change(gas_cell s tx(record_offset row')=Word(table_address q))in Gq;rewrite G' in Gq;injection Gq as Tq.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply List.in_elt).
rewrite ListEq in Iq.
assert(Iq':List.In q(pre++post)).
{ apply in_app_or in Iq as[A|[B|B]];[apply in_or_app;left;exact A| |apply in_or_app;right;exact B].
exfalso;subst q;apply Ne;rewrite Tq;exact(eq_sym Addr). }
apply(Keep(table_address q)88 x);[right;exists q;split;[exact Iq'|left;split;reflexivity]|now rewrite<-Tq]. }
split;[|exact(conj W Peer)].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(set_frames_withdrawal_globals s t ret(proj1 M) Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold withdrawal_globals;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:table_bindings_frame s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[exact BsR|exact C]]. }
assert(Tframe:table_bindings_frame s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[exact TxR|exact C]]. }
assert(Mframe:table_bindings_frame s t msg 176).
{ split;[exact Dom|intros c [L E];apply(W fence (w2n first-w2n fence)c);[exact MsgR|split;lia]]. }
pose proof(replaced_binding_list pre item post a)as Same;rewrite <-ListEq in Same.
destruct(split_bound_lists (old++fresh)warm _ Same)as(both & warm' & NewList & BothSame & WarmSame).
destruct(split_bound_lists old fresh _ BothSame)as(old' & fresh' & MidList & OldSame & TxSame).
exists stop,old',fresh',warm';split;[exact P|split;[exact Align|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|split;[exact Bt|split;[exact Tt|]]]]]]]]]].
split.
- refine(same_field_bindings t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
- split.
+ refine(same_field_bindings t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* refine(same_field_bindings t msg _ warm _ warm' WarmSame).
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|exact Mframe|exact Warm].
intros r [<-|[<-|[]]];vm_compute;discriminate.
* rewrite <-MidList,<-NewList;split;[exact Kept|split;[rewrite map_app in Unique|-*;exact Unique|]].
intros b len O;specialize(Bounds b len O);lia.
Qed.
End Qz26d9.

Module Qz26da.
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

Import Qz1561 Qz26d9 Qz1935 Qz1934 Qzded Qz67b Qzd6a Qzc30 Qz889 Qz6b5.
(* P5 head seed: owned record sets on a block row or on ts+8/ts+40 keep the journal-target headers. *)
Lemma block_row_tx_apart {F}(s:state 64 F)bs pl rows n bo arr tx log builder row j a b:
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->List.In row(block_rows++[account_index_table]) ->
List.In j[16;32;48;64;24;56] ->gas_cell s bs(record_offset row)=Word a ->gas_cell s tx j=Word b ->a<>b.
Proof.
intros(hp & old & fresh & _ & _ & _ & _ & _ & _ & _ & Bl & Tx & Unique & _)Ir Ij Ga Gb Eq;subst b.
destruct(row_binding_member s bs _ old row Bl Ir)as(xs & q & ys & Eq1 & ((_ & Gq) & _)).
destruct(journal_row j Ij)as(r & Itx & Or).
destruct(row_binding_member s tx tx_rows fresh r Tx Itx)as(xs' & q' & ys' & Eq2 & ((_ & Gq') & _)).
change(gas_cell s bs(record_offset row)=Word(table_address q))in Gq.
change(gas_cell s tx(record_offset r)=Word(table_address q'))in Gq';rewrite Or in Gq'.
rewrite Ga in Gq;rewrite Gb in Gq';injection Gq as Hq;injection Gq' as Hq'.
rewrite map_app in Unique;apply(nodup_app_disjoint _ _ a Unique).
- rewrite Hq,Eq1;apply in_map;apply List.in_elt.
- rewrite Hq',Eq2;apply in_map;apply List.in_elt.
Qed.
Theorem owned_catalog_message_record_set_headers {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
msg fence first (owns:word 64->N->Prop) (block:bool) row tab key value ret ceiling:
let builder:=BuilderKeyBuffer buf in
let base:=message_table_regions bs pl rows n bo arr tx log builder fence first in
(forall b len,base b len ->owns b len) ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
List.In row(if block then block_rows++[account_index_table] else tx_rows) ->
gas_cell s(if block then bs else tx)(record_offset row)=Word tab ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")key ->has_word s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,query_words key(record_key_size row)a ->exists b len,owns b len /\contained_word b len a) ->
(block=false ->List.In(record_offset row)[8;40]) ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before t bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros builder base Cover Warm Catalog Cell Buf Key Member Slot M T K V Fit Query Mark Run.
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
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a)).
{ destruct block.
- destruct(owned_message_record_set_peer s t bs tx msg fence first owns block_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run)as(T1 & W1 & P1).
split;[exact T1|split;[exact W1|]].
intros a(j & tb & Ij & Gj & Ca);destruct(journal_row j Ij)as(r' & Ir & Or).
apply(P1 r' tb a Ir);[rewrite Or;exact Gj| |exact Ca].
intro E;subst tb;exact(block_row_tx_apart s bs pl rows n bo arr tx log builder row j _ _ Active Member Ij Slot Gj eq_refl).
- destruct(owned_message_record_set_peer s t bs tx msg fence first owns transaction_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run)as(T1 & W1 & P1).
split;[exact T1|split;[exact W1|]].
intros a(j & tb & Ij & Gj & Ca);destruct(journal_row j Ij)as(r' & Ir & Or).
apply(P1 r' tb a Ir);[rewrite Or;exact Gj| |exact Ca].
intro E;subst tb;exact(tx_slot_tables_apart s bs pl rows n bo arr tx log builder(record_offset row)j _ _ Active(Mark eq_refl)Ij Slot Gj eq_refl). }
destruct(Updated)as(Tables & Words & Hd).
split;[exact Tables|].
refine(conj _(conj Words Hd)).
exact(proj1(withdrawal_catalog_owned_record_set_before s t bs pl rows n bo arr tx log buf cell directory floor
block row tab key value ret owns ceiling Active Catalog Cell Buf Key Member Slot M T K V Fit
ltac:(intros h os fs Bl Tr G a Q;destruct(Query a Q)as(b & len & R & Wd);exists b,len;exact(conj(or_intror(or_introl R))Wd))
Extent Apart Run)).
Qed.
End Qz26da.

Module Qz26db.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz1561 Qz154e Qzd62 Qz1551 Qzd6b Qzd77 Qz9fd Qz993 Qz994 Qzd66 Qzd64 Qzd63 Qz889 Qzc30 Qz6b0 Qz6b5 Qz9ec Qzdb Qz1 Qz50 Qz183 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz162 Qz66d Qz67b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1562.
Import Qz15a1 Qz26da Qz1935.
Section CatalogMessageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.

Local Abbreviation CBefore := (catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns).
(* P5 head seed: the owned read marks keep the journal-target headers. *)
Theorem owned_catalog_mark_transaction_headers ceiling(s t:state 64 F) addr:
mapped s ->CBefore ceiling s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
evaluate(mark_read_call 8 "addr",s)=(None,t) ->CBefore ceiling t /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros M C (Fit & Query) Addr Run.
pose proof C as(Tables & Catalog).
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(row_binding_member s tx tx_rows fresh row Tx In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_mark_read s t 8 "addr" tx (table_address item) addr (proj1 M) Ts Slot Addr Run)
as(ent & fin & ret & T & K & V & En & Body & Exit).
pose proof(catalog_message_before_at_frame bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ent En C)as(Te & Ce).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent tx 8=Word(table_address item))
by(change(gas_cell(state_frame ent)tx 8=Word(table_address item));rewrite En;exact(proj2 Slot)).
destruct(owned_catalog_message_record_set_headers ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns false
row (table_address item) addr (n2w 1) ret ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query (fun _=>or_introl eq_refl) Body)
as(Warm & Final & Words & Hd).
split.
2:{ split;[intros b len a Owned Cell;change(memory(state_frame t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Words b len a Owned Cell);change(memory(state_frame ent)a=memory s a);now rewrite En|].
intros a Ha;assert(Ha':journal_header ent tx a)by(change(journal_header(state_frame ent)tx a);rewrite En;exact Ha).
change(memory(state_frame t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Hd a Ha');change(memory(state_frame ent)a=memory s a);now rewrite En. }
exact(catalog_message_before_at_frame bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling fin t Exit(conj Warm Final)).
Qed.

Theorem owned_catalog_mark_block_headers ceiling(s t:state 64 F) addr ret:
mapped s ->CBefore ceiling s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->CBefore ceiling t /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros M C (Fit & Query) Addr Run.
pose proof C as(Tables & Catalog).
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(In:List.In account_index_table(block_rows++[account_index_table]))by(apply in_or_app;right;left;reflexivity).
destruct(row_binding_member s bs _ old account_index_table Block In)as(pre & item & post & _ & (Slot & _)).
destruct(returning_block_mark s t bs (table_address item) ret (proj1 M) Bs Slot Run)
as(ent & fin & val & key & En & Exit & Bind & T & K & V & Body).
unfold has_word in Bind,Addr;rewrite Addr in Bind;injection Bind as <-.
pose proof(catalog_message_before_at_frame bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ent En C)as(Te & Ce).
assert(Me:mapped ent)by(change(mapped(state_frame ent));rewrite En;exact M).
assert(SlotE:gas_cell ent bs 72=Word(table_address item))
by(change(gas_cell(state_frame ent)bs 72=Word(table_address item));rewrite En;exact(proj2 Slot)).
destruct(owned_catalog_message_record_set_headers ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns true
account_index_table (table_address item) addr (n2w 1) val ceiling Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query (fun E=>False_ind _(Bool.diff_true_false E)) Body)
as(Warm & Final & Words & Hd).
split.
2:{ split;[intros b len a Owned Cell;change(memory(state_frame t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Words b len a Owned Cell);change(memory(state_frame ent)a=memory s a);now rewrite En|].
intros a Ha;assert(Ha':journal_header ent tx a)by(change(journal_header(state_frame ent)tx a);rewrite En;exact Ha).
change(memory(state_frame t)a=memory s a);rewrite Exit;change(memory fin a=memory s a);rewrite(Hd a Ha');change(memory(state_frame ent)a=memory s a);now rewrite En. }
exact(catalog_message_before_at_frame bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling fin t Exit(conj Warm Final)).
Qed.
End CatalogMessageMarks.
End Qz26db.

Module Qz26dc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qz1562 Qzd6b Qzd62 Qz993 Qz9ec Qzde5 Qz9b7 Qzcfa Qz2a0 Qz9ff Qz50 Qz7 Qz5 Qz3 Qz19d Qz7e Qz1 Qz17 Qz1d Qz2ff Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation opt:=(function_body guestFn_get_account_optional).

Import Qz1577 Qz15a1 Qz67b Qz26db Qz1935 Qz194a Qz15a2.
Section OwnedAccountLookup.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(block_key_address bs)+52<=w2n tx.
Local Abbreviation CBefore := (catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns).
(* P5 head seed: the owned optional account lookup keeps the tx record and the journal-target headers. *)
Theorem owned_optional_catalog_headers ceiling (s t:state 64 F) addr rv:
mapped s ->CBefore ceiling s ->query_owned owns addr ->has_word s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->CBefore ceiling en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->
CBefore ceiling last /\forall a,contained_word tx 72 a \/ journal_header en tx a ->memory last a=memory en a) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->
CBefore ceiling t /\forall a,contained_word tx 72 a \/ journal_header s tx a ->memory t a=memory s a.
Proof.
intros M Cat Q Addr Witness Run.
pose proof Cat as((hp & old & fresh & warm & _ & _ & Lim & _ & TF & FM & MF & FH & _) & _).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(TxOwned:owns tx 72)by(apply Cover;left;right;auto).
set(P:=fun u:state 64 F=>forall a,contained_word tx 72 a \/ journal_header s tx a ->memory u a=memory s a).
assert(Lift:forall u a,P u ->journal_header s tx a ->journal_header u tx a)
by(intros u a Pu Ha;exact(header_slot_kept u s tx a Fit(fun b B=>Pu b(or_introl B))Ha)).
refine(owned_catalog_optional_observer owns (fun u=>CBefore ceiling u /\ P u)
_ _ _ s t addr rv M (conj Cat(fun _ _=>eq_refl)) Q Addr _ Run).
- intros u v Frame [Cu Pu];split;[exact(catalog_message_before_at_frame bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling u v Frame Cu)|].
intros a A;change(memory(state_frame v)a=memory s a);rewrite Frame;exact(Pu a A).
- intros u v key Mu [Cu Pu] Query Key Mark.
destruct(owned_catalog_mark_transaction_headers bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling u v key Mu Cu Query Key Mark)as(Cv & Keep & Hd).
split;[exact Cv|intros a[In|Ha];[exact(eq_trans(Keep tx 72 a TxOwned In)(Pu a(or_introl In)))|exact(eq_trans(Hd a(Lift u a Pu Ha))(Pu a(or_intror Ha)))]].
- intros u v key r Mu [Cu Pu] Query Key Mark.
destruct(owned_catalog_mark_block_headers bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling u v key r Mu Cu Query Key Mark)as(Cv & Keep & Hd).
split;[exact Cv|intros a[In|Ha];[exact(eq_trans(Keep tx 72 a TxOwned In)(Pu a(or_introl In)))|exact(eq_trans(Hd a(Lift u a Pu Ha))(Pu a(or_intror Ha)))]].
- intros u v r Here [Cu Pu] End Time;destruct(Witness u v r Here Cu End Time)as(Cv & Keep).
split;[exact Cv|intros a[In|Ha];[exact(eq_trans(Keep a(or_introl In))(Pu a(or_introl In)))|exact(eq_trans(Keep a(or_intror(Lift u a Pu Ha)))(Pu a(or_intror Ha)))]].
Qed.
End OwnedAccountLookup.
End Qz26dc.

Module Qz26dd.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz157a Qz157c Qz1551 Qzea8 Qzdfe Qzeb8 Qz4c6.
Import Qz15a4 Qz1134 Qz156a Qz147d Qz6b7.
Import Qz1579 Qz1557 Qzae9 Qzc2c Qz1471 Qz437 Qzde8 Qzde9 Qz60 Qza12.
Import Qz15a3.
Import Qz1562 Qz1577 Qz1578 Qzd6b Qzeb7 Qze90 Qz154e Qz1543 Qz1545 Qz14e9 Qz14e7 Qz14be Qzd6a Qz151c Qz14f2 Qz9ec Qz9b7 Qz146f Qz29d Qz22 Qz436 Qz9e3 Qz60f Qz2a0 Qz19d Qz2ff Qz1a3.
Import Qzcdb Qz15a2 Qz1595 Qzd0d Qzd19 Qz31c Qzd63 Qzd64 Qz7.
Import Qzd62.
Import Qz5 Qz3 Qz7e Qz1d Qz17 Qz993 Qz6af Qz6b0 Qz681 Qz52c Qz162 Qz4b Qz50 Qz183 Qz1 Qz67b Qz67d Qz46 Qzdb.
Import Qz655 Qz5c5 Qz525 Qz67a Qz5ce Qz64b Qz649 Qz5c4.
Import Qz17c Qz161 Qz972 Qz973 Qz4c Qz5c9 Qz5cd Qz5c7 Qz186 Qz562.
Import lemmas.
Import Qz684 Qz2a0 Qz3a7 Qz63 Qz163 Qz5c7.
Import Qz994 Qz67d Qz66d Qz2f5 Qz974.
Import Parameters.
Import alignment.
Import Qz4d2 Qz4be Qz9b6 Qz9b7 Qz9b8 Qz4d1 Qz889.
Import Qz9c3 Qz67a.
Import Qz159 Qz1a2 Qzcfd Qzae8 Qz464 Qz51 Qz19d Qz2ff Qz17e Qzae6 Qz4d0 Qz196 Qza12.
Import Qzcfe Qz9f2 Qza4.
Import Qzd0a Qzd04.
Import Qze6d Qzb06.
Import Qze6e.
Import Qzde7 Qze6f Qzd6a Qz9ec.
Import Qze70.
Import Qz26d2 Qz26dc Qz1945 Qzdf9 Qz46 Qz67b Qz1944 Qz194a Qz1935 Qz1936 Qz162.
Import Qz15a5 Qz15a4 Qz15a3 Qz1134 Qzd64 Qzd63.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation sys_body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
Local Abbreviation code_body:=(function_body guestFn_get_code).
Local Abbreviation getcode:=(function_body guestFn_get_code).
Local Abbreviation opt:=(function_body guestFn_get_account_optional).
(* P5 head seed: the owned lookups keep the tx record and the journal-target headers. *)
Theorem system_owned_optional_headers input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out opt s ->
reached Qz1d.entry_call start sys_body sys ->reached sys_body sys opt s ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t /\
forall a,contained_word tx 72 a \/journal_header s tx a ->memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
refine(owned_optional_catalog_headers bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit ceiling
s t addr rv (path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Out Site)) St Query A _ Run).
intros en last v Here (Warm & Catalog) End Ct.
pose proof(message_group_block_rows en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(output_nibble_order input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner & nib & B & Nib & Above).
pose proof Group as(h & old & fresh & H & Al & Size & _ & _ & Bs & _);rewrite Bs in B;injection B as <-.
assert(Ct':lower<=clock last)by(lia).
split.
2:{ pose proof(reached_trans _ _ _ _ _ _ Path Here)as AtW.
assert(Tsys:lower<=clock sys)by(pose proof(path_clock_bound _ _ _ _ AtW);pose proof(evaluate_clock _ _ _ _ End);lia).
pose proof(message_group_block_rows en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as GroupA.
intros a[In|Ha].
- exact(witness_keeps_tx input ctxt s0 k out en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v D Out
(reached_trans _ _ _ _ _ _ Site Here)GroupA Front U P End Ct' a In).
- exact(witness_keeps_headers input ctxt s0 k out en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v D Out
(reached_trans _ _ _ _ _ _ Site Here)GroupA Front U P End Ct' a Ha). }
split.
- exact(owned_message_witness_return input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)
msg fence first owns Cover v D Sys (reached_trans _ _ _ _ _ _ Path Here) U P Warm Front End Ct').
- exact(returning_catalog_witness_before input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor
ceiling nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.

Theorem system_owned_account_headers input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out sys_body sys ->
reached sys_body sys (function_body guestFn_get_account)s ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t /\
forall a,contained_word tx 72 a \/journal_header s tx a ->memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@catalog_message_before_at_frame HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
rewrite get_account_shape in Run,Site.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Site Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(Zw:Catalog z /\forall a,contained_word tx 72 a \/journal_header s tx a ->memory z a=memory s a).
{ apply(system_owned_optional_headers input ctxt s0 k out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
Cover CellFit BufFit KeyFit D Out (reached_trans _ _ _ _ _ _ Sys Here) SysRoot Here (AtFrame s en eq_refl W)
CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct Zw as(Z & Saved).
pose proof(AtFrame z b eq_refl Z)as B.
destruct(returning_sequence (If empty_sender_test empty_sender_call Skip) _ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(direct_return_frame _ _ _ _ End))as Result.
assert(Lift:Catalog mid /\(forall a,contained_word tx 72 a \/journal_header s tx a ->memory mid a=memory b a) ->Catalog t /\forall a,contained_word tx 72 a \/journal_header s tx a ->memory t a=memory s a).
{ intros [Cm Keep];split;[exact(AtFrame mid t Result Cm)|].
intros a Sa;change(memory(state_frame t)a=memory s a);rewrite Result;change(memory mid a=memory s a);rewrite(Keep a Sa);exact(Saved a Sa). }
apply Lift.
destruct(if_or_skip _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj B(fun _ _=>eq_refl))].
assert(E:reached sys_body sys empty_sender_call b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ empty_sender_call Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(message_group_block_rows b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp & old & fresh & Ptr & Align & Hi & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M (declaration_base _ _ _ D)
(reached_trans _ _ _ _ _ _ SysRoot E) Ptr Align Hi ltac:(lia) Call)
as(top & [Hp Top AlignStop Span Bg Tg Dom Byte Keep] & Keys).
split.
2:{ assert(FitB:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
intros a[In|Ha];apply Keep;[destruct In;lia|].
destruct(header_above_block b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)a Group
(header_slot_kept b s tx a FitB(fun c C0=>Saved c(or_introl C0))Ha))as(h1 & H1 & _ & Hi1).
unfold Qz162.heap_ptr_at in Ptr,H1;rewrite Ptr in H1;injection H1 as <-;exact Hi1. }
split.
- exact(owned_message_tables_frame b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(active_catalog_older_frame_before b mid hp top bs pl rows count bo arr tx log buf cell directory floor ceiling
Mb Group (proj2 B) Hp Top AlignStop Span Dom Byte (fun a _ H=>Keep a H) Keys)).
Qed.

Theorem active_code_headers {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret:
let buf:=block_key_address bs in mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall a,journal_header s tx a ->memory t a=memory s a.
Proof.
intros buf M G Buf Lo Floor Run a Ha.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(reached_read_prefix _ (arithmetic_reader_sound 8) _ _ _ (proj1 get_code_read_prefix) s t ret (proj1 M) Run)
as[Data|(en & last & At & Body & Before & Final)].
- exact(f_equal(fun pair=>fst pair a) Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(active_same_data s en bs pl rows n bo arr tx log builder G Before De Be)as Ge0.
rewrite(proj1 code_insert_suffix)in Body.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(shaped_one val (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP guest_table(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(function_body guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(storage_key_result entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt tx);lia) Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(storage_key_range entry z buf (ValWord key)(proj1 Me) Sk ltac:(pose proof(w2n_lt tx);lia) Make)as(Gz & Around);
pose proof(active_storage_key_frame entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz (proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make)))) Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(returning_sequence (mark_read_call 40 "k") _ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Make Me).
assert(Key:has_word u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply bind_same).
destruct(mark_active_code_key_headers u mid bs pl rows n bo arr tx log builder Mu Gz0 ltac:(change(w2n buf+64<=dimword 64);pose proof(w2n_lt tx);lia) Key Write)as(Gm & Keep & Hd).
pose proof(mapped_preserved _ _ _ _ Write Mu)as Mm;pose proof(mapped_preserved _ _ _ _ Run M)as Mt.
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 8) after_code_insert (proj2 code_insert_suffix) _ _ _ (proj1 Mm) Last)as LastData.
assert(All:memory_globals t=memory_globals mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
destruct Ha as(j & tb & Ij & Gj & Ca).
destruct(journal_header_layout s bs pl rows n bo arr tx log builder j tb G Ij Gj)as(hp1 & _ & Lo1 & Hi1 & Ap1).
pose proof(Ap1 _ _(active_key_region bs pl rows n bo arr tx log builder))as Sep;unfold segment_apart in Sep.
pose proof G as(hg & og & fg & Hg & _ & _ & _ & TxG & _).
assert(Ij':j<=64)by(cbn[List.In]in Ij;lia).
assert(MemS:forall x,(w2n x+8<=w2n buf \/ w2n buf+52<=w2n x) ->memory z x=memory s x).
{ intros x X;rewrite(Around x X);exact(f_equal(fun pair=>fst pair x)Before). }
assert(Gju:gas_cell u tx j=Word tb).
{ unfold gas_cell in *;change(memory z(tx+n2w j)%w=Word tb);rewrite MemS;[exact Gj|right;rewrite frame_slot_offset by(pose proof(w2n_lt hg);lia);unfold buf in *;lia]. }
rewrite Mem,(Hd a(ex_intro _ j(ex_intro _ tb(conj Ij(conj Gju Ca))))).
change(memory z a=memory s a);apply MemS;unfold buf in *;destruct Ca,Sep;[right|left];lia.
Qed.

Theorem system_owned_ext_code_headers input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,message_table_regions bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out sys_body sys ->
reached sys_body sys dispatch_body dispatch ->reached dispatch_body dispatch ext s ->
lower<=clock(snd(evaluate(sys_body,sys))) ->
catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->
query_owned owns addr ->has_word s(strlit "addr")addr ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->forall a,contained_word tx 72 a \/journal_header s tx a ->memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(reached_trans _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=catalog_message_before bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in *.
pose proof(@catalog_message_before_at_frame HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo (reached_trans _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Entry Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(MidWord:Catalog mid /\forall a,contained_word tx 72 a \/journal_header s tx a ->memory mid a=memory s a).
{ apply(system_owned_account_headers input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
Cover CellFit BufFit ltac:(lia) D Out Sys Account (AtFrame s account_entry eq_refl C)
Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct MidWord as(Mid & Saved).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP guest_table(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(code_body,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo (reached_trans _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm & Cc).
pose proof(message_group_block_rows code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(reached_trans _ _ _ _ _ _ Sys CodeSite)as Full.
destruct(output_storage_key_binding input ctxt s0 k out _ code_entry D Out Full)as(owner & Bs & Sk).
pose proof Active as(hp & os & fs & Ptr & A1 & Max & BsEnd & TxEnd & B & _).
rewrite B in Bs;injection Bs as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out _ code_entry _ _ D Out Full B Sk)as KeyLow.
pose proof(eq_trans Exit(eq_trans Exit'(direct_return_frame _ _ _ _ Ret)))as Result.
assert(FitC:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(BkLo:w2n bs+80<=w2n(block_key_address bs))by lia.
assert(BkHi:w2n(block_key_address bs)+64<=w2n tx)by lia.
intros a0 Sa;change(memory(state_frame t)a0=memory s a0);rewrite Result;change(memory post a0=memory s a0).
assert(Kc:memory post a0=memory code_entry a0).
{ destruct Sa as[In|Ha].
- assert(Ap0:w2n a0+8<=w2n(block_key_address bs) \/ w2n(block_key_address bs)+52<=w2n a0)by(right;destruct In;lia).
exact(active_code_region_operand_tx code_entry post bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v a0
(path_mapped _ _ _ _ Mo Full)Active Sk BkLo BkHi CodeRun tx 72(or_intror(conj eq_refl eq_refl))In Ap0).
- exact(active_code_headers code_entry post bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v
(path_mapped _ _ _ _ Mo Full)Active Sk BkLo BkHi CodeRun a0(header_slot_kept code_entry s tx a0 FitC(fun c C0=>Saved c(or_introl C0))Ha)). }
rewrite Kc;exact(Saved a0 Sa).
Qed.
End Qz26dd.

Module Qz26de.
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
Import Qz157d Qz1562 Qz1551 Qze95 Qzea1 Qz903 Qze83 Qz5e6 Qzd6b Qzd68 Qzd62 Qzd77 Qz66d Qz9ec Qz4c6 Qzdfe Qz29d Qz22 Qz9ff Qz7e Qz19d Qz2ff Qz5 Qz3 Qz1 Qz17 Qz1d Qz1a3 Qz50 Qz60f Qz2a0 Qz436.
Import Qz1584 Qz1926 Qz192d Qz192e Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0 Qz26c1 Qz26c2 Qz192f Qz1930 Qz26c7 Qz26c8 Qz26c9 Qz26ca Qz26cb Qz26cc Qz26cd Qz250e Qz26c3 Qz197f Qz1982 Qz26c4 Qz26c5 Qz26c6 Qz26ce.
Import words.
Import Qz1583 Qz1584 Qz1585 Qz157e Qze81 Qze9a Qze88 Qze95 Qze83 Qz4ab Qz2e4 Qz4c6 Qze7a Qzd6b Qzd77 Qzd68 Qzd62 Qzdfe Qz9ec Qz29d Qz22 Qz437 Qzdb Qz436 Qz60f Qz2a0 Qz9ff Qz50 Qz2ff Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz1a3 Qz1.
Import Qz1586 Qz1926 Qz192d Qz192e Qz1931 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0 Qz26c1 Qz26c2 Qz192f Qz1930 Qz26c7 Qz26c8 Qz26c9 Qz26ca Qz26cb Qz26cc Qz26cd Qz26ce Qz26cf Qz250e Qz26c3 Qz197f Qz1982 Qz26c4 Qz26c5 Qz26c6 Qz26d0.
Import Qz26d4 Qz26dd Qz1935 Qz26d2 Qz67b Qze5 Qz16df Qz46 Qz26d3 Qz1562 Qz4b Qz1551 Qz1932 Qzd64 Qzd63 Qzebe Qze9e Qze9c.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
(* P5 head seed: the delegated code lookup keeps the tx record and the journal-target headers. *)
Theorem delegated_code_txh input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out body sys ->
reached body sys dispatch_body dispatch ->reached dispatch_body dispatch after_warming warmed ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->lower<=clock fin ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
let owns:=add_interval base key stop in
catalog_message_before_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ->
has_word warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->
evaluate(after_warming,warmed)=(None,fin) ->
exists post last,reached after_warming warmed delegated_result_tail post /\
evaluate(delegated_result_tail,post)=(None,last) /\state_frame fin=state_frame last /\clock fin=clock last /\
catalog_message_before_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)post /\
(forall a,contained_word tx 72 a \/journal_header warmed tx a ->memory post a=memory warmed a).
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mw.
pose proof(reached_root after_warming warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(binding_exit_view _ _ _ _ _ _ _ _ _ Self Run)
as(vs & b & ls & sh & val & ef & last & Args & Look & Entry & Call & Shape & Resume & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Query:query_owned owns key).
{ split;[pose proof(w2n_lt stop);lia|exact(allocated_message_query key stop base Al Room)]. }
assert(Cut:lower<=clock ef).
{ pose proof(reached_return_time _ _ _ _ Entry)as Cl;rewrite Run,Call in Cl;cbn[snd]in Cl;lia. }
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in * end.
pose proof(catalog_message_before_at_frame_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
warmed ex eq_refl Catalog)as Before.
destruct(system_owned_catalog_ext_code_before_pair input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
(fun b len Own=>or_introl(Cover b len Own)) Cell Buf KeyEarly ArrEnd Order D Out Sys Active
(reached_trans _ _ _ _ _ _ At Entry) Time Before Bound Front Query eq_refl U P Call Cut)
as(Done & _).
assert(TxEf:forall a0,contained_word tx 72 a0 \/journal_header warmed tx a0 ->memory ef a0=memory warmed a0).
{ intros a0 In.
change(memory ef a0=memory ex a0).
refine(system_owned_ext_code_headers input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
(fun b len Own=>or_introl(Cover b len Own)) Cell Buf KeyEarly ArrEnd Order D
Out Sys Active(reached_trans _ _ _ _ _ _ At Entry)Time(conj(proj1 Before)(pair_to_base_catalog _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj2 Before)))
Bound Front Query eq_refl U P Call Cut a0 In). }
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
split;[|exact TxEf].
exact(catalog_message_before_at_frame_pair bs pl rows n bo arr tx log buf cell directory msg fence first floor owns (w2n fence)
ef (set_var (strlit "dcode") val (set_locals (locals warmed) ef)) eq_refl Done).
Qed.
End Qz26de.

Module Qz26df.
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
Import Qz157d Qz1562 Qz1551 Qze95 Qzea1 Qz903 Qze83 Qz5e6 Qzd6b Qzd68 Qzd62 Qzd77 Qz66d Qz9ec Qz4c6 Qzdfe Qz29d Qz22 Qz9ff Qz7e Qz19d Qz2ff Qz5 Qz3 Qz1 Qz17 Qz1d Qz1a3 Qz50 Qz60f Qz2a0 Qz436.
Import Qz1584 Qz1926 Qz192d Qz192e Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0 Qz26c1 Qz26c2 Qz192f Qz1930 Qz26c7 Qz26c8 Qz26c9 Qz26ca Qz26cb Qz26cc Qz26cd Qz250e Qz26c3 Qz197f Qz1982 Qz26c4 Qz26c5 Qz26c6 Qz26ce.
Import words.
Import Qz1583 Qz1584 Qz1585 Qz157e Qze81 Qze9a Qze88 Qze95 Qze83 Qz4ab Qz2e4 Qz4c6 Qze7a Qzd6b Qzd77 Qzd68 Qzd62 Qzdfe Qz9ec Qz29d Qz22 Qz437 Qzdb Qz436 Qz60f Qz2a0 Qz9ff Qz50 Qz2ff Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz1a3 Qz1.
Import Qz1586 Qz1926 Qz192d Qz192e Qz1931 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0 Qz26c1 Qz26c2 Qz192f Qz1930 Qz26c7 Qz26c8 Qz26c9 Qz26ca Qz26cb Qz26cc Qz26cd Qz26ce Qz26cf Qz250e Qz26c3 Qz197f Qz1982 Qz26c4 Qz26c5 Qz26c6 Qz26d0.
Import Qz26de Qz26d8 Qz194b Qz1937 Qz26d4 Qz26dd Qz1935 Qz26d2 Qz67b Qze5 Qz16df Qz46 Qz26d3 Qz1562 Qz4b Qz1551 Qz1932 Qzd64 Qzd63 Qzebe Qze9e Qze9c.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(function_body guestFn_ext_code_of).
(* P5 head seed: the normal system dispatch keeps the tx record and the journal-target headers. *)
Theorem normal_dispatch_txh input ctxt s0 k out sys dispatch ended post resumed lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(block_key_address bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n bs<=floor ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out body sys ->
reached body sys dispatch_body dispatch ->reached dispatch_body dispatch after_dispatch_recipient_code post ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(body,sys))) ->lower<=clock ended ->
frame_record child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->
gas_cell dispatch child 112=Word msg ->
evaluate(dispatch_body,dispatch)=(Some(panSem.Return rv),ended) ->state_frame ended=state_frame resumed ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
dispatch_copy_txh post resumed false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base ->
message_tables_owning ended bs tx msg fence first base /\
withdrawal_catalog_before_pair ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
txh_keep post ended tx.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Copy.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct Copy as(gate & last & Gate & TxGate & Exit & Name & First & WarmGate & Guard & Cases).
pose proof(reached_trans _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(reached_return_time _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(Observe:forall s,reached dispatch_body dispatch after_delegation_test s ->
message_tables_owning s bs tx msg fence first base ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(after_delegation_test,s)=(Some(panSem.Return rv),last) ->
message_tables_owning ended bs tx msg fence first base /\
withdrawal_catalog_before_pair ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
txh_keep s ended tx).
{ intros s At Tables Catalog Final.
destruct(final_dispatch_catalog_before_pair dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base
CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime)
as(After & Before).
pose proof(eq_trans Return Exit)as Frame.
split;[|split].
- change(message_tables_owning(state_frame ended)bs tx msg fence first base);now rewrite Frame.
- exact(withdrawal_catalog_before_same_frame_pair last ended bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame Before).
- intros a H0;change(memory(state_frame ended)a=memory s a);rewrite Frame;change(memory last a=memory s a).
assert(LN:w2n a<scratchStart /\a<>(msg+n2w 112)%w /\a<>(msg+n2w 120)%w).
{ destruct H0 as[In|Ha].
- destruct(tx_below_msg s bs tx msg fence first base a 112 Tables In ltac:(lia))as(Low & N1).
destruct(tx_below_msg s bs tx msg fence first base a 120 Tables In ltac:(lia))as(_ & N2);auto.
- destruct(header_msg_layout s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase Tables Ha)as(Sc & Nm).
split;[lia|split;apply Nm;lia]. }
destruct LN as(Low & N1 & N2).
exact(final_dispatch_heap_word start dispatch s last lower child msg rv a M Base U P Dispatch Ev Cells Fr Link At Low N1 N2 Final LastTime). }
pose proof WarmGate as(hG & oG & fG & wG & _ & _ & _ & _ & TFG & FMG & MFG & _).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
destruct Cases as[(_ & (At & Eval) & Group & Catalog)|
(end_arm & key & stop & copied & result & Copied & TxCopied & CopyRun & ArmFrame & Key & Al & Room & WarmCopy & Group & Catalog &
Message & Handle & (AfterArm & Eval) & Warm)].
- destruct(Observe gate (reached_trans _ _ _ _ _ _ AtGate At) WarmGate Catalog Eval)as(T1 & C1 & K1).
exact(conj T1(conj C1(txh_trans post gate ended tx Fit TxGate K1))).
- destruct(Warm eq_refl)as(warmed & fin & Warmed & WarmRun & FinFrame & Address & WarmTables & Before & TxWarm).
pose proof(reached_trans _ _ _ _ _ _ AtGate(reached_trans _ _ _ _ _ _ Copied Warmed))as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(reached_return_time _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(delegated_code_txh input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys
Active AtWarm U P SysTime FinTime CoverBase (conj WarmTables Before) Address Al Room WarmRun)
as(done_ & tail & At & Tail & TailFrame & _ & (Tables & Code) & TxDone).
pose proof(reached_trans _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=add_interval base key stop)in *.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(delegated_result_catalog_before_pair dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
(fun b len Own=>or_introl(CoverBase b len Own)) Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail)as(AfterTables & AfterCatalog).
pose proof(eq_trans ArmFrame(eq_trans FinFrame TailFrame))as Frame.
assert(TxTail:txh_keep done_ tail tx).
{ intros a H0.
pose proof(narrow_message_tables done_ bs tx msg fence first owns base Cover Tables)as TD.
refine(delegated_result_away dispatch child msg a (memory done_ a) Md Ev Cells Link _ _ done_ _ tail AtTail eq_refl Tail Logic.I).
- intros i Hi;assert(Hle:i+8<=176)by(destruct Hi as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct H0 as[In|Ha];[exact(proj2(tx_below_msg done_ bs tx msg fence first base a i TD In ltac:(lia)))|].
exact(proj2(header_msg_layout done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase TD Ha)i Hle).
- intros i Hi;assert(Hle:i<=280)by lia.
destruct H0 as[In|Ha];[exact(tx_below_child done_ bs tx msg fence first base child a i TD Fr In Hle)|].
exact(header_child_apart done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a child CoverBase TD Ha Fr i Hle). }
destruct(Observe end_arm (reached_trans _ _ _ _ _ _ AtGate AfterArm)) as(T1 & C1 & K1);[| |exact Eval|].
+ change(message_tables_owning(state_frame end_arm)bs tx msg fence first base);rewrite Frame.
exact(narrow_message_tables tail bs tx msg fence first owns base Cover AfterTables).
+ exact(withdrawal_catalog_before_same_frame_pair tail end_arm bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame AfterCatalog).
+ split;[exact T1|split;[exact C1|]].
exact(txh_trans post gate ended tx Fit TxGate(txh_trans gate copied ended tx Fit TxCopied(txh_trans copied warmed ended tx Fit TxWarm
(txh_trans warmed done_ ended tx Fit TxDone(txh_trans done_ tail ended tx Fit TxTail(txh_trans tail end_arm ended tx Fit(txh_frame tail end_arm tx Frame)K1)))))).
Qed.
End Qz26df.

Module Qz26e0.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Qz1583 Qze9b Qze9c Qz5e6 Qz1551 Qz1557 Qzd6b Qzd6a Qzd62 Qzd77 Qzeb7 Qz162 Qz4b Qz1d Qz2ff Qz17 Qz5 Qz3 Qz19d Qz7e Qz51 Qz50 Qz1a3.
Import Qz1588 Qz1926 Qz192d Qz192e Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0 Qz26c1 Qz26c2 Qz192f Qz1930 Qz26c7 Qz26c8 Qz26c9 Qz26ca Qz26cb Qz26cc Qz26cd Qz26ce Qz26cf Qz250e Qz26c3 Qz197f Qz1982 Qz26c4 Qz26c5 Qz26c6 Qz26d0.
Import Parameters.
Import Qz158a Qz158b Qz155b Qz1551 Qz1557 Qzd6b Qzd6a Qzd62 Qz13e7 Qz60f Qzd8a Qzf3b Qz38f Qze01 Qz4b Qz162 Qze5 Qz46 Qzd77 Qz2a5 ProtectedGlobal Qz2f5 Qz1 Qz1d Qz17 Qz2ff Qz5 Qz3 Qz19d Qz7e Qz50 Qz1a3.
Import Qz158c Qz1932 Qz197e Qz1980 Qz1981 Qz1982.
Import words alignment.
Import extra.
Import panLang.
Import Ast.
Import SourceSemantics Parameters.
Import Qz157d Qzea1 Qz903 Qz5e6 Qz66d.

Import Qz1583 Qz1584 Qz1585 Qz157e Qze81 Qze9a Qze88 Qze95 Qze83 Qz4ab Qz2e4 Qz4c6 Qze7a Qzd6b Qzd77 Qzd68 Qzd62 Qzdfe Qz9ec Qz29d Qz22 Qz437 Qzdb Qz436 Qz60f Qz2a0 Qz9ff Qz50 Qz2ff Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz1a3 Qz1.
Import Qz1586 Qz1926 Qz192d Qz192e Qz1931 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0 Qz26c1 Qz26c2 Qz192f Qz1930 Qz26c7 Qz26c8 Qz26c9 Qz26ca Qz26cb Qz26cc Qz26cd Qz26ce Qz26cf Qz250e Qz26c3 Qz197f Qz1982 Qz26c4 Qz26c5 Qz26d0.
Import Qz26d2 Qz67b Qze5 Qz16df Qz46 Qz26d3 Qz1562 Qz4b Qz1551 Qz1932 Qzd64 Qzd63 Qzebe Qze9e Qze9c.
Import Qz26d1 Qz26c6 Qz26d4 Qz158b Qz26d8 Qz194b Qz1937 Qz1935.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
(* P5 head seed: the raised delegation and the preparation handler keep the tx record and journal-target headers. *)
Lemma dispatch_copy_txh_forget {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
dispatch_copy_txh s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns ->
dispatch_catalog_after_address_copy_pair s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns.
Proof.
intros(gate & ended & Here & _ & Exit & Name & First & Warm & Guard & Cases).
exists gate,ended;refine(conj Here(conj Exit(conj Name(conj First(conj Warm(conj Guard _)))))).
destruct Cases as[L|(end_arm & key & stop & copied & last & At & _ & Tail & End & Addr & Al & Room & Group & Block & Catalog & Slot & Handle & Back & W)];[left;exact L|right].
exists end_arm,key,stop,copied,last.
refine(conj At(conj Tail(conj End(conj Addr(conj Al(conj Room(conj Group(conj Block(conj Catalog(conj Slot(conj Handle(conj Back _)))))))))))).
intro Normal;destruct(W Normal)as(warmed & fin & R & E & Fr & K & T & C & _).
exists warmed,fin;exact(conj R(conj E(conj Fr(conj K(conj T C))))).
Qed.
Theorem exceptional_delegation_txh {F}(s t:state 64 F)rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->dispatch_copy_txh s t true rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns ->
(message_tables_owning t bs tx msg fence first owns /\ withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\ txh_keep s t tx.
Proof.
intros Cover M Copy.
split;[exact(exceptional_delegation_owned_catalog_pair s t rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns
Cover M(dispatch_copy_txh_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Copy))|].
destruct Copy as(gate & ended & Here & TxGate & Exit & Name & First & Warm & Guard & Cases).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
destruct Cases as[(Bad & _)|(end_arm & key & stop & copied & last & At & TxCopied & Tail & End & Addr & Align & Room & Group & Block & Catalog & _ & _ & Back & _)];[discriminate|].
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
change(evaluate(dispatch_copy_rest,copied)=(Some(Exception(strlit "EvmErr")rv),last))in Tail.
pose proof(raised_delegated_access_data copied last rv (proj1 Mc) Tail)as Data.
pose proof(f_equal fst Data:memory last=memory copied)as Memory.
change(end_arm=ended)in Back;subst end_arm.
pose proof Warm as(hG & oG & fG & wG & _ & _ & _ & _ & TFG & FMG & MFG & _).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
refine(txh_trans s gate t tx Fit TxGate(txh_trans gate copied t tx Fit TxCopied(txh_trans copied last t tx Fit(txh_mem copied last tx Memory)_))).
exact(txh_frame last t tx(eq_trans Exit End)).
Qed.
Theorem matched_handler_txh {F}(start h t:state 64 F) lower child bs pl rows n bo arr tx log buf cell directory floor
msg fence first rv owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz1d.entry_call start(lower+1) ->
saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start prep_handler h ->lower<=clock h ->
frame_record child ->active_child h child ->has_word h(strlit "msg")msg ->snapshot_matches h ->
message_tables_owning h bs tx msg fence first owns ->
withdrawal_catalog_before_pair h bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
evaluate(prep_handler,h)=(Some(panSem.Return rv),t) ->
message_tables_owning t bs tx msg fence first owns /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
txh_keep h t tx.
Proof.
intros Cover M B U P At Time Fr Ev Msg Snap Group Catalog Run.
assert(Reg:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
split.
- exact(matched_handler_tables start h t lower child bs tx msg fence first owns rv
M B U P At Time Fr Ev Msg Snap Reg Group Run).
- destruct(matched_handler_footprint start h t lower child msg rv cleanup_catalog_keys_pair cleanup_checks_catalog_pair
M B U P At Time Fr Ev Msg Snap Run)as(Keys & Words).
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof Group as(hp & old & fresh & warm & Ptr & _ & Hi & _ & _ & _ & MsgTop & FirstEnd & _).
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(now left);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split;[|intros a[In|Ha];[destruct(tx_below_msg h bs tx msg fence first owns a 48 Group In ltac:(lia))as(Lo & Ne);exact(Words a Lo Ne)|]].
2:{ destruct(header_msg_layout h bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns a Cover Group Ha)as(Sc & Nm).
exact(Words a ltac:(lia)(Nm 48 ltac:(lia))). }
refine(catalog_outside_message_frame_pair h t hp bs pl rows n bo arr tx log buf cell directory floor msg fence first owns
Cover Mh Group Catalog Ptr Top Dom Byte (Keys _ ltac:(right;now left)) (Keys _ ltac:(right;right;now left)) (Keys _ ltac:(right;right;right;now left)) _).
intros a Older Away;apply Words.
+ change(w2n hp<=scratchStart)in Hi;lia.
+ intro Eq;subst a;rewrite frame_slot_offset in Away by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qz26e0.

Module Qz26e1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1570 Qz1574 Qz1576 Qz157e Qz14f7 Qz154e Qzd6a Qzd62 Qze77 Qz9e0 Qz4b9 Qz4c6 Qze7a Qzebc Qzec7 Qzec6 Qz1149 Qzdb Qz2e4 Qz4ab Qz5f5 Qz3a5 Qz2a3 Qzdfe Qz29d Qz60f Qz2a0 Qz50 Qz9ff Qz22 Qz1 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz2ff Qz1a3 Qz1586 Qz1587 Qz1588 Qz158c Qzd8a Qz437 Qz1c8 Qz797 Qzd6b Qzd77 Qzd68 Qz1562 Qze9c Qz1583 Qz1551 Qz183 Qze89 Qzebb Qz6de Qz941 Qz46.
Import Qz156d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1575.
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
Import Qz1563 Qzd77 Qzd68 Qz156f Qz1558 Qz14f7 Qz154e Qzd6b Qzd6a Qzd62 Qzd86 Qzdcb Qzdc9 Qze77 Qzdfe Qze75 Qz5f5 Qz4d1 Qz3a5 Qz2a3 Qz4d6 Qz5fa Qz4d0 Qzc2c Qz159 Qz436 Qz29d Qz60f Qz2a0 Qz50 Qz1 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz2ff Qz1a3 Qz22 Qz437 Qzdb Qzde9 Qz46 Qz196 Qz9ff Qz1551 Qz183.
Import Qz156d.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Import Qz15b0 Qz1926 Qz192d Qz192e Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0 Qz26c1 Qz26c2 Qz192f Qz1930 Qz26c7 Qz26c8 Qz26c9 Qz26ca Qz26cb Qz26cc Qz26cd Qz26ce Qz26cf Qz26d0 Qz26d1 Qz250e Qz26c3 Qz197f Qz1982 Qz26c4 Qz26c5 Qz26c6.

(* Pair (account + storage index) version of PreparationCatalogFromProcess. *)

Import Qz67b Qz996 Qz26d4 Qz26d6 Qz26d8 Qz26df Qz26e0 Qz194b Qz1935.
(* P5 head seed: the tx record and the journal-target headers after the fresh call of sys, kept at x. *)
Definition fresh_keep_h {F}(sys x:state 64 F)(tx:word 64):=
forall m,evaluate(Qz996.fresh_tx_call,sys)=(None,m) ->txh_keep m x tx.
End Qz26e1.

Module Qz26e2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz156e Qz156a Qz14f7 Qz154e Qz1557 Qzd6a Qzd62 Qzd6b Qzd67 Qz13e7 Qzdfe Qz147d Qz29d Qz99a Qze68 Qze69 Qze6b Qze6c Qz516 Qz9b6 Qz4d1 Qz4be Qz1c8 Qz797 Qz1d Qz5 Qz3 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz22 Qz2a0 Qz60f Qz1 Qz9ec Qz50 Qz162 Qz437 Qz436 Qz1551 Qz183 Qzdb Qz10f1 Qzce4 Qz4bf Qz1136.
Import Qz156d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz156f Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0.

(* Pair (account + storage index) version of SystemCatalogAtWrapper. *)
Example system_constructor_catalog_globals_keys5:
forallb(fun k=>tail_key_check k 6 path_after_ext system_ext_tail)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz67b Qz996.
(* P5 (A): the tx record is kept from the fresh call to the wrapper entry. *)
End Qz26e2.

Module Qz26e3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz156e Qz156a Qz14f7 Qz154e Qz1557 Qzd6a Qzd62 Qzd6b Qzd67 Qz13e7 Qzdfe Qz147d Qz29d Qz99a Qze68 Qze69 Qze6b Qze6c Qz516 Qz9b6 Qz4d1 Qz4be Qz1c8 Qz797 Qz1d Qz5 Qz3 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz22 Qz2a0 Qz60f Qz1 Qz9ec Qz50 Qz162 Qz437 Qz436 Qz1551 Qz183 Qzdb Qz10f1 Qzce4 Qz4bf Qz1136.
Import Qz156d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz156f Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0.

(* Pair (account + storage index) version of SystemCatalogAtWrapper. *)
Example system_constructor_catalog_globals_keys5:
forallb(fun k=>tail_key_check k 6 path_after_ext system_ext_tail)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz194a Qz1935 Qz162 Qz67b Qz996 Qz26e2.
(* P5 head seed: the tx record and journal-target headers are kept from the fresh call to the wrapper entry. *)
End Qz26e3.

Module Qz26e4.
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
Import Qz1565 Qz156a Qz1567 Qz14f7 Qz154e Qzd6a Qzd62 Qz1113 Qzd05 Qz9b6 Qz996 Qze61 Qzc2c Qz156b Qz156c Qz7 Qz436 Qz29d Qz1d Qz5 Qz3 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz2a0 Qz60f Qz1 Qz9ec Qz50 Qz22 Qz437 Qz147d Qzdfe Qz9b7.
Import Qz156d.
Import Qzebd Qz1763 Qz1766.
Import Qz2f5 Qz99a Qzdb Qz1770 Qz16fc Qz1614 Qz9b5 Qz6b3 Qz6b1 Qz889 Qzd57 Qzd59 Qz99b Qz161 Qz183 Qz6b0 Qz9b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (function_body guestFn_ext_code_of).
Local Abbreviation ext_site := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]system_ext_tail).

Import Qz156e Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940.

(* Pair (account + storage index) version of SystemCatalogAfterExternalCode. *)

Import Qz1943 Qz1949 Qz194a Qz1935 Qz146f Qz67b Qz996 Qzcec Qzd0d Qzd19.
(* P5 head seed (rollback merge): the after-ext-code step keeps the tx record and the journal-target headers from the fresh call. *)
Lemma scan_pair_forget {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
withdrawal_scan_catalog_pair s bs pl rows n bo arr tx log buf cell directory floor ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor.
Proof. intros(hp & sg & rc & zn & A & B & (C & _) & E);exists hp,sg,rc,zn;exact(conj A(conj B(conj C E))). Qed.
Theorem returning_system_catalog_after_ext_code_txh_rollback input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog_pair sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists ready last tx log buf directory floor,
(w2n log+journal_bytes<=w2n tx /\ FLOOKUP(globals ready)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals ready)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
(forall i spec,List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->
exists p,w2n tx+72<=w2n p /\gas_cell ready tx(record_offset spec)=Word p /\ root_known_empty ready p /\leaf_table_slot ready p 24(n2w 0)) /\
FLOOKUP(globals ready)journal_key=Some(ValWord(n2w 0))) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
(forall m,evaluate(Qz996.fresh_tx_call,sys)=(None,m) ->forall a,contained_word tx 72 a \/journal_header m tx a ->memory ready a=memory m a) /\
reached body sys system_ext_tail ready /\
evaluate(system_ext_tail,ready)=(Some(panSem.Return rv),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\
lower<=clock ready /\w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\w2n arr+128<=floor /\
w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
active_block_transaction_tables ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog_pair ready bs pl rows n bo arr tx log buf cell directory floor /\
system_builder_geometry sys bs tx arr buf floor /\
exists target,has_word sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\memory ready target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(returning_transaction_catalog_after_fresh_with_journal_pair start sys fin true lower bo arr pl rows n bs cell rv
M Base U P Cut At Run S CellFit)as(mid & tx & log & buf & directory & floor & JournalName & Mid & Fresh & Rest & Time &
Prior & ArrFloor & Early & Al & BufFit & Group & Catalog & BufferName).
change(evaluate(ext_site,mid)=(Some(panSem.Return rv),fin))in Rest.
change(reached body sys ext_site mid)in Mid.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ At Mid))as Mm.
destruct(returning_ext_target mid fin rv (proj1 Mm) Rest)as(target & Target).
assert(Origin:has_word sys(strlit "target")target).
{ unfold has_word in *;rewrite(discard_call_locals _ _ _ _ Fresh)in Target;exact Target. }
destruct(initialized_system_target_before_block input ctxt s0 k sys target D At Origin)as(owner & Bs & Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in Bs;injection Bs as <-.
destruct(actual_allocated_system_lookup_word start sys target M Base At Origin)
as(prev & nib & Ordered & Nib & Nlo & Sp & _).
assert(Lo:sourceBase<=w2n target)
by(assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);lia).
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ Mid Rest)
as(vs & pc & ls & rt & ev & post & last & Args & Look & Visit & Call & Next & Tail & Frame & Clock).
cbn[extra.OPT_MMAP eval]in Args;unfold has_word in Target;rewrite Target in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext_body,Comb[One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(ent:=st)in * end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(ready:=st)in * end.
assert(Addr:has_word ent(strlit "addr")target)by reflexivity.
assert(PostTime:lower<=clock post).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock post)in Le;lia. }
destruct(output_storage_key_binding input ctxt s0 k out body sys D Out Site)as(owner & B & Sk).
rewrite Stored in B;injection B as <-.
pose proof(initialized_output_storage_order input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as KeyLow.
pose proof Prior as(_ & _ & _ & h & dir & parts & records & zones & keybuf & top & _ & _ & _ & _ & _ & KeyEarly & _).
assert(TargetLow:88<=w2n target)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
assert(FreshWord:memory mid target=memory sys target).
{ assert(FreshSite:reached Qz1d.entry_call start Qz996.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached Qz1d.entry_call start(transaction_with_catalog true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot.
eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Fresh)as Earlier.
apply(fresh_indexed_keeps_before_block start sys mid lower bs pl rows n bo arr M Base FreshSite U P
ltac:(lia) (proj1(proj2(proj2 S))) Fresh).
- exact TargetLow.
- lia. }
assert(TgtB:w2n target+8<=w2n bs)by lia.
pose proof Group as(hM & oM & fM & HM & _ & HighM & _ & TxM & _).
assert(FitM:w2n tx+72<dimword 64)by(pose proof(w2n_lt hM);lia).
assert(Observed:
(active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog_pair post bs pl rows n bo arr tx log buf cell directory floor) /\
(memory post target=memory sys target /\forall a,contained_word tx 72 a \/journal_header mid tx a ->memory post a=memory mid a)).
{ refine(output_active_catalog_ext_code_observe_txh bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev (fun st=>memory st target=memory sys target /\forall a,contained_word tx 72 a \/journal_header mid tx a ->memory st a=memory mid a) D Out
(reached_trans _ _ _ _ _ _ Site Visit)
(active_catalog_at_frame_pair bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl (conj Group Catalog))
ltac:(lia) ltac:(lia) Lo ltac:(lia) Addr U P
(fun x y Keep Seen=>conj(eq_trans(Keep target(or_introl(conj TargetLow TgtB)))(proj1 Seen))(fun a H=>match H with or_introl In=>eq_trans(Keep a(or_intror(or_introl In)))(proj2 Seen a H) |or_intror Ha=>eq_trans(Keep a(or_intror(or_intror(header_slot_kept x mid tx a FitM(fun b B=>proj2 Seen b(or_introl B))Ha))))(proj2 Seen a H) end)) (conj FreshWord(fun a _=>eq_refl)) _ Call PostTime).
intros u finish res AtWitness (Tables & _) WTime Witness Seen.
pose proof Tables as(hp & os & fs & Hp & _ & High & BsFit & TxFit & BsG & _).
split;[exact(eq_trans(system_witness_keeps_target input ctxt s0 k sys u finish hp target lower res
D At (reached_trans _ _ _ _ _ _ Visit AtWitness) Origin Hp ltac:(lia) High U P Witness WTime)(proj1 Seen))|].
intros a0 H0;rewrite <-(proj2 Seen a0 H0).
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Visit AtWitness))as WOut.
destruct H0 as[In|Ha];[|exact(witness_keeps_headers input ctxt s0 k out u finish lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)res D Out WOut Tables ltac:(lia) U P Witness WTime a0
(header_slot_kept u mid tx a0 FitM(fun b B=>proj2 Seen b(or_introl B))Ha))].
destruct(output_nibble_order input ctxt s0 k out _ u D Out WOut)as(bs' & nib0 & Bs' & Nib0 & Nfit).
rewrite BsG in Bs';injection Bs' as <-.
pose proof(reached_trans _ _ _ _ _ _ Out WOut)as WRoot.
destruct In as[InL InH].
apply(witness_word_kept u finish a0 res(path_code _ _(proj1 M)_ _ WRoot));[|exact Witness].
exact(initialized_witness_word input ctxt s0 k u finish hp nib0 a0 lower res D WRoot Hp High ltac:(lia) Nib0 ltac:(lia) ltac:(lia) U P Witness WTime). }
destruct Observed as(Done & SeenPost & TxPost).
assert(Zero:FLOOKUP(globals ready)journal_key=Some(ValWord(n2w 0))).
{ change(FLOOKUP(globals post)journal_key=Some(ValWord(n2w 0))).
rewrite(ext_code_keeps_journal_count ent post _ (proj1 Mm) Call).
exact(fresh_discard_resets_count sys mid (path_code _ _ (proj1 M) _ _ At) Fresh). }
assert(FreshSite:reached Qz1d.entry_call start Qz996.fresh_tx_call sys).
{ pose proof At as Root;change(reached Qz1d.entry_call start(transaction_with_catalog true)sys)in Root.
rewrite checked_transaction_fresh_prefix in Root;eapply reached_child;[exact Root|apply seq_left_run]. }
pose proof Group as(groupHeap & groupOld & groupFresh & _ & _ & _ & GroupOrder & _ & _ & TxName & _).
destruct(fresh_record_geometry start sys mid M Base FreshSite Fresh)as(tx0 & stop & _ & Begin & Tname & _ & _ & _ & Rows0).
rewrite TxName in Tname;injection Tname as <-.
destruct(initialized_transaction_storage_directory start sys mid M Base FreshSite Fresh)
as(key0 & tx0 & endp & log0 & outer0 & _ & _ & _ & _ & LogOrder & _ & _ & (Tname & _ & _ & _ & _ & _ & J0 & Cap0 & _) & _).
rewrite TxName in Tname;injection Tname as <-.
destruct journal_globals_fixed as[(_ & Fixed) _].
assert(Jmid:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log)).
{ rewrite(run_keeps_key _ _ Fixed (_,sys)(path_code _ _ (proj1 M) _ _ At)
(eq_refl:keeps_key(strlit "journal") after_init_name Qz996.fresh_tx_call=true) _ _ Fresh);exact JournalName. }
rewrite Jmid in J0.
injection J0 as <-.
exists ready,last,tx,log,buf,directory,floor.
split.
{ split;[exact LogOrder|].
split.
{ change(FLOOKUP(globals post)(strlit "journal")=Some(ValWord log)).
rewrite(ext_code_keeps_rollback_globals ent post _ (strlit "journal") (proj1 Mm) Call ltac:(cbn;tauto)).
exact Jmid. }
split.
{ change(FLOOKUP(globals post)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity))).
rewrite(ext_code_keeps_rollback_globals ent post _ (strlit "journal_cap") (proj1 Mm) Call ltac:(cbn;tauto));exact Cap0. }
split;[|exact Zero].
exact(external_code_fresh_rollback_fields bs pl rows n bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ltac:(lia)
input ctxt s0 k out ent post target lower ev _ stop D Out (reached_trans _ _ _ _ _ _ Site Visit)
(active_catalog_at_frame bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl
(conj Group(scan_pair_forget mid bs pl rows n bo arr tx log buf cell directory floor Catalog)))
ltac:(lia) ltac:(lia) Lo ltac:(lia) Addr U P ltac:(lia) ltac:(rewrite Begin;lia)
(records_ignore_locals mid ent tx _ stop tx_rows eq_refl Rows0) Call PostTime). }
split;[exact JournalName|];
split;[intros m Fm a0 In;rewrite Fresh in Fm;injection Fm as <-;exact(TxPost a0 In)|];split;[exact Next|split;[exact Tail|split;[exact Frame|split;[exact Clock|]]]].
assert(T:lower<=clock ready)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Front:w2n sponge_frontier<=w2n bs)by lia.
assert(Order:storage_key_order bs tx)by(unfold storage_key_order;lia).
destruct(active_catalog_at_frame_pair bs pl rows n bo arr tx log buf cell directory floor post ready eq_refl Done)as(Tables & Final).
split;[exact T|].
split;[exact Front|].
split;[exact Order|].
split;[exact ArrFloor|].
split;[exact Early|].
split;[exact Al|].
split;[exact BufFit|].
split;[exact Tables|split;[exact Final|split]].
- constructor;assumption.
- exists target;exact(conj Origin(conj Lo(conj Near SeenPost))).
Qed.
End Qz26e4.

Module Qz26e5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz156e Qz156a Qz14f7 Qz154e Qz1557 Qzd6a Qzd62 Qzd6b Qzd67 Qz13e7 Qzdfe Qz147d Qz29d Qz99a Qze68 Qze69 Qze6b Qze6c Qz516 Qz9b6 Qz4d1 Qz4be Qz1c8 Qz797 Qz1d Qz5 Qz3 Qz7e Qz19d Qz17 Qz2ff Qz1a3 Qz22 Qz2a0 Qz60f Qz1 Qz9ec Qz50 Qz162 Qz437 Qz436 Qz1551 Qz183 Qzdb Qz10f1 Qzce4 Qz4bf Qz1136.
Import Qz156d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz156f Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0.

(* Pair (account + storage index) version of SystemCatalogAtWrapper. *)
Example system_constructor_catalog_globals_keys5:
forallb(fun k=>tail_key_check k 6 path_after_ext system_ext_tail)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true]=true.
Proof. vm_compute;reflexivity. Qed.
Import Qz194a Qz1935 Qz162 Qz996 Qz26e2.
(* P5 head seed: the tx record and journal-target headers are kept from the fresh call to the wrapper entry. *)
Import Qz175f Qzd57 Qzebd Qz161 Qz889 Qz6b0 Qz175e Qz46 Qz67b Qz26e4.
Local Example system_constructor_rollback_globals_h:
forallb(fun k=>tail_key_check k 6 path_after_ext system_ext_tail)
[journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem returning_system_catalog_at_wrapper_txh_rollback input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog_pair sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists wrapper last msg tx log buf directory floor fence first,
(exists address,w2n tx+72<=w2n address /\w2n log+journal_bytes<=w2n tx /\
FLOOKUP(globals wrapper)journal_key=Some(ValWord(n2w 0)) /\FLOOKUP(globals wrapper)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals wrapper)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)) /\
gas_cell wrapper tx 32=Word address /\leaf_table_slot wrapper address 24(n2w 0) /\
forall off,List.In off [16;24;48;64] ->exists p,gas_cell wrapper tx off=Word p /\root_known_empty wrapper p) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
(forall m,evaluate(Qz996.fresh_tx_call,sys)=(None,m) ->forall a,contained_word tx 72 a \/journal_header m tx a ->memory wrapper a=memory m a) /\
(forall m,evaluate(Qz996.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n msg) /\
reached body sys system_route wrapper /\
evaluate(system_route,wrapper)=(Some(panSem.Return rv),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\
lower<=clock wrapper /\has_word wrapper(strlit "m")msg /\
w2n sponge_frontier<=w2n bs /\storage_key_order bs tx /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
active_block_transaction_tables wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
active_message_tables wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first /\
withdrawal_catalog_before_pair wrapper bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot wrapper msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
exists target,has_word sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\
gas_cell wrapper msg 24=Word target /\memory wrapper target=memory sys target.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(returning_system_catalog_after_ext_code_txh_rollback input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(ready & extlast & tx & log & buf & directory & floor & (LogOrder & Journal & Cap & Headers & Zero) & JournalName & TxReady & Ready & Ext & Exit & Cl & _ &
Front & KeyOrder & Floor & ArrBuf & Align & BufFit & Group & Catalog & Builder & target & Origin & TargetLow & TargetNear & TargetWord).
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(follow_returning_tail path_after_ext system_ext_tail system_route ready extlast rv
returning_system_constructor_path Ext)as(wrapper & last & Route & Wrap & Frames & Times).
pose proof(route_reaches _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W.
pose proof(reached_trans _ _ _ _ _ _ At W)as Full.
pose proof Group as(hp & old & fresh & Ptr & A & Hi & BsFit & TxFit & Bs & _).
assert(FitR:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(HdHp:forall m,evaluate(Qz996.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n hp).
{ intros m Fm a0 Ha.
destruct(header_above_block ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf)a0 Group
(header_slot_kept ready m tx a0 FitR(fun b B=>TxReady m Fm b(or_introl B))Ha))as(hp1 & Hp1 & _ & Hi1).
unfold Qz162.heap_ptr_at in Ptr,Hp1;rewrite Ptr in Hp1;injection Hp1 as <-;exact Hi1. }
destruct(environment_memory_at_wrapper sys ready wrapper hp Ms Mr Ptr Hi Ready Route)
as(msg & Name & LowMsg & (next & Hn & Span) & Keep).
pose proof(system_wrapper_heap_alignment start wrapper next M Base Full Hn)as Aln.
assert(Time:lower<=clock wrapper)by(pose proof(evaluate_clock _ _ _ _ Wrap);lia).
destruct(initialized_warm_pair input ctxt s0 k wrapper msg lower D Full U P Time Name)
as(first & ak & stop & P1 & P2 & BaseF & BeforeF & GapF & Cold & Storage).
pose proof(proj1 Storage)as Hs;unfold heap_ptr_at in Hs;rewrite Hn in Hs;injection Hs as <-.
assert(Dom:memaddrs wrapper=memaddrs ready)by exact(reached_domain _ _ _ _ From).
pose proof(Qz797.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true] ->
FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals_keys5 as Reflected.
rewrite List.forallb_forall in Reflected.
exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(Reflected key In)Route). }
pose proof(withdrawal_catalog_before_seed_pair ready hp bs pl rows n bo arr tx log buf cell directory floor
(w2n hp) Catalog Ptr (N.le_refl _))as Before.
destruct(active_catalog_older_frame_before_pair ready wrapper hp next bs pl rows n bo arr tx log buf cell directory floor
(w2n hp) Mr Group Before Ptr Hn Aln ltac:(lia) Dom Byte (fun a _ H=>Keep a H) Keys)as(WGroup & WCatalog).
pose proof(install_message_tables ready wrapper bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg hp first ak next
Group Ptr LowMsg Dom Byte Keep (Keys _ (or_introl eq_refl)) (Keys _ (or_intror(or_introl eq_refl)))
P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
destruct(recover_relative_route _ _ _ _ body start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity)
(proj1 M) At W)as(parent & Self & Path).
pose proof(system_body_same_entry sys parent (proj1 Ms) Self)as <-.
assert(Target:has_word wrapper(strlit "target")target).
{ unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "target") _ _ system_prefix_to_out
ltac:(vm_compute;reflexivity) (proj1 Ms) Path);exact Origin. }
pose proof(system_message_target_binding start wrapper msg target lower M Base Full U P Time Name Target)as Address.
assert(Js:forall key,List.In key [journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_rollback_globals_h as Checks;rewrite List.forallb_forall in Checks.
exact(tail_key_check_sound _ _ _ _ _ _ _ (proj1 Mr)(Checks key In)Route). }
assert(Empty:forall i spec,List.nth_error tx_rows i=Some spec ->i<>0%nat ->i<>4%nat ->
exists p,w2n tx+72<=w2n p /\gas_cell wrapper tx(record_offset spec)=Word p /\root_known_empty wrapper p /\leaf_table_slot wrapper p 24(n2w 0)).
{ intros i spec Ix Nr Nc;destruct(Headers i spec Ix Nr Nc)as(p & Pos & Slot & Root & Count).
pose proof(List.nth_error_In _ _ Ix)as Mem.
destruct(active_peer_header_bounds ready bs pl rows n bo arr tx log (BuilderKeyBuffer buf) hp spec p Group Ptr Mem Slot)as(_ & Limit).
assert(KeepField:forall off,off+8<=88 ->gas_cell wrapper p off=gas_cell ready p off).
{ intros off H;unfold gas_cell;apply Keep;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
exists p;split;[exact Pos|split].
- unfold gas_cell in *;rewrite Keep;[exact Slot|pose proof(tx_row_offset_fit spec Mem);rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia].
- split;[unfold root_known_empty in *;rewrite KeepField by lia;exact Root|split].
+ rewrite Dom;exact(proj1 Count).
+ rewrite KeepField by lia;exact(proj2 Count). }
exists wrapper,last,msg,tx,log,buf,directory,floor,hp,first;split.
{ destruct(Empty 3%nat (Build_record_table 32 20 24 8) eq_refl ltac:(discriminate) ltac:(discriminate))as(address & Pos & Slot & _ & Count).
exists address;refine(conj Pos(conj LogOrder(conj _ (conj _ (conj _ (conj Slot(conj Count _))))))).
- rewrite Js by(cbn;tauto);exact Zero.
- rewrite Js by(cbn;tauto);exact Journal.
- rewrite Js by(cbn;tauto);exact Cap.
- intros off [<-|[<-|[<-|[<-|[]]]]].
+ destruct(Empty 1%nat (Build_record_table 16 20 24 32) eq_refl ltac:(discriminate) ltac:(discriminate))as(p & _ & S1 & R1 & _);exists p;exact(conj S1 R1).
+ destruct(Empty 2%nat (Build_record_table 24 52 56 32) eq_refl ltac:(discriminate) ltac:(discriminate))as(p & _ & S1 & R1 & _);exists p;exact(conj S1 R1).
+ destruct(Empty 5%nat (Build_record_table 48 32 32 8) eq_refl ltac:(discriminate) ltac:(discriminate))as(p & _ & S1 & R1 & _);exists p;exact(conj S1 R1).
+ destruct(Empty 7%nat (Build_record_table 64 52 56 8) eq_refl ltac:(discriminate) ltac:(discriminate))as(p & _ & S1 & R1 & _);exists p;exact(conj S1 R1). }
split;[exact JournalName|];
split;[intros m Fm a0 H0;rewrite Keep;[exact(TxReady m Fm a0 H0)|];destruct H0 as[In|Ha];[destruct In;lia|exact(HdHp m Fm a0 Ha)]|].
split;[intros m Fm a0 Ha;pose proof(HdHp m Fm a0 Ha);lia|];split;[exact W|split;[exact Wrap|]].
split;[now rewrite Exit|split;[lia|split;[exact Time|split;[exact Name|split;[exact Front|]]]]].
split;[exact KeyOrder|split;[exact Floor|split;[exact ArrBuf|split;[exact Align|split;[exact BufFit|]]]]].
split;[exact WGroup|split;[exact Active|split;[exact WCatalog|split;[exact P1|split;[exact Builder|]]]]].
exists target;split;[exact Origin|split;[exact TargetLow|split;[exact TargetNear|split;[exact Address|]]]].
now rewrite Keep by lia.
Qed.
End Qz26e5.

Module Qz26e6.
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
Import Qz3a5 Qzd88 Qzd87 Qz3a4 Qz4d6 Qz4b8 Qz4d5 Qzdcf Qz1000 Qz1558 Qz9d3 Qz4d2 Qz4be Qz191 Qz2a0 Qzca Qz1a2 Qz1c8 Qz162 Qzde9 Qz13e7 Qzd95 Qz9ff Qz2a3 Qz131 Qz6d3 Qzdb Qz797 Qz1 Qz2ff Qz46 Qz5f Qz4b Qz17 Qz1d Qz5 Qz3 Qz7e Qz19d Qz1a3 Qz50.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz1559 Qzebd Qz2f5.

Example wrapper_catalog_globals_keys8:
forallb(fun k=>forallb(Qz2f5.entry_ok k in_alloc)(functions guestAst))
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true;journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.

(* P5 head seed: keeping bal_idx_stor, the four catalog globals and the three journal globals. *)
Theorem ordinary_wrapper_result_path_keys8 {F}(s t:state 64 F) msg ptr packet:
code s=guest_table ->has_word s(strlit "msg")msg ->allocated_region s msg ->
gas_cell s msg 24=Word ptr ->sourceBase<=w2n ptr ->
evaluate(message_wrapper,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame post last stop,
reached message_wrapper s process_body en /\evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) /\
reached message_wrapper s frame_results post /\state_frame post=state_frame mid /\
has_word post(strlit "out")packet /\evaluate(frame_results,post)=(Some(panSem.Return(ValWord packet)),last) /\
state_frame t=state_frame last /\has_word en(strlit "msg")msg /\w2n msg+176<=w2n packet /\
table_heap_frame s en packet stop /\w2n packet+96<=w2n stop /\
(forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true;journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals en)key=FLOOKUP(globals s)key).
Proof.
intros C Msg Region Cell Low Run.
destruct(checked_prefix_path _ _ _ _ (proj1 wrapper_route) _ _ _ _ _ (reached_root message_wrapper s) Run)
as(route & last & Path & Visit & Slots & E).
pose proof(caller_follows_spine _ _ _ _ _ Path)as Steps;change(follows_route out_path route_body s route_site route)in Steps.
destruct(output_prefix_target s route route_site msg ptr C Msg Region Cell Steps)as(_ & Arg & Read & out & Out & Fit).
assert(Ret:ValWord packet=ValWord out).
{ exact(returns_local_sound (strlit "out") route_site ltac:(vm_compute;reflexivity) route last _ out Out E). }
injection Ret as <-.
destruct(ordinary_route_result_path route last packet msg (path_code _ _ C _ _ Visit) Out Arg
(system_guard_on_return route last msg ptr _ Arg Read Low E) E)
as(en & mid & frame & post & Enter & Body & EnFrame & Message & At & Frame & Bind & Results).
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ E)as(z & Full & Final);rewrite Run in Full;injection Full as <-.
destruct(message_buffer_allocated s t (ValWord packet) C Run)as(base & V & Heap & _);injection V as <-.
destruct Region as(hp & fp & sp & Arena & Ordered & Room).
assert(Eq:hp=packet).
{ pose proof(proj1 Arena)as H;unfold heap_ptr_at in H;rewrite Heap in H;now injection H. }
subst hp.
destruct(output_prefix_heap s route route_site packet fp sp C Arena Ordered Steps)as(Ptrs & Order & Span & Keep).
set(stop:=heap_next packet(n2w 96))in *.
pose proof(reached_trans _ _ _ _ _ _ Visit Enter)as Full.
assert(Top:heap_ptr_at en stop)
by(change(heap_ptr_at(state_frame en) stop);rewrite EnFrame;exact(proj1 Ptrs)).
destruct Order as(_ & Max & _ & _ & _ & Align & _).
assert(Bound:w2n packet<=w2n stop<=w2n heap_limit)
by(change(w2n stop<=w2n heap_limit)in Max;lia).
assert(Keys:forall key,List.In key [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;builder_index_name true;journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals en)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_catalog_globals_keys8 as Reflected;rewrite List.forallb_forall in Reflected.
change(FLOOKUP(globals(state_frame en))key=FLOOKUP(globals s)key);rewrite EnFrame.
exact(prefix_keeps_key key(Reflected key In) s route route_site packet fp sp C Arena Ordered Steps). }
assert(Layout:table_heap_frame s en packet stop).
{ constructor;try assumption.
- apply Keys;left;reflexivity.
- apply Keys;right;left;reflexivity.
- exact(reached_domain _ _ _ _ Full).
- exact(Qz797.reached_byte_order _ _ _ _ Full).
- intros a End;change(memory(state_frame en)a=memory s a);rewrite EnFrame;exact(Keep a End). }
exists en,mid,frame,post,last,stop.
refine(conj Full(conj Body(conj(reached_trans _ _ _ _ _ _ Visit At)
(conj Frame(conj Bind(conj Results(conj Final(conj Message(conj Room(conj Layout(conj Span Keys))))))))))).
Qed.
End Qz26e6.

Module Qz26e7.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1559 Qz155f Qz4d2 Qz4be Qz2a3 Qz3a5 Qz4d6 Qzd62 Qzde9 Qzd77 Qzd68 Qzeb7 Qzd6b Qz1557 Qz1551 Qz1562 Qz13e7 Qzdb Qz1 Qz50 Qz2ff Qz46 Qz17 Qz1d Qz19d Qz7e.
Open Scope N_scope.

Import Qz1563 Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf.

(* Pair (account + storage index) version of WrapperPacketReservation. *)

Import Qz155a Qz67b Qz46.

(* ordinary_wrapper_packet_reservation_pair also keeping the 72-byte transaction record from the process
   result to the wrapper result (frame_results writes only the result packet past msg+176). *)
Import Qz26e6 Qz1760 Qzebd.
(* P5 head seed: the packet reservation keeps the empty rollback fields too. *)
Theorem ordinary_wrapper_packet_reservation_txr {F}(s t:state 64 F)
msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->has_word s(strlit "msg")msg ->allocated_region s msg ->
gas_cell s msg 24=Word ptr ->sourceBase<=w2n ptr ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
empty_rollback_fields s tx log address ->
evaluate(message_wrapper,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame stop,
empty_rollback_fields en tx log address /\
reached message_wrapper s process_body en /\evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) /\
has_word en(strlit "msg")msg /\table_heap_frame s en packet stop /\w2n packet+96<=w2n stop /\
message_tables_owning en bs tx msg fence first(add_interval owns packet stop) /\
withdrawal_catalog_before_pair en bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(message_tables_owning mid bs tx msg fence first(add_interval owns packet stop) ->
withdrawal_catalog_before_pair mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
message_tables_owning t bs tx msg fence first(add_interval owns packet stop) /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\
(forall a,contained_word tx 72 a ->memory t a=memory mid a).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Old Run.
destruct(ordinary_wrapper_result_path_keys8 s t msg ptr packet (proj1 M) Msg Region Cell Low Run)
as(en & mid & frame & post & last & stop & At & Body & ResultAt & Post & Out & Result & Final & Message & Room
& Layout & Span96 & Keys).
pose proof Layout as[Heap Top Align Span Bs Ts Dom Byte Keep].
pose proof(message_group_block_rows s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(proj2(active_catalog_older_frame_before_pair s en packet stop bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) M Group Catalog Heap Top Align Span Dom Byte (fun a _=>Keep a) (fun key In=>Keys key ltac:(cbn in In|-*;tauto))))as Retained.
pose proof(reserve_message_buffer s en bs tx msg fence first packet stop owns Tables Heap Top Align
ltac:(lia) Bs Ts Dom Byte Keep)as Reservation.
exists en,mid,frame,stop;split.
{ exact(empty_rollback_fields_older_frame s en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) packet address Group Heap Dom Keep (fun key In=>Keys key ltac:(cbn in In|-*;tauto)) Old). }
split;[exact At|split;[exact Body|split;[exact Message|split;[exact Layout|split;[exact Span96|split;[exact Reservation|split;[exact Retained|]]]]]]].
split;cycle 1.
{ intros a(Lo & Hi).
pose proof Tables as(h0 & os0 & fs0 & ws0 & H0 & _ & _ & _ & TxF & FM & MF & _).
change(memory(state_frame t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
assert(Away:forall i,i<96 ->a<>(packet+n2w i)%w).
{ intros i I E;subst a;rewrite frame_slot_offset in Hi,Lo by(pose proof(w2n_lt stop);lia);lia. }
rewrite(frame_results_avoid post last packet a(ValWord packet)(path_code _ _ (proj1 M) _ _ ResultAt)Out Away Result).
change(memory(state_frame post)a=memory(state_frame mid)a);now rewrite Post. }
intros Mt Mc.
assert(Pt:message_tables_owning post bs tx msg fence first(add_interval owns packet stop)).
{ change(message_tables_owning(state_frame post)bs tx msg fence first(add_interval owns packet stop));rewrite Post;exact Mt. }
pose proof(withdrawal_catalog_before_same_frame_pair mid post bs pl rows n bo arr tx log buf cell directory floor _ Post Mc)as Pc.
pose proof(wrapper_results_keep_catalog_pair post last packet (ValWord packet) bs pl rows n bo arr tx log buf cell directory floor
msg fence first (add_interval owns packet stop) packet (w2n stop-w2n packet) (fun b len Own=>or_introl(Cover b len Own))
(or_intror(conj eq_refl eq_refl)) (N.le_refl _) ltac:(lia)
(path_mapped _ _ _ _ M ResultAt) Out Room Pt Pc Result)as(Lt & Lc).
split.
- change(message_tables_owning(state_frame t)bs tx msg fence first(add_interval owns packet stop));rewrite Final;exact Lt.
- exact(withdrawal_catalog_before_same_frame_pair last t bs pl rows n bo arr tx log buf cell directory floor _ Final Lc).
Qed.
End Qz26e7.

Module Qz26e8.
Import Qz19a2.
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
Import Qz67b.
Import Qz1563 Qzd77 Qzd68 Qz156f Qz1558 Qz14f7 Qz154e Qzd6b Qzd6a Qzd62 Qzd86 Qzdcb Qzdc9 Qze77 Qzdfe Qze75 Qz5f5 Qz4d1 Qz3a5 Qz2a3 Qz4d6 Qz5fa Qz4d0 Qzc2c Qz159 Qz436 Qz29d Qz60f Qz2a0 Qz50 Qz1 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz2ff Qz1a3 Qz22 Qz437 Qzdb Qzde9 Qz46 Qz196 Qz9ff Qz1551 Qz183.
Import Qz156d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz1570 Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0 Qz26c1.

(* Pair (account + storage index) version of SystemCatalogAtProcess. *)

Import Qz26e2 Qz996 Qzde9 Qz162.

(* returning_system_catalog_at_reserved_process_with_journal_pair also exporting the transaction record
   keep from the process result to the wrapper result. *)
Import Qz26e3 Qz1935.
(* P5 head seed: the tx record and journal-target headers are kept to the process entry. *)
Import Qz26e5 Qz26e7 Qz1760 Qzebd Qzd57.
Theorem returning_system_catalog_at_reserved_process_txh_rollback input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog_pair sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
(exists address,empty_rollback_fields process tx log address) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
(forall m,evaluate(Qz996.fresh_tx_call,sys)=(None,m) ->forall a,contained_word tx 72 a \/journal_header m tx a ->memory process a=memory m a) /\
(forall m,evaluate(Qz996.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n msg) /\
reached body sys message_wrapper wrapper /\
evaluate(message_wrapper,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\
reached message_wrapper wrapper process_body process /\
evaluate(process_body,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys system_incorporate_then_mark before /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\
state_frame before=state_frame returned /\state_frame fin=state_frame last /\clock fin=clock last /\
lower<=clock mid /\
message_warm_order process msg /\has_word before(strlit "out")packet /\has_word process(strlit "msg")msg /\empty_message process msg te /\
storage_key_order bs tx /\w2n sponge_frontier<=w2n bs /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
active_block_transaction_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
active_message_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first /\
system_recipient_inputs process msg bs /\
withdrawal_catalog_before_pair process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot process msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
(exists target,has_word sys(strlit "target")target /\gas_cell process msg 24=Word target /\memory process target=memory sys target) /\
exists stop,
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
message_tables_owning process bs tx msg fence first owns /\
(message_tables_owning mid bs tx msg fence first owns ->
withdrawal_catalog_before_pair mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
message_tables_owning returned bs tx msg fence first owns /\
withdrawal_catalog_before_pair returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\
(forall a,contained_word tx 72 a ->memory returned a=memory mid a) /\w2n msg+176<=w2n packet /\w2n packet+96<=w2n stop.
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(returning_system_catalog_at_wrapper_txh_rollback input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(call & end_ & msg & tx & log & buf & directory & floor & fence & first & (address & AddrFit & LogFit & FZero & FJ & FCap & FSlot & FLeaf & FRoots) & JournalName & TxW & HdMsg &
CallSite & Wrap & Frame & Clock & Time & Msg & Front & Order & Floor & ArrBuf & Align & BufFit & G & Warm & C & First & Builder & target & Target & TargetLow & TargetNear & TargetWord & TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
pose proof(initialized_message_warm_order input ctxt s0 k call msg lower D Full U P Time Msg)as WarmCall.
destruct(system_message_target start call msg lower M Base Full U P Time Msg)as(ptr & Lo & Region & Field).
destruct(system_message_authorization input ctxt s0 k call msg lower D Full U P Time Msg)
as(te & _ & Gap & Sized & Link & Zero).
pose proof G as(h & old & fresh & _ & _ & _ & _ & _ & Bs & _).
pose proof(initialized_system_recipient_inputs input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite <-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ CallSite Wrap)
as(vs & pc & ls & rt & val & returned & last & Args & Lookup & E & R & Post & Tail & Exit & Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])
by(cbn[extra.OPT_MMAP eval];unfold has_word in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as <-.
pose proof(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
destruct(shaped_one val Shape)as(packet & ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in * end.
assert(Message:has_word wrapper(strlit "msg")msg)by reflexivity.
set(owns:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(ordinary_wrapper_packet_reservation_txr wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor
fence first owns address (fun _ _ Own=>Own) Mw Message Region Field Lo Warm
(withdrawal_catalog_before_same_frame_pair call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C)
(conj AddrFit(conj LogFit(conj FZero(conj FJ(conj FCap(conj FSlot(conj FLeaf FRoots))))))) R)
as(process & mid & frame & top & Preserved & Process & Body & Name & Prefix & Span96 & Reservation & Pc & Finish & TxKeep).
pose proof(frame_block_tables wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
assert(TxProcess:forall m,evaluate(Qz996.fresh_tx_call,sys)=(None,m) ->forall a,contained_word tx 72 a \/journal_header m tx a ->memory process a=memory m a).
{ intros m Fm a0 In.
pose proof G as(h0 & old0 & fresh0 & Ptr0 & _ & _ & _ & TxFit0 & _).
pose proof(table_heap_before _ _ _ _ Prefix)as Pw.
assert(h0=packet)by(unfold Qz162.heap_ptr_at in Ptr0,Pw;change(FLOOKUP(globals call)(strlit "heap_ptr")=Some(ValWord packet))in Pw;rewrite Ptr0 in Pw;now injection Pw);subst h0.
pose proof Warm as(hW & oW & fW & wW & HW & _ & _ & _ & _ & _ & MF & FH & _).
assert(hW=packet)by(unfold Qz162.heap_ptr_at in Ptr0,HW;rewrite Ptr0 in HW;now injection HW);subst hW.
assert(Low0:w2n a0+8<=w2n packet)by(destruct In as[In|Ha];[destruct In;lia|pose proof(HdMsg m Fm a0 Ha);lia]).
rewrite(table_older_words _ _ _ _ Prefix a0 Low0).
exact(TxW m Fm a0 In). }
pose proof(frame_message_tables wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(message_before_frame wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(system_recipient_inputs_frame wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:leaf_table_slot process msg 152 first).
{ destruct Prefix as [_ _ _ _ _ _ Domain _ Keep].
destruct First as [DomainOld CellOld];split;[now rewrite Domain|].
unfold gas_cell in *;rewrite Keep;[exact CellOld|].
rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:gas_cell process msg 24=Word target).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
unfold gas_cell in *;rewrite Keep;[exact TargetWord|].
rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp & os & fs & ws & _ & _ & _ & BsFit & TxFit & Fence & _).
now rewrite Keep by lia. }
assert(Empty:empty_message process msg te).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold gas_cell in *;rewrite Keep;first[assumption|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia]. }
rewrite system_tail_shape in Post,Tail.
destruct(returning_sequence panLang.Skip _ _ _ _ eq_refl Tail)as(before & Skip & Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(BodyTime:lower<=clock mid).
{ pose proof(reached_return_time _ _ _ _ Process)as T;rewrite R,Body in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Tail)as L;change(clock last<=clock returned)in L;lia. }
exists process,mid,frame,msg,te,wrapper,returned,
(set_var(strlit "out")(ValWord packet)(set_locals(locals call)returned)),last,packet,tx,log,buf,directory,floor,fence,first;split;[exists address;exact Preserved|];split;[exact JournalName|].
split;[exact TxProcess|split;[exact HdMsg|]].
assert(ExitFrame:state_frame fin=state_frame last)by(now rewrite Frame).
assert(ExitClock:clock fin=clock last)by lia.
split;[exact E|].
split;[exact R|].
split;[exact Process|].
split;[exact Body|].
split;[exact Next|].
split;[exact Remaining|].
split;[reflexivity|].
split;[exact ExitFrame|].
split;[exact ExitClock|].
split;[exact BodyTime|split].
{ refine(message_warm_order_frame wrapper process msg ltac:(pose proof(w2n_lt packet);lia) _ WarmCall).
destruct Prefix as[_ _ _ _ _ _ _ _ KeepPrefix];intros a [Lw Hw];apply KeepPrefix;lia. }
assert(TargetData:exists target,has_word sys(strlit "target")target /\gas_cell process msg 24=Word target /\
memory process target=memory sys target)by(exists target;exact(conj Target(conj AtTarget AtTargetRead))).
exact(conj(bind_same _ _ _)(conj Name(conj Empty(conj Order(conj Front(conj Floor
(conj ArrBuf(conj Align(conj BufFit(conj Pg(conj W(conj Recipients(conj Pc(conj FirstAtProcess
(conj Builder(conj TargetData(ex_intro _ top(conj Reservation(conj Finish(conj TxKeep(conj Fit Span96))))))))))))))))))))).
Qed.
End Qz26e8.

Module Qz26e9.

Import Qz1572.
Import Qz145e.
Import Qze8c.
Import Qzd6b.
Import Qze8b.
Import Qz843.
Import Qz6d1.
Import Qzeba.
Import Qz437.
Import Qz9d6.
Import Qzc2c.
Import Qzd95.
Import Qze89.
Import Qzde9 Qz4b Qz46.
Import Qz162.
Import Qzdca.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz1 Qz7f Qz4c Qz4d Qz3c Qz60 Qz49 Qz6f Qz29f Qza5 Qz64 Qzdb.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Import Qz63 Qz8c Qz19b Qz195.
Import Qz3a4 Qz2f7.
Import Qze6 Qz4cc Qz3a3 Qz3e.
Import Qz4cd Qz1a2 Qz51 Qz52.
Import Qz3a5 Qz4ce Qz321 Qz1a3 Qz191 Qz17 Qz2a3 Qz7e Qzca.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Import Qz4cf Qz2b2 Qz131.
Import Qz196 Qze5.
Import Qz4d0 Qz6d7 Qz630 Qz9d3 Qz19d Qz9e0 Qz9df Qz1a3 Qz22 Qz60f Qz5f2 Qz2a3 Qz2c9 Qz2f7 Qz4b9 Qz50.
Import Parameters SourceSemantics.
Local Opaque guest_table guestAst evaluate.
Import Qzdc9 Qz9e1 Qzd87 Qz4ba Qz4be Qz4da Qzdb.
Import Qzd6a Qzde7 Qze69 Qz2a5 Qz2ff.
Import Qz1573.
Local Opaque evaluate guest_table.
Local Opaque message_wrapper route_site frame_results evaluate guest_table guestAst.
Local Opaque guest_table guestAst evaluate.

(* ProcessOpenReturnFrame with bal_idx_stor among the opening keys. *)
Definition opening_catalog_names_jstor:=map strlit ["bs";"ts";"heap_ptr";"bal_accounts";"bal_idx_accts";"bal_idx_stor";"journal_n";"journal";"journal_cap"].

Example opening_catalog_names_kept_jstor:forallb opening_group_key opening_catalog_names_jstor=true.
Proof. vm_compute;reflexivity. Qed.

Lemma process_heap_after_open_jstor input ctxt s0 k lower s t frame msg hp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start process_body s ->has_word s(strlit "msg")msg ->w2n msg+176<=scratchStart ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,reached process_body s process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
lower<=clock last /\state_frame t=state_frame last /\(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) /\(has_word after(strlit "child")frame /\has_word after(strlit "msg")msg) /\opened_child_layout after frame /\captured_frame_packet after frame /\
gas_cell after frame 112=panSem.Word msg /\(forall a,w2n a<scratchStart ->memory after a=memory s a) /\table_heap_frame s after hp hp /\(forall key,List.In key opening_catalog_names_jstor ->FLOOKUP(globals after)key=FLOOKUP(globals s)key) /\((forall i,i=152 \/ i=160 ->exists tab,gas_cell s msg i=Word tab /\w2n tab+88<=scratchStart) ->message_warm_handle after frame msg).
Proof.
intros D start Prior Saved Site Msg Sized H Al Hi Run Time;rename frame into child.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(checked_prefix_path _ _ _ _ process_open_site _ _ _ _ _ (reached_root process_body s) Run)as(b & z & Path & At & _ & E).
destruct(caller_path_exit_memory _ _ _ _ _ Path _ _ E)as(post & Same & Data);rewrite Run in Same;injection Same as <-.
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ E)as(post2 & Same2 & Frame2);rewrite Run in Same2;injection Same2 as <-.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ At E)as(vs & pc & ls & sh & v & mid & last & A & L & Reach & Body & TailSite & Exec & ReturnFrame & ReturnClock).
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root;pose proof(path_code _ _ C _ _ Root)as Cb;pose proof(mapped_body _ _ _ _ _ _ _ _ _ Cb open_decl L)as ->.
destruct(shaped_one v (returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body))as(rv & ->).
lazymatch type of Exec with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(Ptr:has_word after(strlit "child")rv)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(checked_return_sound 12(strlit "child") _ (proj2 child_return_checks) after last _ rv Ptr Exec)as Value;injection Value as <-.
assert(Tick:clock b<>0)by(pose proof(returning_binding_consumes_clock _ _ _ _ _ _ _ _ E);lia).
assert(Enter:Qz7e.entry_call b(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)] frame_open_body ls sh)by(exists vs;auto).
pose proof(f_equal fst Data:memory t=memory z)as Exit;rewrite(bind_tail_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E A L Body Exec)in Exit.
pose proof(evaluate_clock _ _ _ _ Exec)as Tm.
pose proof(inner_exit_after_outer _ _ _ _ TailSite)as Clock;rewrite Run,Exec in Clock;cbn[snd]in Clock;assert(Tl:lower<=clock last)by lia.
destruct(opened_root_layout input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)))as(Packet & Layout).
destruct(process_message_open_prefix s b msg Path Msg)as(Bm & Mem).
destruct(opened_root_heap_words input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)) msg Bm Sized)as(Link & Heap).
assert(M:mapped start)by(split;[exact C|exact(declaration_domain guestAst _ s0 D)]).
assert(CurBound:exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64).
{ set(e:=set_locals ls(dec_clock b))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as AtOpen.
pose proof(opening_uses_clock e mid _ Body)as Spent.
pose proof(opening_entry_arenas start e (lower+1) M (declaration_base _ _ _ D) Prior Saved AtOpen ltac:(unfold after in Tm;cbn [set_var set_locals clock]in Tm;lia))as Arena.
destruct(open_preserves_arenas e mid _ (path_mapped _ _ _ _ M AtOpen) Arena Body Logic.I)as(h & fp & sp & (_ & _ & S) & _ & _ & Lo & Bound & ScratchHi & _).
pose proof(proj1(frame_open_record_order e mid _ Cb Body))as Same.
exists sp;split;[change(FLOOKUP(globals mid)(strlit "cur_cont")=Some(ValWord sp));rewrite Same;exact S|].
change scratchEnd with 2965299200 in ScratchHi;change(dimword 64)with 18446744073709551616;lia. }
pose proof(caller_follows_spine _ _ _ _ _ Path)as Steps;change(follows_route [seq_second;seq_second;declaration_tail;declaration_tail] process_body s root_open b)in Steps.
assert(Keys:forall key,List.In key opening_catalog_names_jstor ->FLOOKUP(globals after)key=FLOOKUP(globals s)key).
{ intros key I;pose proof opening_catalog_names_kept_jstor as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply Bool.andb_true_iff in Checks as[Prefix Open].
change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key);rewrite(full_globals_sound key _ (preserves_key_sound key 10) frame_open_body Open (set_locals ls(dec_clock b)) mid _ Cb Body).
exact(tail_key_check_sound _ _ _ _ _ _ _ (path_code _ _ C _ _ Site) Prefix Steps). }
assert(Name:has_word after(strlit "msg")msg)by(unfold after,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bm).
exists after,last;split;[exact TailSite|split;[exact Exec|split;[exact Tl|split;[exact(eq_trans Frame2 ReturnFrame)|split;[exact CurBound|split;[exact(conj Ptr Name)|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[|]]]]]]]]]].
{ intros a Low;change(memory mid a=memory s a);rewrite Heap by exact Low;rewrite Mem;reflexivity. }
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ Ms TailSite)as Ma.
assert(Fr:table_heap_frame s after hp hp).
{ constructor;try assumption;try lia.
- unfold heap_ptr_at;rewrite Keys;[exact H|cbn;tauto].
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- now rewrite(proj2 Ma),(proj2 Ms).
- clear -TailSite;induction TailSite;[reflexivity|];rewrite <-IHTailSite;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros a Roof;change(memory mid a=memory s a);rewrite Heap;[apply (f_equal (fun mem=>mem a)Mem)|change(w2n hp<=scratchStart)in Hi;lia]. }
split;[exact Fr|split;[exact Keys|]].
intros Handles.
destruct(Handles 152(or_introl eq_refl))as(tab & Addr & FitTab).
assert(Tabs:forall i,i=152 \/i=160 ->w2n(load_table(memory b)msg i)+32<=scratchStart).
{ intros i I;destruct(Handles i I)as(q & Slot & Fit);unfold load_table;rewrite Mem;unfold gas_cell in Slot;rewrite Slot;change(w2n q+32<=scratchStart);lia. }
assert(Slot:gas_cell b msg 152=Word tab)by(unfold gas_cell;rewrite Mem;exact Addr).
exact(opened_message_warm_handle input ctxt s0 k b ls sh mid child lower D Prior Saved Root Enter Body ltac:(unfold after in Tm;exact(N.le_trans _ _ _ Tl Tm)) msg tab Sized Bm Slot Tabs).
Qed.

Lemma active_process_open_read_frame_and_globals_jstor input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
reached Qz1d.entry_call start process_body s ->has_word s(strlit "msg")msg ->empty_message s msg te ->
active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,reached process_body s process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
state_frame t=state_frame last /\(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) /\(has_word after(strlit "child")frame /\has_word after(strlit "msg")msg) /\opened_child_layout after frame /\captured_frame_packet after frame /\
gas_cell after frame 112=panSem.Word msg /\empty_message after msg te /\active_block_transaction_tables after bs pl rows n bo arr tx log builder /\exists hp,table_heap_frame s after hp hp /\(forall key,List.In key opening_catalog_names_jstor ->FLOOKUP(globals after)key=FLOOKUP(globals s)key) /\forall fence first,active_message_tables s bs pl rows n bo arr tx log builder msg fence first ->message_warm_handle after frame msg.
Proof.
intros D start Prior Saved Site Msg Fields G Run Time.
pose proof G as(hp & old & fresh & H & Al & Hi & _).
destruct(process_heap_after_open_jstor input ctxt s0 k lower s t frame msg hp D Prior Saved Site Msg (proj1 Fields) H Al Hi Run Time)
as(after & last & At & Ev & Cut & Exit & Cur & Names & Layout & Packet & Link & Keep & Fr & Keys & Handles).
assert(Env:empty_message after msg te).
{ destruct Fields as(Sized & OrderEnv & Cell & Zero);split;[exact Sized|split;[exact OrderEnv|]].
split;unfold gas_cell;rewrite Keep;[exact Cell|rewrite frame_slot_offset by(unfold scratchStart in Sized;change(dimword 64)with 18446744073709551616;lia);lia|exact Zero|rewrite frame_slot_offset by(pose proof(w2n_lt msg);lia);lia]. }
exists after,last;split;[exact At|split;[exact Ev|split;[exact Exit|split;[exact Cur|split;[exact Names|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Env|]]]]]]]]].
split;[exact(frame_block_tables s after bs pl rows n bo arr tx log builder hp hp G Fr)|].
exists hp;split;[exact Fr|split;[exact Keys|intros fence first Warm;apply Handles;exact(message_access_handles s bs tx msg fence first _ Warm)]].
Qed.
End Qz26e9.

Module Qz26ea.
Import Base Classical.
Import words.
Import finite_map.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1573 Qz154e Qze9c Qz155d Qzd77 Qzeb7 Qzd6a Qzd62 Qz1557 Qz1551 Qz183 Qz46 Qzd6b Qz162 Qzde9 Qze89 Qz9e0 Qz9e1 Qz9df Qzdc9 Qz4b9 Qz2a3 Qze77 Qz13e7 Qz60f Qz2a0 Qz50 Qz1 Qzdb Qz22 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz2ff Qz1a3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1574 Qz1926 Qz192d Qz192e Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0 Qz26c1 Qz26c2 Qz192f Qz1930 Qz26c7 Qz26c8 Qz26c9 Qz26ca Qz26cb Qz26cc Qz26cd Qz26ce Qz26cf Qz26d0 Qz26d1 Qz250e Qz26c3 Qz197f Qz1982 Qz26c4 Qz26c5 Qz26c6.

(* Pair (account + storage index) version of ProcessOpenCatalog. *)

Import Qz26e9 Qz1760 Qzebd.
(* P5 head seed: opening the system child keeps the empty rollback fields. *)
Theorem process_open_before_message_pair_rollback input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns address:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached Qz1d.entry_call start process_body s ->has_word s(strlit "msg")msg ->empty_message s msg te ->
message_tables_owning s bs tx msg fence first owns ->
system_recipient_inputs s msg bs ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
empty_rollback_fields s tx log address ->
evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,
empty_rollback_fields after tx log address /\
reached process_body s process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
state_frame t=state_frame last /\
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) /\
has_word after(strlit "child")frame /\has_word after(strlit "msg")msg /\
opened_child_layout after frame /\captured_frame_packet after frame /\gas_cell after frame 112=panSem.Word msg /\
empty_message after msg te /\message_warm_handle after frame msg /\system_recipient_inputs after msg bs /\
active_block_transaction_tables after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
message_tables_owning after bs tx msg fence first owns /\
withdrawal_catalog_before_pair after bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(leaf_table_slot s msg 152 first ->leaf_table_slot after msg 152 first) /\
(forall i,i<=168 ->gas_cell after msg i=gas_cell s msg i) /\
(forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Old Run Time.
pose proof(message_group_block_rows s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(narrow_message_tables s bs tx msg fence first owns _ Cover Tables)as Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(active_process_open_read_frame_and_globals_jstor input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) D U P Site Name Empty Group Run Time)
as(after & last & At & Body & Exit & Cur & (Child & Message) & Layout & Packet & Field & Env & Active & hp & Frame & Keys & Handles).
pose proof(message_before_frame s after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Warm Frame)as Fit.
pose proof(system_recipient_inputs_frame s after msg bs hp hp Recipient Frame Fit)as Recipients.
assert(Account:FLOOKUP(globals after)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(apply Keys;cbn;tauto).
assert(Index:FLOOKUP(globals after)(builder_index_name false)=FLOOKUP(globals s)(builder_index_name false))
by(apply Keys;cbn;tauto).
assert(IndexS:FLOOKUP(globals after)(builder_index_name true)=FLOOKUP(globals s)(builder_index_name true))
by(apply Keys;cbn;tauto).
pose proof(owned_catalog_heap_frame_before_pair s after hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first ceiling owns Cover Ms Tables Catalog Frame Account Index IndexS) as Owned.
destruct Frame as [Hp Top Align Span _ _ Domain Byte Keep].
assert(FirstAtChild:leaf_table_slot s msg 152 first ->leaf_table_slot after msg 152 first).
{ intros [MappedSlot W];split;[now rewrite Domain|].
unfold gas_cell in *;rewrite Keep;[exact W|].
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
destruct Owned as(WarmAfter & Final).
assert(MessageFields:forall i,i<=168 ->gas_cell after msg i=gas_cell s msg i).
{ intros i Offset;unfold gas_cell;apply Keep.
rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia. }
assert(BeforeBlock:forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
{ intros a Early;apply Keep;lia. }
assert(Kept:empty_rollback_fields after tx log address).
{ apply(empty_rollback_fields_older_frame s after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) hp address Group Hp Domain Keep);[|exact Old].
intros key I;apply Keys;cbn in I|-*;tauto. }
exists after,last;split;[exact Kept|];split;[exact At|split;[exact Body|split;[exact Exit|split;[exact Cur|]]]].
exact(conj Child(conj Message(conj Layout(conj Packet(conj Field(conj Env(conj(Handles fence first Warm)
(conj Recipients(conj Active(conj WarmAfter(conj Final(conj FirstAtChild(conj MessageFields BeforeBlock))))))))))))).
Qed.
Theorem process_open_preserves_owned_tx_rollback input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns address:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz1d.entry_call start(lower+1) ->saved_pair_words Qz1d.entry_call start(lower+1) ->
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
reached Qz1d.entry_call start process_body s ->has_word s(strlit "msg")msg ->empty_message s msg te ->
message_tables_owning s bs tx msg fence first owns ->
system_recipient_inputs s msg bs ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
empty_rollback_fields s tx log address ->
evaluate(process_body,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->
exists after last,
empty_rollback_fields after tx log address /\
reached process_body s process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord frame)),last) /\
state_frame t=state_frame last /\
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec /\w2n rec+24<dimword 64) /\
has_word after(strlit "child")frame /\has_word after(strlit "msg")msg /\
opened_child_layout after frame /\captured_frame_packet after frame /\gas_cell after frame 112=panSem.Word msg /\
empty_message after msg te /\message_warm_handle after frame msg /\system_recipient_inputs after msg bs /\
active_block_transaction_tables after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
message_tables_owning after bs tx msg fence first owns /\
withdrawal_catalog_before_pair after bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(leaf_table_slot s msg 152 first ->leaf_table_slot after msg 152 first) /\
(forall i,i<=168 ->gas_cell after msg i=gas_cell s msg i) /\
(forall a,w2n a+8<=w2n bs ->memory after a=memory s a) /\
(forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Old Run Time.
destruct(process_open_before_message_pair_rollback input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first ceiling owns address
D U P Cover Site Name Empty Tables Recipient Catalog Old Run Time)as(after & last & Kept & At & E & Exit & Cur & Child & Msg & Layout & Packet & Slot & Env & Handle & Inputs & Group & Warm & Scans & Leaf & Fields & Keep).
exists after,last;split;[exact Kept|];split;[exact At|split;[exact E|split;[exact Exit|split;[exact Cur|]]]].
refine(conj Child(conj Msg(conj Layout(conj Packet(conj Slot(conj Env(conj Handle(conj Inputs(conj Group(conj Warm(conj Scans(conj Leaf(conj Fields _))))))))))))).
destruct Tables as(hp & os & fs & ws & _ & _ & _ & L & R & Fence & _);split;[intros a Bound;apply Keep;lia|exact Keep].
Qed.
End Qz26ea.

Module Qz26eb.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem.
Import Qzebc Qze7d Qz155d Qzd77 Qz13e7 Qz1551 Qzd6b Qzd6a Qzd62 Qzeb7 Qzd8a Qzde9 Qz162 Qz4b9 Qz2a3 Qz797 Qz51 Qz1a3 Qz50 Qz1c8 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d.
Open Scope N_scope.
Local Opaque evaluate.

Import Qz1587 Qz1932 Qz197e Qz1980 Qz1981 Qz1982.
Import Qzd59 Qz2f5 Qz1d Qz29d Qz1a3 Qz7e.
(* P5 head seed: the prepared launch also inherits the globals of the depth result; the journal pointer and capacity are fixed after output_init. *)
Theorem prepared_owned_catalog_after_child_pair_g {F}(after finish final:state 64 F) child
bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
journal_child_exit false after finish final (ValWord child) ->
active_child finish child ->mapped finish ->memaddrs finish=memaddrs after ->be finish=be after ->
message_tables_owning finish bs tx msg fence first owns ->
withdrawal_catalog_before_pair finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
exists launch,reached process_child_tail after prepared launch /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),final) /\
active_child launch child /\
message_tables_owning launch bs tx msg fence first owns /\
withdrawal_catalog_before_pair launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\memory launch=memory finish /\globals launch=globals finish.
Proof.
intros Cover (launch & At & Data & Run) Child M Domain Byte Tables Catalog.
pose proof(f_equal fst Data:memory launch=memory finish)as Mem.
pose proof(f_equal snd Data:globals launch=globals finish)as Names.
assert(Dom:memaddrs launch=memaddrs finish)by(rewrite(reached_domain _ _ _ _ At);symmetry;exact Domain).
assert(Order:be launch=be finish)by(rewrite(Qz797.reached_byte_order _ _ _ _ At);symmetry;exact Byte).
pose proof Tables as(hp & old & fresh & warm & Ptr & Align & High & _).
assert(Top:heap_ptr_at launch hp)by(unfold heap_ptr_at;now rewrite Names).
assert(Frame:table_heap_frame finish launch hp hp).
{ constructor;try assumption;try lia;try now rewrite Names.
intros;now rewrite Mem. }
destruct(owned_catalog_heap_frame_pair finish launch hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover M Tables Catalog Frame
(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Names)
(f_equal(fun g=>FLOOKUP g(builder_index_name false))Names)
(f_equal(fun g=>FLOOKUP g(builder_index_name true))Names))as(Warm & Before).
exists launch;split;[exact At|split;[exact Run|split;[unfold active_child;now rewrite Names|]]].
exact(conj Warm(conj Before(conj Mem Names))).
Qed.

Lemma fixed_journal_pair {F}(start out x y:state 64 F) p q:
code start=guest_table ->reached Qz1d.entry_call start output_init out ->reached output_init out p x ->reached output_init out q y ->
FLOOKUP(globals x)(strlit "journal")=FLOOKUP(globals y)(strlit "journal") /\FLOOKUP(globals x)(strlit "journal_cap")=FLOOKUP(globals y)(strlit "journal_cap").
Proof.
intros C Out X Y;pose proof(path_code _ _ C _ _ Out)as Co.
destruct journal_globals_fixed as[(_ & CJ)(_ & CC)].
split.
- rewrite(proj2(reached_keeps_key _ _ CJ output_init out _ x Co ltac:(vm_compute;reflexivity) X)).
rewrite(proj2(reached_keeps_key _ _ CJ output_init out _ y Co ltac:(vm_compute;reflexivity) Y));reflexivity.
- rewrite(proj2(reached_keeps_key _ _ CC output_init out _ x Co ltac:(vm_compute;reflexivity) X)).
rewrite(proj2(reached_keeps_key _ _ CC output_init out _ y Co ltac:(vm_compute;reflexivity) Y));reflexivity.
Qed.
End Qz26eb.

Module Qz26ec.
Import Qz26d5.
Import Qz19a2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1570 Qz1574 Qz1576 Qz157e Qz14f7 Qz154e Qzd6a Qzd62 Qze77 Qz9e0 Qz4b9 Qz4c6 Qze7a Qzebc Qzec7 Qzec6 Qz1149 Qzdb Qz2e4 Qz4ab Qz5f5 Qz3a5 Qz2a3 Qzdfe Qz29d Qz60f Qz2a0 Qz50 Qz9ff Qz22 Qz1 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz2ff Qz1a3 Qz1586 Qz1587 Qz1588 Qz158c Qzd8a Qz437 Qz1c8 Qz797 Qzd6b Qzd77 Qzd68 Qz1562 Qze9c Qz1583 Qz1551 Qz183 Qze89 Qzebb Qz6de Qz941 Qz46.
Import Qz156d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz1575.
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
Import Qz1563 Qzd77 Qzd68 Qz156f Qz1558 Qz14f7 Qz154e Qzd6b Qzd6a Qzd62 Qzd86 Qzdcb Qzdc9 Qze77 Qzdfe Qze75 Qz5f5 Qz4d1 Qz3a5 Qz2a3 Qz4d6 Qz5fa Qz4d0 Qzc2c Qz159 Qz436 Qz29d Qz60f Qz2a0 Qz50 Qz1 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz2ff Qz1a3 Qz22 Qz437 Qzdb Qzde9 Qz46 Qz196 Qz9ff Qz1551 Qz183.
Import Qz156d.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).
Import Qz15b0 Qz1926 Qz192d Qz192e Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0 Qz26c1 Qz26c2 Qz192f Qz1930 Qz26c7 Qz26c8 Qz26c9 Qz26ca Qz26cb Qz26cc Qz26cd Qz26ce Qz26cf Qz26d0 Qz26d1 Qz250e Qz26c3 Qz197f Qz1982 Qz26c4 Qz26c5 Qz26c6.

(* Pair (account + storage index) version of PreparationCatalogFromProcess. *)

Import Qz67b Qz996 Qz26d4 Qz26d6 Qz26d8 Qz26df Qz26e0 Qz194b Qz1935.
(* P5 head seed: the tx record and the journal-target headers after the fresh call of sys, kept at x. *)
Definition fresh_keep_h {F}(sys x:state 64 F)(tx:word 64):=
forall m,evaluate(Qz996.fresh_tx_call,sys)=(None,m) ->txh_keep m x tx.
Import Qz26e8 Qz26ea Qz26eb Qz194f Qz1565 Qz2a0 Qz1c8 Qz1760 Qzebd Qzd57 Qz29d.
Theorem preparation_catalog_from_process_txh_rollback input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv (Publish:word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->word 64 ->N ->word 64 ->word 64 ->state 64 HostMemory.HostMemory ->state 64 HostMemory.HostMemory ->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog_pair sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
(exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
(exists address,empty_rollback_fields process tx log address) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
fresh_keep_h sys process tx /\
(forall m,evaluate(Qz996.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n msg) /\
reached body sys message_wrapper wrapper /\
evaluate(message_wrapper,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\
reached message_wrapper wrapper process_body process /\
evaluate(process_body,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys system_incorporate_then_mark before /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\
state_frame before=state_frame returned /\state_frame fin=state_frame last /\clock fin=clock last /\
lower<=clock mid /\
message_warm_order process msg /\has_word before(strlit "out")packet /\has_word process(strlit "msg")msg /\empty_message process msg te /\
storage_key_order bs tx /\w2n sponge_frontier<=w2n bs /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
active_block_transaction_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
active_message_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first /\
system_recipient_inputs process msg bs /\
withdrawal_catalog_before_pair process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot process msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
(exists target,has_word sys(strlit "target")target /\gas_cell process msg 24=Word target /\memory process target=memory sys target) /\
exists stop,
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
message_tables_owning process bs tx msg fence first owns /\
Publish tx log buf directory msg fence first floor packet stop mid returned) ->
exists after tailfin child msg before last packet tx log buf directory floor fence first target stop address,
empty_rollback_fields after tx log address /\fresh_keep_h sys after tx /\
has_word after(strlit "msg")msg /\message_warm_order after msg /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
reached body sys system_incorporate_then_mark before /\has_word before(strlit "out")packet /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\
state_frame fin=state_frame last /\clock fin=clock last /\
has_word sys(strlit "target")target /\sourceBase<=w2n target /\w2n target+24<=w2n bs /\
gas_cell after msg 24=Word target /\memory after target=memory sys target /\
system_builder_geometry sys bs tx arr buf floor /\
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(exists mid returned,state_frame mid=state_frame tailfin /\state_frame before=state_frame returned /\Publish tx log buf directory msg fence first floor packet stop mid returned) /\
(journal_child_exit false after after tailfin (ValWord child) /\
active_block_transaction_tables after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before_pair after bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(exists launch,reached process_child_tail after prepared launch /\launch_rollback_seed launch tx log address /\fresh_keep_h sys launch tx /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
active_child launch child /\
message_tables_owning launch bs tx msg fence first owns /\
withdrawal_catalog_before_pair launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg /\
(gas_cell launch msg 168=Word(n2w 1) \/memory launch target=memory after target))
\/ exists raised dispatch ended val finish post end_ code_value,
(raised=true ->evaluate(preparation,after)=(Some(panSem.Return(ValWord child)),tailfin)) /\
reached process_child_tail after dispatch_body dispatch /\
withdrawal_catalog_before_pair dispatch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot dispatch msg 152 first /\
reached dispatch_body dispatch after_dispatch_recipient_code post /\
evaluate(after_dispatch_recipient_code,post)=(preparation_outcome raised val,end_) /\
state_frame ended=state_frame end_ /\state_frame finish=state_frame ended /\
journal_child_exit raised after finish tailfin (ValWord child) /\
has_word post(strlit "msg")msg /\FLOOKUP(locals post)(strlit "rcode")=Some code_value /\
active_block_transaction_tables post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_catalog_before_pair post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\leaf_table_slot post msg 152 first /\
message_warm_handle post child msg /\
message_tables_owning post bs tx msg fence first owns /\
dispatch_catalog_after_address_copy_pair post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns /\
(raised=false ->
message_tables_owning finish bs tx msg fence first owns /\
withdrawal_catalog_before_pair finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
exists launch,reached process_child_tail after prepared launch /\launch_rollback_seed launch tx log address /\fresh_keep_h sys launch tx /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
active_child launch child /\
message_tables_owning launch bs tx msg fence first owns /\
withdrawal_catalog_before_pair launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg /\
(gas_cell launch msg 168=Word(n2w 1) \/memory launch target=memory after target)) /\
(raised=true ->
message_tables_owning tailfin bs tx msg fence first owns /\
withdrawal_catalog_before_pair tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
message_warm_order tailfin msg /\fresh_keep_h sys tailfin tx)).
Proof.
intros D start Out Site U P Cut Run S CellFit ProcessData.
assert(FreshRun:exists m,evaluate(Qz996.fresh_tx_call,sys)=(None,m)).
{ pose proof Run as R0;change(evaluate(transaction_with_catalog true,sys)=(Some(panSem.Return rv),fin))in R0;rewrite checked_transaction_fresh_prefix in R0.
destruct(returning_sequence Qz996.fresh_tx_call _ _ _ _ eq_refl R0)as(m & Fm & _);exists m;exact Fm. }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process & mid & child & msg & te & wrapper & returned & before & last & packet & tx & log & buf & directory & floor & fence & first
& (address & PFields) & JournalName & TxP & HdMsg & WSite & Wrap & PSite & Process & Before & Remain & WrapperFrame & Exit & Cl & Time & WarmProcess & Result & Name & Empty
& Order & Front & Floor & ArrBuf & Align & BufFit & G & Warm & Inputs & C & First & Builder & (target & Target & TargetWord & TargetRead) & stop & Reservation & Results).
set(owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Cover:forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)
by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached output_init out process_body process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:unpaired_releases_from Qz1d.entry_call start(lower+1))
by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia) Arenas)).
assert(Pn:saved_pair_words Qz1d.entry_call start(lower+1))
by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(process_open_preserves_owned_tx_rollback input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first (w2n fence) owns address
D Un Pn Cover (reached_trans _ _ _ _ _ _ Out At) Name Empty Reservation Inputs C PFields Process Time)
as(after & tailfin & AFields & TailAt & Tail & MidFrame & _ & Child & Msg & Layout & _ & Link & Env & Handle & Recipient & Ga & Wa & Ca & FirstChild & MessageFields & BeforeBlock & BelowMsg).
assert(TxAfter:fresh_keep_h sys after tx).
{ intros m Fm a H0;rewrite BelowMsg;[exact(TxP m Fm a H0)|].
destruct H0 as[In|Ha];[pose proof Warm as(h0 & o0 & f0 & w0 & _ & _ & _ & _ & TF0 & FM0 & _);destruct In;lia|exact(HdMsg m Fm a Ha)]. }
pose proof G as(hG & oG & fG & HG & _ & _ & _ & TxG & _).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt hG);lia).
pose proof(reached_trans _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.
assert(TargetAtChild:gas_cell after msg 24=Word target)by(rewrite MessageFields by lia;exact TargetWord).
assert(TargetBounds:sourceBase<=w2n target /\w2n target+24<=w2n bs).
{ destruct Recipient as(ptr & Low & High & To & _);rewrite TargetAtChild in To;injection To as <-;auto. }
pose proof AFields as(_ & _ & AZ & AJ & AC & _).
assert(WarmA:message_warm_order after msg).
{ change(w2n msg+176<=w2n(theWord(gas_cell after msg 152)) /\w2n(theWord(gas_cell after msg 152))+88<=w2n(theWord(gas_cell after msg 160))).
rewrite !MessageFields by lia;exact WarmProcess. }
exists after,tailfin,child,msg,before,last,packet,tx,log,buf,directory,floor,fence,first,target,stop,address;split;[exact AFields|];split;[exact TxAfter|];split;[exact Msg|];split;[exact WarmA|split;[exact JournalName|]].
split;[exact(reached_trans _ _ _ _ _ _ Body TailAt)|split;[exact Tail|split;[exact Before|split;[exact Result|]]]].
split;[exact Remain|split;[exact Exit|split;[exact Cl|]]].
split;[exact Target|split;[exact(proj1 TargetBounds)|split;[exact(proj2 TargetBounds)|split;[exact TargetAtChild|]]]].
split;[now rewrite BeforeBlock by(pose proof(proj2 TargetBounds);lia)|split;[exact Builder|]].
split.
{ exists mid,returned;exact(conj MidFrame(conj WrapperFrame Results)). }
destruct(system_prepare_dispatch_with_outcome_pair after tailfin child msg te bs pl rows n bo arr tx log buf cell directory floor fence first (w2n fence) owns
Ma Layout Link Env Recipient Handle Cover Wa Ca Tail)
as[Skip|(raised & dispatch & ended & val & finish & (Dispatch & Eval & End & Journal & Ev & Field & Recipients & W & Group & Gr & Catalog & FirstDispatch & FinishChild & JournalStable & (depth & Prep & Depth & DepthData & DepthDispatch & DispatchFrame)) & RaisedReturn)].
{ left;split;[exact Skip|split;[exact Ga|split;[exact Ca|]]].
destruct(prepared_owned_catalog_after_child_pair_g after after tailfin child bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover Skip (proj1(proj2 Layout)) Ma eq_refl eq_refl Wa Ca)
as(launch & AtLaunch & LaunchRun & ActiveChild & Tables & Bound & Memory & LNames).
assert(Fields:dispatch_startup_fields after after child msg).
{ destruct Recipient as(ptr & _ & _ & To & _ & CodeAt & Flag & _).
exact(conj Link(conj Flag(or_intror(eq_trans CodeAt(eq_sym To))))). }
assert(LJ:launch_journal_fields launch log).
{ destruct(fixed_journal_pair start out launch after _ _ (proj1 M) Out(reached_trans _ _ _ _ _ _ After AtLaunch) After)as(EJ & EC).
unfold launch_journal_fields;rewrite EJ,EC;split;[rewrite LNames;exact AZ|exact(conj AJ AC)]. }
assert(KL:fresh_keep_h sys launch tx)by(intros m Fm a In;rewrite Memory;exact(TxAfter m Fm a In)).
assert(LS:launch_rollback_seed launch tx log address).
{ destruct FreshRun as(m0 & Fm0).
exact(seed_from_after m0 after launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns address Cover Wa Ga AFields(TxAfter m0 Fm0)(KL m0 Fm0)(reached_domain _ _ _ _ AtLaunch) LJ). }
exists launch;split;[exact AtLaunch|split;[exact LS|split;[intros m Fm a In;rewrite Memory;exact(TxAfter m Fm a In)|split;[exact LaunchRun|split;[exact ActiveChild|split;[exact Tables|split;[exact Bound|]]]]]]].
split.
- unfold dispatch_startup_fields,gas_cell in *;now rewrite Memory.
- right;now rewrite Memory. }
right.
pose proof S as(_ & _ & _ & hp & dir & parts & records & zones & keybuf & top & _ & _ & _ & _ & _ & KeyEarly & _).
assert(DispatchTime:lower<=clock ended).
{ pose proof(reached_return_time _ _ _ _ TailAt)as T;rewrite Process,Tail in T;cbn[snd]in T.
pose proof(reached_return_time _ _ _ _ Dispatch)as E;rewrite Tail,Eval in E;cbn[snd]in E;lia. }
pose proof(proj1 Order)as KeyLow.
pose proof(reached_trans _ _ _ _ _ _ Body TailAt)as AtTail.
pose proof(reached_trans _ _ _ _ _ _ AtTail Dispatch)as AtDispatch.
assert(DispatchSlots:forall off,off<=168 ->dispatch_order dispatch(child+n2w off)%w).
{ intros off Fits;pose proof(reached_return_time _ _ _ _ TailAt)as TailTime;rewrite Process,Tail in TailTime;cbn[snd]in TailTime.
pose proof(evaluate_clock _ _ _ _ Tail)as TimeAfter.
apply(opened_slot_order_at_dispatch start after depth dispatch lower child _ M
(declaration_base _ _ _ D) Un Pn (reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ After Prep))
ltac:(lia) Layout Depth DepthData DepthDispatch).
destruct(frame_record_room child (proj1 Layout))as(High & Low);change scratchEnd with 2965299200 in High.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(DispatchSlots 168 (N.le_refl _))as SlotOrder.
destruct(system_dispatch_recipient_owned_txh input ctxt s0 k out sys dispatch ended raised val child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns
D Out (reached_trans _ _ _ _ _ _ After Dispatch) Site AtDispatch ltac:(rewrite Run;exact Cut)
(proj1 Layout) Ev Field Recipients W SlotOrder Order ltac:(lia) Front CellFit BufFit KeyEarly ltac:(lia)
Cover Gr Catalog (FirstDispatch(FirstChild First)) U P Eval DispatchTime)
as(post & end_ & code_value & Post & Continue & Return & Message & Code & New & NewCatalog & FirstPost & HandlePost & WarmPost & KeepOrder & TxRecip).
pose proof(path_mapped _ _ _ _ Ma (reached_trans _ _ _ _ _ _ Dispatch Post))as MapPost.
assert(TxPost:fresh_keep_h sys post tx).
{ intros m Fm.
refine(txh_trans m after post tx Fit(TxAfter m Fm)(txh_trans after dispatch post tx Fit(txh_mem after dispatch tx _)TxRecip)).
rewrite(f_equal (@memory _ _) DispatchFrame:memory dispatch=memory depth),(f_equal fst DepthData:memory depth=memory after);reflexivity. }
pose proof(dispatch_through_delegation_copy_txh post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns Cover MapPost Message (proj1 Layout) HandlePost New NewCatalog FirstPost WarmPost Continue)as Copy.
assert(Finished:raised=false ->
message_tables_owning finish bs tx msg fence first owns /\
withdrawal_catalog_before_pair finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
exists launch,reached process_child_tail after prepared launch /\launch_rollback_seed launch tx log address /\fresh_keep_h sys launch tx /\
evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\
active_child launch child /\
message_tables_owning launch bs tx msg fence first owns /\
withdrawal_catalog_before_pair launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
dispatch_startup_fields after launch child msg /\
(gas_cell launch msg 168=Word(n2w 1) \/memory launch target=memory after target)).
{ intro Normal;subst raised.
destruct(normal_dispatch_txh input ctxt s0 k out sys dispatch ended post end_ lower val
child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
CellFit BufFit KeyEarly ltac:(lia) ltac:(lia) Front Order D Out Site AtDispatch Post U P
ltac:(rewrite Run;exact Cut) DispatchTime (proj1 Layout) Ev Field Eval Return Cover Copy)as(Tables & Final & TxEnded).
assert(TablesFinish:message_tables_owning finish bs tx msg fence first owns).
{ change(message_tables_owning(state_frame finish)bs tx msg fence first owns).
now rewrite End. }
pose proof(withdrawal_catalog_before_same_frame_pair ended finish bs pl rows n bo arr tx log buf cell directory floor _ End Final)as CatalogFinish.
split;[exact TablesFinish|split;[exact CatalogFinish|]].
pose proof(path_mapped _ _ _ _ Ma Dispatch)as Md.
assert(Mf:mapped finish)by(change(mapped(state_frame finish));rewrite End;exact(mapped_preserved _ _ _ _ Eval Md)).
destruct(evaluate_invariants _ _ _ _ Eval)as(Domain & _ & Byte & _).
assert(Dom:memaddrs finish=memaddrs after).
{ change(memaddrs(state_frame finish)=memaddrs after);rewrite End;change(memaddrs ended=memaddrs after);rewrite Domain;exact(reached_domain _ _ _ _ Dispatch). }
assert(Bytes:be finish=be after).
{ change(be(state_frame finish)=be after);rewrite End;change(be ended=be after);rewrite Byte;exact(Qz797.reached_byte_order _ _ _ _ Dispatch). }
destruct(prepared_owned_catalog_after_child_pair_g after finish tailfin child bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns Cover Journal FinishChild Mf Dom Bytes TablesFinish CatalogFinish)
as(launch & AtLaunch & LaunchRun & ActiveChild & LaunchTables & LaunchCatalog & Memory & LNames).
assert(Cells:handler_frame_cells child).
{ apply constructor_cells;rewrite <-(proj2 Md);apply(scalar_frame_access dispatch child _ Md (proj1 Layout));[lia|reflexivity|lia|reflexivity]. }
pose proof(narrow_message_tables dispatch bs tx msg fence first owns _ Cover Gr)as WarmDispatch.
assert(LinkSlot:leaf_table_slot dispatch child 112 msg).
{ split;[exact(scalar_frame_access dispatch child 112 Md (proj1 Layout) ltac:(lia) eq_refl)|exact Field]. }
destruct(system_dispatch_startup_words input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first D (reached_trans _ _ _ _ _ _ Out Site) AtDispatch U P ltac:(rewrite Run;exact Cut)
Cells (proj1 Layout) LinkSlot W Recipients WarmDispatch Order Front SlotOrder (DispatchSlots 112 ltac:(lia)) Eval)
as(ChildPtr & Transfer & CodeField).
assert(SameOperand:gas_cell dispatch msg 104=gas_cell after msg 24).
{ destruct Recipient as(ptr & _ & _ & To & _ & CodeAt & _).
unfold gas_cell in *.
rewrite(f_equal (@memory _ _) DispatchFrame:memory dispatch=memory depth),
(f_equal fst DepthData:memory depth=memory after).
exact(eq_trans CodeAt(eq_sym To)). }
assert(Fields:dispatch_startup_fields after ended child msg).
{ destruct Recipients as(ptr & _ & _ & _ & _ & _ & Flag & _).
split;[exact ChildPtr|split;[exact(eq_trans Transfer Flag)|now rewrite <-SameOperand]]. }
assert(LJ:launch_journal_fields launch log).
{ destruct(fixed_journal_pair start out launch after _ _ (proj1 M) Out(reached_trans _ _ _ _ _ _ After AtLaunch) After)as(EJ & EC).
unfold launch_journal_fields;rewrite EJ,EC;split;[rewrite LNames;change(FLOOKUP(globals finish)(strlit "journal_n")=Some(ValWord(n2w 0)));rewrite JournalStable;exact AZ|exact(conj AJ AC)]. }
assert(KL:fresh_keep_h sys launch tx)by(intros m Fm a H0;rewrite Memory,(f_equal (@memory _ _) End:memory finish=memory ended);exact(txh_trans m post ended tx Fit(TxPost m Fm)TxEnded a H0)).
assert(LS:launch_rollback_seed launch tx log address).
{ destruct FreshRun as(m0 & Fm0).
exact(seed_from_after m0 after launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns address Cover Wa Ga AFields(TxAfter m0 Fm0)(KL m0 Fm0)(reached_domain _ _ _ _ AtLaunch) LJ). }
exists launch;split;[exact AtLaunch|split;[exact LS|split;[intros m Fm a H0;rewrite Memory,(f_equal (@memory _ _) End:memory finish=memory ended);exact(txh_trans m post ended tx Fit(TxPost m Fm)TxEnded a H0)|split;[exact LaunchRun|split;[exact ActiveChild|split;[exact LaunchTables|split;[exact LaunchCatalog|]]]]]]].
split.
- unfold dispatch_startup_fields,gas_cell in *;rewrite Memory,(f_equal (@memory _ _) End:memory finish=memory ended);exact Fields.
- assert(DispatchTarget:gas_cell dispatch msg 104=Word target)by(now rewrite SameOperand).
pose proof(system_dispatch_startup_operand input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first target D (reached_trans _ _ _ _ _ _ Out Site) AtDispatch U P ltac:(rewrite Run;exact Cut)
Cells (proj1 Layout) LinkSlot W Recipients WarmDispatch Order Front SlotOrder (DispatchSlots 112 ltac:(lia)) Eval Target DispatchTarget)as Operand.
unfold gas_cell in *;rewrite Memory,(f_equal (@memory _ _) End:memory finish=memory ended).
destruct Operand as[Disabled|Preserved];[now left|right].
rewrite Preserved,(f_equal (@memory _ _) DispatchFrame:memory dispatch=memory depth),
(f_equal fst DepthData:memory depth=memory after);reflexivity. }
assert(Exceptional:raised=true ->
message_tables_owning tailfin bs tx msg fence first owns /\
withdrawal_catalog_before_pair tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
message_warm_order tailfin msg /\fresh_keep_h sys tailfin tx).
{ intro Exn;subst raised.
destruct(exceptional_delegation_txh post end_ val child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns Cover MapPost Copy)as((Tables & Bound) & TxE).
pose proof(eq_trans End Return)as ToFinish.
destruct Journal as(handler & done_ & H & HandlerFrame & Handler & EndTail & Names & Snap).
pose proof(eq_trans HandlerFrame ToFinish)as FromCode.
assert(HandlerGroup:message_tables_owning handler bs tx msg fence first owns).
{ change(message_tables_owning(state_frame handler)bs tx msg fence first owns).
now rewrite FromCode. }
pose proof(withdrawal_catalog_before_same_frame_pair end_ handler bs pl rows n bo arr tx log buf cell directory floor _
FromCode Bound)as HandlerCatalog.
assert(HandlerChild:active_child handler child)
by(change(active_child(state_frame handler)child);now rewrite HandlerFrame).
assert(HandlerMsg:has_word handler(strlit "msg")msg)by(unfold has_word;now rewrite Names).
pose proof(reached_trans _ _ _ _ _ _ AtTail H)as AtHandler.
pose proof(reached_return_time _ _ _ _ AtHandler)as Clock;rewrite Run,Handler in Clock;cbn[snd]in Clock.
pose proof(evaluate_clock _ _ _ _ Handler)as BeforeHandler.
destruct(matched_handler_txh start handler done_ lower child bs pl rows n bo arr tx log buf cell directory floor msg fence first
(ValWord child) owns Cover M (declaration_base _ _ _ D) Un Pn (reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site AtHandler))
ltac:(lia) (proj1 Layout) HandlerChild HandlerMsg (Snap JournalStable) HandlerGroup HandlerCatalog Handler)
as(AfterHandler & AfterCatalog & TxH).
split.
- change(message_tables_owning(state_frame tailfin)bs tx msg fence first owns).
now rewrite EndTail.
- split;[exact(withdrawal_catalog_before_same_frame_pair done_ tailfin bs pl rows n bo arr tx log buf cell directory floor _ EndTail AfterCatalog)|].
split.
{ assert(OrderD:message_warm_order dispatch msg).
{ apply(warm_frame_slots after dispatch msg);[|exact WarmA].
intros i _;unfold gas_cell;rewrite(f_equal (@memory _ _) DispatchFrame:memory dispatch=memory depth),
(f_equal fst DepthData:memory depth=memory after);reflexivity. }
pose proof(exceptional_warm_order post end_ val bs tx msg fence first owns MapPost Message WarmPost Continue
(KeepOrder OrderD))as OrderE.
assert(OrderH:message_warm_order handler msg).
{ change(message_warm_order(state_frame handler)msg);now rewrite FromCode. }
change(message_warm_order(state_frame tailfin)msg);rewrite EndTail.
exact(handler_warm_order start handler done_ lower child msg (ValWord child) bs tx fence first owns
M (declaration_base _ _ _ D) Un Pn (reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site AtHandler))
ltac:(lia) (proj1 Layout) HandlerChild HandlerMsg (Snap JournalStable) HandlerGroup Handler OrderH). }
intros m Fm;exact(txh_trans m post tailfin tx Fit(TxPost m Fm)(txh_trans post end_ tailfin tx Fit TxE
(txh_trans end_ handler tailfin tx Fit(txh_frame end_ handler tx FromCode)(txh_trans handler done_ tailfin tx Fit TxH(txh_frame done_ tailfin tx EndTail))))). }
exists raised,dispatch,ended,val,finish,post,end_,code_value;split;[exact RaisedReturn|].
split;[exact Dispatch|split;[exact Catalog|split;[exact(FirstDispatch(FirstChild First))|]]].
split;[exact Post|split;[exact Continue|split;[exact Return|split;[exact End|split;[exact Journal|]]]]].
split;[exact Message|].
split;[exact Code|].
split;[exact New|].
split;[exact NewCatalog|].
split;[exact FirstPost|].
split;[exact HandlePost|].
split;[exact WarmPost|].
exact(conj(dispatch_copy_txh_forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Copy)(conj Finished Exceptional)).
Qed.
End Qz26ec.

Module Qz26ed.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1559 Qz155f Qz4d2 Qz4be Qz2a3 Qz3a5 Qz4d6 Qzd62 Qzde9 Qzd77 Qzd68 Qzeb7 Qzd6b Qz1557 Qz1551 Qz1562 Qz13e7 Qzdb Qz1 Qz50 Qz2ff Qz46 Qz17 Qz1d Qz19d Qz7e.
Open Scope N_scope.

Import Qz1563 Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf.

(* Pair (account + storage index) version of WrapperPacketReservation. *)

Import Qz155a Qz67b Qz46.

(* ordinary_wrapper_packet_reservation_pair also keeping the 72-byte transaction record from the process
   result to the wrapper result (frame_results writes only the result packet past msg+176). *)
Import Qz26e6 Qz1760 Qzebd.
(* P5 head seed: the packet reservation keeps the empty rollback fields too. *)
Import panProps.
Import finite_map.
Import Qz155f Qz155e Qz2a5 Qz3a4.

(* ordinary_wrapper_packet_reservation_txr also exporting the domain, byte order and every word outside the 96-byte packet window. *)
Theorem ordinary_wrapper_packet_keep {F}(s t:state 64 F)
msg ptr packet bs pl rows n bo arr tx log buf cell directory floor fence first owns address:
(forall b len,message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
mapped s ->has_word s(strlit "msg")msg ->allocated_region s msg ->
gas_cell s msg 24=Word ptr ->sourceBase<=w2n ptr ->
message_tables_owning s bs tx msg fence first owns ->
withdrawal_catalog_before_pair s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
empty_rollback_fields s tx log address ->
evaluate(message_wrapper,s)=(Some(panSem.Return(ValWord packet)),t) ->
exists en mid frame stop,
empty_rollback_fields en tx log address /\
reached message_wrapper s process_body en /\evaluate(process_body,en)=(Some(panSem.Return(ValWord frame)),mid) /\
has_word en(strlit "msg")msg /\table_heap_frame s en packet stop /\
message_tables_owning en bs tx msg fence first(add_interval owns packet stop) /\
withdrawal_catalog_before_pair en bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
(message_tables_owning mid bs tx msg fence first(add_interval owns packet stop) ->
withdrawal_catalog_before_pair mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
message_tables_owning t bs tx msg fence first(add_interval owns packet stop) /\
withdrawal_catalog_before_pair t bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\
(forall a,contained_word tx 72 a ->memory t a=memory mid a) /\
memaddrs t=memaddrs mid /\be t=be mid /\(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory mid a) /\
(forall k,List.In k startup_catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals mid)k).
Proof.
intros Cover M Msg Region Cell Low Tables Catalog Old Run.
destruct(ordinary_wrapper_result_path_keys8 s t msg ptr packet (proj1 M) Msg Region Cell Low Run)
as(en & mid & frame & post & last & stop & At & Body & ResultAt & Post & Out & Result & Final & Message & Room
& Layout & Span96 & Keys).
pose proof Layout as[Heap Top Align Span Bs Ts Dom Byte Keep].
pose proof(message_group_block_rows s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(proj2(active_catalog_older_frame_before_pair s en packet stop bs pl rows n bo arr tx log buf cell directory floor
(w2n fence) M Group Catalog Heap Top Align Span Dom Byte (fun a _=>Keep a) (fun key In=>Keys key ltac:(cbn in In|-*;tauto))))as Retained.
pose proof(reserve_message_buffer s en bs tx msg fence first packet stop owns Tables Heap Top Align
ltac:(lia) Bs Ts Dom Byte Keep)as Reservation.
exists en,mid,frame,stop;split.
{ exact(empty_rollback_fields_older_frame s en bs pl rows n bo arr tx log (BuilderKeyBuffer buf) packet address Group Heap Dom Keep (fun key In=>Keys key ltac:(cbn in In|-*;tauto)) Old). }
split;[exact At|split;[exact Body|split;[exact Message|split;[exact Layout|split;[exact Reservation|split;[exact Retained|]]]]]].
assert(AllKeep:forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory t a=memory mid a).
{ intros a Away.
change(memory(state_frame t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
rewrite(frame_results_avoid post last packet a(ValWord packet)(path_code _ _ (proj1 M) _ _ ResultAt)Out Away Result).
change(memory(state_frame post)a=memory(state_frame mid)a);now rewrite Post. }
assert(DomT:memaddrs t=memaddrs mid /\be t=be mid).
{ destruct(evaluate_invariants _ _ _ _ Result)as(D1 & _ & E1 & _);split.
- change(memaddrs(state_frame t)=memaddrs(state_frame mid));rewrite Final;first[rewrite<-Post|rewrite Post];
change(memaddrs last=memaddrs post);first[exact D1|exact(eq_sym D1)].
- change(be(state_frame t)=be(state_frame mid));rewrite Final;first[rewrite<-Post|rewrite Post];
change(be last=be post);first[exact E1|exact(eq_sym E1)]. }
assert(KeysT:(forall k,List.In k startup_catalog_keys ->FLOOKUP(globals t)k=FLOOKUP(globals mid)k)).
{ intros k K;pose proof result_catalog_keys as Check;rewrite forallb_forall in Check.
change(FLOOKUP(globals(state_frame t))k=FLOOKUP(globals(state_frame mid))k);rewrite Final;first[rewrite<-Post|rewrite Post];
change(FLOOKUP(globals last)k=FLOOKUP(globals post)k).
exact(full_globals_sound k _ (preserves_key_sound k 5) frame_results (Check k K) post last _ (path_code _ _ (proj1 M) _ _ ResultAt) Result). }
split;cycle 1.
{ split;[|exact(conj(proj1 DomT)(conj(proj2 DomT)(conj AllKeep KeysT)))].
intros a(Lo & Hi).
pose proof Tables as(h0 & os0 & fs0 & ws0 & H0 & _ & _ & _ & TxF & FM & MF & _).
change(memory(state_frame t)a=memory mid a);rewrite Final;change(memory last a=memory mid a).
assert(Away:forall i,i<96 ->a<>(packet+n2w i)%w).
{ intros i I E;subst a;rewrite frame_slot_offset in Hi,Lo by(pose proof(w2n_lt stop);lia);lia. }
rewrite(frame_results_avoid post last packet a(ValWord packet)(path_code _ _ (proj1 M) _ _ ResultAt)Out Away Result).
change(memory(state_frame post)a=memory(state_frame mid)a);now rewrite Post. }
intros Mt Mc.
assert(Pt:message_tables_owning post bs tx msg fence first(add_interval owns packet stop)).
{ change(message_tables_owning(state_frame post)bs tx msg fence first(add_interval owns packet stop));rewrite Post;exact Mt. }
pose proof(withdrawal_catalog_before_same_frame_pair mid post bs pl rows n bo arr tx log buf cell directory floor _ Post Mc)as Pc.
pose proof(wrapper_results_keep_catalog_pair post last packet (ValWord packet) bs pl rows n bo arr tx log buf cell directory floor
msg fence first (add_interval owns packet stop) packet (w2n stop-w2n packet) (fun b len Own=>or_introl(Cover b len Own))
(or_intror(conj eq_refl eq_refl)) (N.le_refl _) ltac:(lia)
(path_mapped _ _ _ _ M ResultAt) Out Room Pt Pc Result)as(Lt & Lc).
split.
- change(message_tables_owning(state_frame t)bs tx msg fence first(add_interval owns packet stop));rewrite Final;exact Lt.
- exact(withdrawal_catalog_before_same_frame_pair last t bs pl rows n bo arr tx log buf cell directory floor _ Final Lc).
Qed.
End Qz26ed.

Module Qz26ee.
Import Qz19a2.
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
Import Qz67b.
Import Qz1563 Qzd77 Qzd68 Qz156f Qz1558 Qz14f7 Qz154e Qzd6b Qzd6a Qzd62 Qzd86 Qzdcb Qzdc9 Qze77 Qzdfe Qze75 Qz5f5 Qz4d1 Qz3a5 Qz2a3 Qz4d6 Qz5fa Qz4d0 Qzc2c Qz159 Qz436 Qz29d Qz60f Qz2a0 Qz50 Qz1 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz2ff Qz1a3 Qz22 Qz437 Qzdb Qzde9 Qz46 Qz196 Qz9ff Qz1551 Qz183.
Import Qz156d.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz1570 Qz1926 Qz192d Qz192e Qz192f Qz1930 Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0 Qz26c1.

(* Pair (account + storage index) version of SystemCatalogAtProcess. *)

Import Qz26e2 Qz996 Qzde9 Qz162.

(* returning_system_catalog_at_reserved_process_with_journal_pair also exporting the transaction record
   keep from the process result to the wrapper result. *)
Import Qz26e3 Qz1935.
(* P5 head seed: the tx record and journal-target headers are kept to the process entry. *)
Import Qz26e5 Qz26e7 Qz1760 Qzebd Qzd57.
Import Qz26e8 Qz26ed.
Import finite_map.
Import Qz155e.

(* returning_system_catalog_at_reserved_process_txh_rollback exporting the wrapper's domain, byte order and every word outside the packet window. *)
Theorem returning_system_catalog_at_reserved_process_txh_packet input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog_pair sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists process mid frame msg te wrapper returned before last packet tx log buf directory floor fence first,
(exists address,empty_rollback_fields process tx log address) /\
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
(forall m,evaluate(Qz996.fresh_tx_call,sys)=(None,m) ->forall a,contained_word tx 72 a \/journal_header m tx a ->memory process a=memory m a) /\
(forall m,evaluate(Qz996.fresh_tx_call,sys)=(None,m) ->forall a,journal_header m tx a ->w2n a+8<=w2n msg) /\
reached body sys message_wrapper wrapper /\
evaluate(message_wrapper,wrapper)=(Some(panSem.Return(ValWord packet)),returned) /\
reached message_wrapper wrapper process_body process /\
evaluate(process_body,process)=(Some(panSem.Return(ValWord frame)),mid) /\
reached body sys system_incorporate_then_mark before /\
evaluate(system_incorporate_then_mark,before)=(Some(panSem.Return rv),last) /\
state_frame before=state_frame returned /\state_frame fin=state_frame last /\clock fin=clock last /\
lower<=clock mid /\
message_warm_order process msg /\has_word before(strlit "out")packet /\has_word process(strlit "msg")msg /\empty_message process msg te /\
storage_key_order bs tx /\w2n sponge_frontier<=w2n bs /\
w2n arr+128<=floor /\w2n arr+128<=w2n buf /\aligned 3 buf /\w2n buf+64<=w2n tx /\
active_block_transaction_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
active_message_tables process bs pl rows n bo arr tx log(BuilderKeyBuffer buf) msg fence first /\
system_recipient_inputs process msg bs /\
withdrawal_catalog_before_pair process bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
leaf_table_slot process msg 152 first /\
system_builder_geometry sys bs tx arr buf floor /\
(exists target,has_word sys(strlit "target")target /\gas_cell process msg 24=Word target /\memory process target=memory sys target) /\
exists stop,
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
message_tables_owning process bs tx msg fence first owns /\
(message_tables_owning mid bs tx msg fence first owns ->
withdrawal_catalog_before_pair mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
message_tables_owning returned bs tx msg fence first owns /\
withdrawal_catalog_before_pair returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\
(forall a,contained_word tx 72 a ->memory returned a=memory mid a) /\
memaddrs returned=memaddrs mid /\be returned=be mid /\(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory returned a=memory mid a) /\
(forall k,List.In k startup_catalog_keys ->FLOOKUP(globals returned)k=FLOOKUP(globals mid)k).
Proof.
intros D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qz22.declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(returning_system_catalog_at_wrapper_txh_rollback input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)
as(call & end_ & msg & tx & log & buf & directory & floor & fence & first & (address & AddrFit & LogFit & FZero & FJ & FCap & FSlot & FLeaf & FRoots) & JournalName & TxW & HdMsg &
CallSite & Wrap & Frame & Clock & Time & Msg & Front & Order & Floor & ArrBuf & Align & BufFit & G & Warm & C & First & Builder & target & Target & TargetLow & TargetNear & TargetWord & TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
pose proof(initialized_message_warm_order input ctxt s0 k call msg lower D Full U P Time Msg)as WarmCall.
destruct(system_message_target start call msg lower M Base Full U P Time Msg)as(ptr & Lo & Region & Field).
destruct(system_message_authorization input ctxt s0 k call msg lower D Full U P Time Msg)
as(te & _ & Gap & Sized & Link & Zero).
pose proof G as(h & old & fresh & _ & _ & _ & _ & _ & Bs & _).
pose proof(initialized_system_recipient_inputs input ctxt s0 k call msg lower bs D Full U P Time Msg Bs)as Inputs.
rewrite <-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ CallSite Wrap)
as(vs & pc & ls & rt & val & returned & last & Args & Lookup & E & R & Post & Tail & Exit & Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])
by(cbn[extra.OPT_MMAP eval];unfold has_word in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as <-.
pose proof(returning_bind_shape _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
destruct(shaped_one val Shape)as(packet & ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in * end.
assert(Message:has_word wrapper(strlit "msg")msg)by reflexivity.
set(owns:=message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
destruct(ordinary_wrapper_packet_keep wrapper returned msg ptr packet bs pl rows n bo arr tx log buf cell directory floor
fence first owns address (fun _ _ Own=>Own) Mw Message Region Field Lo Warm
(withdrawal_catalog_before_same_frame_pair call wrapper bs pl rows n bo arr tx log buf cell directory floor _ eq_refl C)
(conj AddrFit(conj LogFit(conj FZero(conj FJ(conj FCap(conj FSlot(conj FLeaf FRoots))))))) R)
as(process & mid & frame & top & Preserved & Process & Body & Name & Prefix & Reservation & Pc & Finish & TxKeep & KeepAll).
pose proof(frame_block_tables wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)packet top G Prefix)as Pg.
assert(TxProcess:forall m,evaluate(Qz996.fresh_tx_call,sys)=(None,m) ->forall a,contained_word tx 72 a \/journal_header m tx a ->memory process a=memory m a).
{ intros m Fm a0 In.
pose proof G as(h0 & old0 & fresh0 & Ptr0 & _ & _ & _ & TxFit0 & _).
pose proof(table_heap_before _ _ _ _ Prefix)as Pw.
assert(h0=packet)by(unfold Qz162.heap_ptr_at in Ptr0,Pw;change(FLOOKUP(globals call)(strlit "heap_ptr")=Some(ValWord packet))in Pw;rewrite Ptr0 in Pw;now injection Pw);subst h0.
pose proof Warm as(hW & oW & fW & wW & HW & _ & _ & _ & _ & _ & MF & FH & _).
assert(hW=packet)by(unfold Qz162.heap_ptr_at in Ptr0,HW;rewrite Ptr0 in HW;now injection HW);subst hW.
assert(Low0:w2n a0+8<=w2n packet)by(destruct In as[In|Ha];[destruct In;lia|pose proof(HdMsg m Fm a0 Ha);lia]).
rewrite(table_older_words _ _ _ _ Prefix a0 Low0).
exact(TxW m Fm a0 In). }
pose proof(frame_message_tables wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as W.
pose proof(message_before_frame wrapper process bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet top Warm Prefix)as Fit.
pose proof(system_recipient_inputs_frame wrapper process msg bs packet top Inputs Prefix Fit)as Recipients.
assert(FirstAtProcess:leaf_table_slot process msg 152 first).
{ destruct Prefix as [_ _ _ _ _ _ Domain _ Keep].
destruct First as [DomainOld CellOld];split;[now rewrite Domain|].
unfold gas_cell in *;rewrite Keep;[exact CellOld|].
rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTarget:gas_cell process msg 24=Word target).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
unfold gas_cell in *;rewrite Keep;[exact TargetWord|].
rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia. }
assert(AtTargetRead:memory process target=memory sys target).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
pose proof Warm as(hp & os & fs & ws & _ & _ & _ & BsFit & TxFit & Fence & _).
now rewrite Keep by lia. }
assert(Empty:empty_message process msg te).
{ destruct Prefix as [_ _ _ _ _ _ _ _ Keep].
split;[exact Sized|split;[exact Gap|]].
split;unfold gas_cell in *;rewrite Keep;first[assumption|rewrite frame_slot_offset by(pose proof(w2n_lt packet);lia);lia]. }
rewrite system_tail_shape in Post,Tail.
destruct(returning_sequence panLang.Skip _ _ _ _ eq_refl Tail)as(before & Skip & Remaining).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as Next.
rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(BodyTime:lower<=clock mid).
{ pose proof(reached_return_time _ _ _ _ Process)as T;rewrite R,Body in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Tail)as L;change(clock last<=clock returned)in L;lia. }
exists process,mid,frame,msg,te,wrapper,returned,
(set_var(strlit "out")(ValWord packet)(set_locals(locals call)returned)),last,packet,tx,log,buf,directory,floor,fence,first;split;[exists address;exact Preserved|];split;[exact JournalName|].
split;[exact TxProcess|split;[exact HdMsg|]].
assert(ExitFrame:state_frame fin=state_frame last)by(now rewrite Frame).
assert(ExitClock:clock fin=clock last)by lia.
split;[exact E|].
split;[exact R|].
split;[exact Process|].
split;[exact Body|].
split;[exact Next|].
split;[exact Remaining|].
split;[reflexivity|].
split;[exact ExitFrame|].
split;[exact ExitClock|].
split;[exact BodyTime|split].
{ refine(message_warm_order_frame wrapper process msg ltac:(pose proof(w2n_lt packet);lia) _ WarmCall).
destruct Prefix as[_ _ _ _ _ _ _ _ KeepPrefix];intros a [Lw Hw];apply KeepPrefix;lia. }
assert(TargetData:exists target,has_word sys(strlit "target")target /\gas_cell process msg 24=Word target /\
memory process target=memory sys target)by(exists target;exact(conj Target(conj AtTarget AtTargetRead))).
exact(conj(bind_same _ _ _)(conj Name(conj Empty(conj Order(conj Front(conj Floor
(conj ArrBuf(conj Align(conj BufFit(conj Pg(conj W(conj Recipients(conj Pc(conj FirstAtProcess
(conj Builder(conj TargetData(ex_intro _ top(conj Reservation(conj Finish(conj TxKeep KeepAll)))))))))))))))))))).
Qed.
End Qz26ee.

Module Qz26ef.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1570 Qz1574 Qz1576 Qz157e Qz14f7 Qz154e Qzd6a Qzd62 Qze77 Qz9e0 Qz4b9 Qz4c6 Qze7a Qzebc Qzec7 Qzec6 Qz1149 Qzdb Qz2e4 Qz4ab Qz5f5 Qz3a5 Qz2a3 Qzdfe Qz29d Qz60f Qz2a0 Qz50 Qz9ff Qz22 Qz1 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz2ff Qz1a3 Qz1586 Qz1587 Qz1588 Qz158c Qzd8a Qz437 Qz1c8 Qz797 Qzd6b Qzd77 Qzd68 Qz1562 Qze9c Qz1583 Qz1551 Qz183 Qze89 Qzebb Qz6de Qz941 Qz46.
Import Qz156d.
Open Scope N_scope.
Import Qz26e1.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz1575.
Import Qz15b0.
Import Qz15b1 Qz1926 Qz192d Qz192e Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0 Qz26c1 Qz26c2 Qz192f Qz1930 Qz26c7 Qz26c8 Qz26c9 Qz26ca Qz26cb Qz26cc Qz26cd Qz26ce Qz26cf Qz26d0 Qz26d1 Qz250e Qz26c3 Qz197f Qz1982 Qz26c4 Qz26c5 Qz26c6.

(* Pair (account + storage index) version of SystemCatalogPreparationOutcome. *)

Import Qz67b.

(* returning_system_catalog_preparation_outcome_pair also keeping the transaction record from the child
   tail result to the incorporation entry (the Publish step). *)
Import Qz26ec Qz26e8 Qz194f Qz1760.

Import Qz26ee Qz26ed.
Import finite_map.
Import Qz155e.

(* The Publish step from the child tail result to the incorporation entry keeps the domain, the byte order and every word outside the 96-byte packet window. *)
Theorem publish_packet_keep input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start output_init out ->reached output_init out body sys ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->
prior_withdrawal_catalog_pair sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists after tailfin child before packet,
reached body sys process_child_tail after /\evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord child)),tailfin) /\
reached body sys system_incorporate_then_mark before /\has_word before(strlit "out")packet /\
memaddrs before=memaddrs tailfin /\be before=be tailfin /\
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) /\
(forall k,List.In k startup_catalog_keys ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k).
Proof.
intros D start Out Site U U2 Cut Run S CellFit.
set(P:=fun (tx log buf directory msg fence first:word 64)(floor:N)(packet stop:word 64)(mid returned:state 64 HostMemory.HostMemory)=>
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(message_tables_owning mid bs tx msg fence first owns ->
withdrawal_catalog_before_pair mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->
message_tables_owning returned bs tx msg fence first owns /\
withdrawal_catalog_before_pair returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\
(forall a,contained_word tx 72 a ->memory returned a=memory mid a) /\
memaddrs returned=memaddrs mid /\be returned=be mid /\(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory returned a=memory mid a) /\
(forall k,List.In k startup_catalog_keys ->FLOOKUP(globals returned)k=FLOOKUP(globals mid)k)).
destruct(preparation_catalog_from_process_txh_rollback input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv P D Out Site U U2 Cut Run S CellFit
(returning_system_catalog_at_reserved_process_txh_packet input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U U2 Cut Run S CellFit))
as(after & tailfin & child & msg & before & last & packet & tx & log & buf & dir & floor & fence & first & target & stop & address & AF & TA & MsgA & WarmA & Journal & A & T & B & OutWord & R & Ef & Cl & Target & Lo & Hi & Op & Saved & Geo & (mid & returned & Mid & Frame & Result & _ & Dom & Byte & Keep & KeysR) & Cases).
exists after,tailfin,child,before,packet.
refine(conj A(conj T(conj B(conj OutWord _)))).
split;[|split;[|split]].
- change(memaddrs(state_frame before)=memaddrs(state_frame tailfin));rewrite Frame,<-Mid;exact Dom.
- change(be(state_frame before)=be(state_frame tailfin));rewrite Frame,<-Mid;exact Byte.
- intros a0 A0;change(memory(state_frame before)a0=memory(state_frame tailfin)a0);rewrite Frame,<-Mid;exact(Keep a0 A0).
- intros key K;change(FLOOKUP(globals(state_frame before))key=FLOOKUP(globals(state_frame tailfin))key);rewrite Frame,<-Mid;exact(KeysR key K).
Qed.
End Qz26ef.

Module Qz26f0.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d.
Import words.
Import panProps.
Import Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Import asm.
Import Qz34f Qz469 Qz7f Qz196 Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz4d0 Qz4ba Qz194 Qz19b.
Import Qz4d1 Qz4be.
Import Qz4d9.
Import Qz46c.
Import Qz17 Qz5f Qz72.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz5 Qz3 Qz7e Qz19d Qz2f4 Qz31f Qz320 Qz322 Qz2a3 Qz34e Qz1d Qz1a2 Qz51.
Import asm.
Import Qz34f Qz469 Qz7f Qz196 Qz1.
Import Qz46a Qz46b Qz2c9 Qz195 Qz191.
Import Qz46c.
Import Qz3e.
Import Qz4bf Qz2f4 Qz4da Qz4d1 Qz4be Qz431.

(* Determinism of lexical routes. *)
Import Qz17d5 Qz5f5 Qz10dd.

(* The incorporate-then-mark site is reached at most once inside one process_unchecked_system_transaction
   invocation: a relative lexical route with exclusions, then follows_det. *)
Example inc_closed:forallb(excluded_entry system_incorporate_site sys_allowed)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Fixpoint inc_check(ds:list lexical_edge)(p:prog 64):bool:=match ds,p with
|[],Seq a b=>system_incorporate_site p &&excludes_site system_incorporate_site sys_allowed a &&excludes_site system_incorporate_site sys_allowed b
|seq_first::r,Seq a b=>negb(system_incorporate_site p) &&excludes_site system_incorporate_site sys_allowed b &&inc_check r a
|seq_second::r,Seq a b=>negb(system_incorporate_site p) &&excludes_site system_incorporate_site sys_allowed a &&inc_check r b
|declaration_tail::r,Dec _ _ _ b=>negb(system_incorporate_site p) &&inc_check r b
|binding_tail::r,DecCall _ _ f _ b=>negb(system_incorporate_site p) &&sys_allowed f &&inc_check r b
|_,_=>false end.
Definition inc_route_edges:=spine_route system_incorporate_site(function_body guestFn_process_unchecked_system_transaction).
Example inc_route_checked:inc_check inc_route_edges(function_body guestFn_process_unchecked_system_transaction)=true /\
route_distinct inc_route_edges(function_body guestFn_process_unchecked_system_transaction)=true /\system_incorporate_site system_incorporate_then_mark=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem inc_sound {F} ds:forall p(s w:state 64 F) q,inc_check ds p=true ->code s=guest_table ->reached p s q w ->system_incorporate_site q=true ->
follows_route ds p s q w.
Proof.
induction ds as[|d r IH];intros p s w q Chk C R M.
- destruct p;cbn[inc_check]in Chk;try discriminate Chk.
repeat match goal with H:(_ && _)%bool=true |- _=>apply andb_true_iff in H as[?H1 ?H2] end.
destruct(reach_first _ _ _ _ R)as[(-> & ->)|(a & t & Step & More)];[split;reflexivity|exfalso].
pose proof(child_code _ _ _ _ C Step)as Ct.
inversion Step;subst;
match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _ |- _=>pose proof(excluded_reach _ _ inc_closed _ _ _ _ Ct Ex R0)as Bad;congruence end.
- destruct(reach_first _ _ _ _ R)as[(<- & <-)|(a & t & Step & More)].
{ exfalso;destruct d,p;cbn[inc_check]in Chk;try discriminate Chk;apply andb_true_iff in Chk as[Chk _];
repeat match type of Chk with(_ && _)%bool=true=>apply andb_true_iff in Chk as[Chk _] end;
apply negb_true_iff in Chk;congruence. }
pose proof(child_code _ _ _ _ C Step)as Ct.
destruct d,p;cbn[inc_check]in Chk;try discriminate Chk;
repeat match goal with H:(_ && _)%bool=true |- _=>apply andb_true_iff in H as[?H1 ?H2] end;
inversion Step;subst;
try(exfalso;match goal with E:Qz7e.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ inc_closed _ _ _ _ _ _ C E ltac:(eassumption))as Ex;
pose proof(excluded_reach _ _ inc_closed _ _ _ _ Ct Ex More)as Bad;congruence end);
try(exfalso;match goal with Ex:excludes_site _ _ ?a=true,R0:reached ?a _ _ _ |- _=>pose proof(excluded_reach _ _ inc_closed _ _ _ _ Ct Ex R0)as Bad;congruence end);
eexists;eexists;(split;[reflexivity|split;[eassumption|apply IH;[eassumption|exact Ct|exact More|exact M]]]).
Qed.
Theorem incorporate_site_unique {F}(sys w1 w2:state 64 F):code sys=guest_table ->
reached(function_body guestFn_process_unchecked_system_transaction)sys system_incorporate_then_mark w1 ->
reached(function_body guestFn_process_unchecked_system_transaction)sys system_incorporate_then_mark w2 ->w1=w2.
Proof.
intros C R1 R2;destruct inc_route_checked as(Chk & Dst & Mk).
exact(follows_det _ _ _ _ _ _ C Dst(inc_sound _ _ _ _ _ Chk C R1 Mk)(inc_sound _ _ _ _ _ Chk C R2 Mk)).
Qed.
End Qz26f0.

Module Qz26f1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz1570 Qz1574 Qz1576 Qz157e Qz14f7 Qz154e Qzd6a Qzd62 Qze77 Qz9e0 Qz4b9 Qz4c6 Qze7a Qzebc Qzec7 Qzec6 Qz1149 Qzdb Qz2e4 Qz4ab Qz5f5 Qz3a5 Qz2a3 Qzdfe Qz29d Qz60f Qz2a0 Qz50 Qz9ff Qz22 Qz1 Qz5 Qz3 Qz7e Qz19d Qz17 Qz1d Qz2ff Qz1a3 Qz1586 Qz1587 Qz1588 Qz158c Qzd8a Qz437 Qz1c8 Qz797 Qzd6b Qzd77 Qzd68 Qz1562 Qze9c Qz1583 Qz1551 Qz183 Qze89 Qzebb Qz6de Qz941 Qz46.
Import Qz156d.
Open Scope N_scope.
Import Qz26e1.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation body := (function_body guestFn_process_unchecked_system_transaction).

Import Qz1575.
Import Qz15b0.
Import Qz15b1 Qz1926 Qz192d Qz192e Qz1931 Qz1932 Qz1933 Qz1938 Qz1939 Qz193a Qz193b Qz1940 Qz197e Qz1980 Qz1981 Qz26bf Qz26c0 Qz26c1 Qz26c2 Qz192f Qz1930 Qz26c7 Qz26c8 Qz26c9 Qz26ca Qz26cb Qz26cc Qz26cd Qz26ce Qz26cf Qz26d0 Qz26d1 Qz250e Qz26c3 Qz197f Qz1982 Qz26c4 Qz26c5 Qz26c6.

(* Pair (account + storage index) version of SystemCatalogPreparationOutcome. *)

Import Qz67b.

(* returning_system_catalog_preparation_outcome_pair also keeping the transaction record from the child
   tail result to the incorporation entry (the Publish step). *)
Import Qz26ec Qz26e8 Qz194f Qz1760.

Import Qz26ee Qz26ed.

Import Qz26f0 Qz1143 Qz263e.
Import finite_map.
Import Qz155e.

(* The Publish keep transfers to any child-tail and incorporation witnesses of the same system body run. *)
Theorem publish_keep_transfer {F}(sys after tailfin before after2 tailfin2 before2:state 64 F)(child child2 packet packet2:word 64):
code sys=guest_table ->
reached body sys process_child_tail after ->evaluate(process_child_tail,after)=(Some(panSem.Return(ValWord child)),tailfin) ->
reached body sys system_incorporate_then_mark before ->has_word before(strlit "out")packet ->
reached body sys process_child_tail after2 ->evaluate(process_child_tail,after2)=(Some(panSem.Return(ValWord child2)),tailfin2) ->
reached body sys system_incorporate_then_mark before2 ->has_word before2(strlit "out")packet2 ->
memaddrs before2=memaddrs tailfin2 ->be before2=be tailfin2 ->
(forall a,(forall i,i<96 ->a<>(packet2+n2w i)%w) ->memory before2 a=memory tailfin2 a) ->
(forall k,List.In k startup_catalog_keys ->FLOOKUP(globals before2)k=FLOOKUP(globals tailfin2)k) ->
memaddrs before=memaddrs tailfin /\be before=be tailfin /\
(forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory tailfin a) /\
(forall k,List.In k startup_catalog_keys ->FLOOKUP(globals before)k=FLOOKUP(globals tailfin)k).
Proof.
intros Code A T B O A2 T2 B2 O2 D2 E2 K2 G2.
assert(Ea:after2=after)by exact(unique_system_preparation sys after2 after Code
(reached_trans _ _ _ _ _ _ A2(child_tail_preparation_site after2))(reached_trans _ _ _ _ _ _ A(child_tail_preparation_site after))).
subst after2;rewrite T in T2;injection T2 as Ec Et;subst tailfin2.
assert(Eb:before2=before)by exact(incorporate_site_unique sys before2 before Code B2 B);subst before2.
unfold has_word in O,O2;rewrite O in O2;injection O2 as Ep;subst packet2.
exact(conj D2(conj E2(conj K2 G2))).
Qed.
End Qz26f1.

Module Qz26f2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qzd6b Qz2692 Qz25eb Qz2691 Qz13e7 Qzd62 Qz14f3 Qzd68 Qz2673 Qz1a3f Qz1a27 Qz19b6 Qzf0b Qz67b Qz9fd Qz162.
Open Scope N_scope.
Import alignment.

Import Parameters.

(* Only arrays above the message need dynamic protection. If all the
   segments are still in the input prefix this premise is vacuous. *)
Definition scan_high_obligations {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) X sources item :=
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
(forall p k,scan_high_arrays msg item p k ->
(forall b len,scan_live_regions s sources b len ->segment_apart b len p k) /\
forall h ix,heap_ptr_at s h ->FLOOKUP(globals s)(builder_index_name false)=Some(ValWord(table_address ix)) ->
instance_ready s h ix ->forall b len,instance_segments ix b len ->segment_apart b len p k) /\
runtime_tables_owning s bs tx msg fence first(scan_high_arrays msg item) /\
registered_scan_with s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns
(fun h ps rs zs=>indexed_storage_scan_ownership X s dir packet h ps rs zs /\
forall p k,scan_high_arrays msg item p k ->catalog_protected_region ps rs zs p k).

Lemma scan_data_high {F}(s:state 64 F)ws bs pl rows n bo arr tx log buf cell dir floor msg fence first packet (stop:word 64) X sources item:
let owns:=add_interval(message_table_regions bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) packet stop in
indexed_storage_loop_state s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
scan_cache_data s ws bs pl msg X item ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
((exists p k,scan_high_arrays msg item p k) ->
scan_high_obligations s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item) ->
beacon_scan_body s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources.
Proof.
intros owns Loop Data Name Check.
refine(scan_data_entry s ws bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item Loop Data Name _ _).
- intros b len H;exact(proj1(Check(ex_intro _ b(ex_intro _ len H)))b len H).
- intros Hit;exact(proj2(Check Hit)).
Qed.
End Qz26f2.

Module Qz26f3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz2692 Qz25eb Qz13e7 Qz13e6 Qz1 Qz17 Qz7e Qz1967 Qzf0b Qz5 Qz67b Qz9fd Qz1d Qz19bc Qz1654 Qz1657 Qz162 Qz9f7 Qz4b Qzc31.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst guest_table.
Import lemmas.
Import alignment.
Import alignment.
Theorem scan_data_alloc {F}(initial s t:state 64 F)hp buf ret bs msg ix ws pl X item:
mapped initial ->base_addr initial=n2w sourceBase ->reached Qz1d.entry_call initial (index_record_alloc true) s ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->sourceBase<=w2n hp ->
88<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n buf ->w2n buf+64<=w2n msg ->w2n msg+176<=w2n hp ->
aligned 3 buf ->has_word s(strlit "kb")buf ->
scan_cache_data s ws bs pl msg X item ->witness_storage_cache s hp ws item ->
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address ix)) ->
table_bytes ix=60 ->instance_ready s hp ix ->
(forall b len,instance_segments ix b len ->w2n bs<=w2n b /\ segment_apart buf 64 b len) ->
apart_from(instance_segments ix)item ->
evaluate(index_record_alloc true,s)=(Some(panSem.Return ret),t) ->
scan_cache_data t ws bs pl msg X item /\ (forall top,heap_ptr_at t top ->w2n hp<=w2n top).
Proof.
intros M Base Root H Al Limit Low L PL B T MH Align K Data Cache Named Size Live Floor Gap Run.
set(Z:=fun (b:word 64) len=>(b=n2w 88 /\len=w2n bs-88) \/scan_high_arrays msg item b len).
assert(Valid:forall b n,Z b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n [(-> & ->)|(J & _)];[change(w2n(n2w 88:word 64))with 88;lia|].
destruct Cache as(_ & _ & _ & _ & Start & _ & Str & R).
exact(table_contents_segments s hp _ _ _ _ R Start Str b n J). }
assert(Work:forall b n,Z b n ->segment_apart b n buf 64).
{ intros b n [(-> & ->)|(_ & A)];[left;change(w2n(n2w 88:word 64))with 88;lia|right;lia]. }
assert(Index:storage_index_live s hp buf Z).
{ exists ix;refine(conj Named(conj Size(conj Live _))).
intros b len c w [[(-> & ->)|(J & _)]|(-> & ->)] S.
- left;change(w2n(n2w 88:word 64))with 88;pose proof(proj1(Floor c w S));lia.
- exact(apart_instances _ _ Gap b len c w J S).
- exact(proj2(Floor c w S)). }
assert(Entry:index_live_at hp buf Z s)by(exists hp;exact(conj H(conj Al(conj(conj(N.le_refl _)Limit)Index)))).
destruct(live_alloc initial (index_record_alloc true) s hp buf Z M Base Root Valid Work ltac:(lia) ltac:(lia) Align Low s t ret(reached_root _ _)K Entry Run)as(Final & Keep).
split.
2:{ intros top Ptr;destruct Final as(q & Q & _ & Grow & _).
unfold heap_ptr_at in Ptr,Q;rewrite Ptr in Q;injection Q as <-;lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
assert(Early:forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a A E;apply(Keep(n2w 88)(w2n bs-88)a);[left;auto|unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia]. }
destruct Data as(PW & Placed & Slot & Width & Older & Ready & Loc & High).
assert(Dz:scan_cache_data s ws bs pl msg Z item).
{ refine(conj PW(conj Placed(conj Slot(conj Width(conj Older(conj Ready(conj Loc _))))))).
intros b len J;now right. }
destruct(scan_cache_data_kept s t ws bs pl msg Z item L D Byte Keep Early Dz)
as(_ & New & S1 & _ & _ & R1 & _).
exact(conj PW(conj New(conj S1(conj Width(conj Older(conj R1(conj Loc High))))))).
Qed.
End Qz26f3.

Module Qz26f4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz2683 Qz2693 Qz2692 Qz25eb Qz67b Qz162 Qz165e Qz4b Qzc31.
Open Scope N_scope.

Lemma scan_data_prefix {F}(s t:state 64 F)ws bs pl msg X item h top:
88<=w2n pl ->w2n ws+40<=w2n bs ->
heap_ptr_at s h ->heap_ptr_at t top ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
scan_cache_data s ws bs pl msg X item ->witness_storage_cache s h ws item ->
scan_words s t bs msg item ->
scan_cache_data t ws bs pl msg X item /\witness_storage_cache t top ws item.
Proof.
intros L End Ptr Now G Data Cache (Dom & Byte & Early & Words & Grow).
pose proof Data as(PW & _ & _ & _ & _ & _ & Loc & High).
split.
- refine(scan_data_extend t ws bs pl msg (scan_high_arrays msg item) X item _ (fun b len J _=>High b len J)).
refine(scan_cache_data_kept s t ws bs pl msg _ item L Dom Byte _ Early
(scan_data_extend s ws bs pl msg X (scan_high_arrays msg item) item Data(fun b len J _=>J))).
intros b len a (J & A);exact(Words b len a J A).
- refine(witness_cache_segment_frame s t h top ws item Cache (Grow h top Ptr Now) Dom Byte G _).
intros b len a [(-> & ->)|J] C.
+ unfold contained_word in C;apply Early;lia.
+ destruct(Loc b len J)as[(P & E)|A].
* unfold contained_word in C;apply Early;lia.
* exact(Words b len a J A C).
Qed.
End Qz26f4.

Module Qz26f5.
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
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qzd6b Qz2686 Qz13e7 Qz13e6 Qzd62 Qz319 Qz3 Qz2f5 Qz437 Qzd68 Qz436 Qz22 Qz43d Qz17 Qz9e3 Qz2ff Qz60f Qz13d7 Qz31f Qz7e Qz50 Qzc77 Qz1a3 Qz67b Qz9fd Qz1d Qz13d8 Qz1aa0 Qz1454 Qz162 Qz4b.
Open Scope N_scope.

Import Qz1f31 Qz12f9 Qz1655 Qz2643 Qz2692 Qz25eb Qz20fc Qz19fe Qz9f7 Qz1f39 Qzc31.

Theorem scan_miss_index input ctxt s0 k sys s t bs pl msg hp nib lower ret ws item X st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz1d.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
reached (function_body guestFn_process_unchecked_system_transaction)sys after_storage_mark s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
heap_ptr_at s hp ->aligned 3 hp ->sourceBase<=w2n hp ->w2n hp<=w2n heap_limit ->
FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n msg ->w2n msg+176<=w2n hp ->
FLOOKUP(globals s)(builder_index_name true)=Some(ValWord(table_address st)) ->
instance_ready s hp st ->(forall b len,instance_segments st b len ->w2n bs<=w2n b) ->
witness_cache_after_workspaces start ws ->witness_storage_cache s hp ws item ->
scan_cache_data s ws bs pl msg X item ->apart_from(instance_segments st)item ->
evaluate(after_storage_mark,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
exists top next,heap_ptr_at t top /\aligned 3 top /\w2n hp<=w2n top<=w2n heap_limit /\
FLOOKUP(globals t)(builder_index_name true)=Some(ValWord(table_address st)) /\
instance_ready t top st /\apart_from(instance_segments st)next /\
witness_storage_cache t top ws next /\scan_cache_data t ws bs pl msg (read_mark_regions s t X) next.
Proof.
intros Decl start Sys At U Pair H Al Low Limit Nib NB SB Bs BM MH Named Live Floor Work Ready
(PW & Placed & _ & _ & _ & _ & Loc & High) Gap Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Decl)(declaration_domain guestAst _ s0 Decl)).
pose proof(declaration_base _ _ _ Decl)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(returning_marked_heap_floor after_storage_mark s t(w2n hp)ret (proj1 Ms) eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(top & P & Span).
assert(Range:heap_in_range s)by(exists hp;split;[exact H|exact(conj Low(conj Limit Al))]).
destruct(heap_run_post Qz1d.entry_call start 0 (proj1 M) Base(source_release_marks start M Base)(after_storage_mark,s)Root eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(other & Ptr & _ & _ & Al').
unfold heap_ptr_at in P;rewrite P in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
destruct(scan_cache_miss input ctxt s0 k sys s t lower hp ws item ret pl bs msg X Decl Sys At U Pair Work H Ready Bs Limit PW BM MH Placed Loc High Run Time)
as(Pt & h & next & Hp & New & Locations & Carry & Updated).
unfold heap_ptr_at in Hp;rewrite P in Hp;injection Hp as <-.
destruct Live as(BaseSt & W & Wide & Live).
pose proof(table_contents_segments s hp _ _ _ _ Live BaseSt Wide)as Bounds.
exists top,next;refine(conj P(conj Al'(conj Span(conj _ (conj _ (conj(Carry _ Gap Bounds)(conj New _))))))).
- rewrite(run_keeps_key _ _(proj1 storage_index_global_closed)(after_storage_mark,s)(proj1 Ms)ltac:(vm_compute;reflexivity) _ _ Run);exact Named.
- refine(conj BaseSt(conj W(conj Wide _))).
refine(table_contents_frame s t hp top _ _ _ (table_lanes st)_ Live(proj1 Span)W eq_refl D Byte _).
pose proof(cache_sites_from_owned_storage input ctxt s0 k sys s hp ws item lower _ Decl Sys At U Pair H Limit Work Ready Gap ltac:(rewrite Run;exact Time))as Sites.
intros b len a Part C;pose proof(Bounds b len Part);pose proof(Floor b len Part);pose proof C as(L & E).
apply(storage_suffix_input_word input ctxt s0 k sys s t ret nib hp a lower (instance_segments st) Decl Sys At U Pair H Limit Nib ltac:(lia) ltac:(lia));[exists b,len;auto|exact Sites|exact Run|exact Time].
- destruct New as(_ & Slot & Width & Older & R).
exact(conj PW(conj Pt(conj Slot(conj Width(conj Older(conj(ex_intro _ top R)(conj Locations Updated))))))).
Qed.
End Qz26f5.

Module Qz26f6.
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
Import Qz2692 Qz2693 Qz26f3 Qz26f4 Qz26f5 Qz2682 Qz2685 Qz2683 Qz13e5 Qz3 Qz2f5 Qz19fe Qz1 Qz437 Qz436 Qz22 Qz2658 Qzea5 Qz17 Qz2ff Qz60f Qz13d7 Qz7e Qz9ff Qz12f9 Qz50 Qz1a3 Qz5 Qz67b Qz9fd Qz1d Qz9ae Qz165e Qz1657 Qz162 Qz1830 Qzc31.
Open Scope N_scope.

Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Local Opaque guest_table guestAst evaluate.
Theorem scan_data_return input ctxt s0 k sys en lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ws item st addr hp rv t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let root:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start root sys ->reached root sys index_body en ->
lower<=clock(snd(evaluate(root,sys))) ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
input_nibble_order start pl ->w2n sponge_frontier<=w2n pl ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=w2n arr ->
w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->
aligned 3 buf ->FLOOKUP(globals en)builder_key=Some(ValWord buf) ->
has_word en(strlit "addr")addr ->indexed_transaction_address en tx addr ->
scan_reservation en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop st item ->
scan_cache_data en ws bs pl msg X item ->heap_ptr_at en hp ->witness_storage_cache en hp ws item ->
w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->
evaluate(index_body,en)=(Some(panSem.Return rv),t) ->
exists next,scan_cache_data t ws bs pl msg (read_mark_regions en t X) next.
Proof.
intros D start root Sys At Time U Pair Nib Front PL B O A K Align KB Key ArgIx R Data Ptr Cache End Work Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Me.
pose proof(declaration_base _ _ _ D)as Base.
assert(L:88<=w2n pl)by(change(w2n sponge_frontier)with 2701132496 in Front;lia).
assert(BM:w2n buf+64<=w2n msg).
{ destruct R as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & Tf & Fm & _) & _);lia. }
refine(scan_completed_data en t ws bs pl msg X item addr buf rv Me L ltac:(lia) BM Data Key KB Run _).
intros u last Hit LocalK Ev E Cl.
pose proof(reached_trans _ _ _ _ _ _ Origin Hit)as Root.
assert(Prefix:forall p z h,reached index_body en p z ->heap_ptr_at z h ->scan_words en z bs msg item ->
scan_cache_data z ws bs pl msg X item /\witness_storage_cache z h ws item).
{ intros p z h Site H Words.
refine(scan_data_prefix en z ws bs pl msg X item hp h L End Ptr H _ Data Cache Words).
exact(proj2(reached_keeps_key _ _ (proj1 decoder_keeps_ws) index_body en p z (proj1 Me) ltac:(vm_compute;reflexivity) Site)). }
destruct(reserved_scan_path en u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr st item Me Key KB ltac:(lia) K ArgIx R Hit)
as[(R1 & Words)|(before & mid & val & Seen & (R1 & Words) & Mark & Exit)];
destruct R1 as(Named & Size & Live & Loc & Gap & Order & (h & os & fs & ws0 & H & Al & Lim & Bt & Tf & Fm & Mf & Fh & Bs & _) & _);
assert(Low:sourceBase<=w2n h)by(unfold sourceBase;change(w2n sponge_frontier)with 2701132496 in Front;lia);
assert(Floor:forall b len,instance_segments st b len ->w2n bs<=w2n b /\segment_apart buf 64 b len)
by(intros b len J;destruct(Order b len(or_introl J))as(A0 & _ & _ & Away);split;[lia|exact Away]).
- destruct(Prefix _ _ _ Hit H Words)as(DataU & CacheU).
destruct(scan_data_alloc start u last h buf rv bs msg st ws pl X item M Base Root H Al Lim Low L PL ltac:(lia) BM ltac:(lia)
Align LocalK DataU CacheU Named Size (Live h H) Floor Gap Ev)as(Final & _).
exists item;exact(scan_data_extend last ws bs pl msg X _ item Final(fun b len _ J=>or_introl J)).
- destruct(Prefix _ _ _ Seen H Words)as(DataB & CacheB).
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Site.
pose proof(initialized_system_nibble_origin input ctxt s0 k sys after_storage_mark before D Sys Site)as Eq.
pose proof Work as(_ & _ & _ & nib & N & _).
pose proof(Nib nib N).
pose proof(reached_return_time _ _ _ _ Site)as Clock;rewrite Mark in Clock;cbn[snd] in Clock.
destruct(scan_miss_index input ctxt s0 k sys before mid bs pl msg h nib lower val ws item X st D Sys Site U Pair H Al Low Lim
ltac:(now rewrite Eq) ltac:(lia) ltac:(lia) Bs ltac:(lia) ltac:(lia) Named (Live h H) (fun b len J=>proj1(Floor b len J))
Work CacheB DataB Gap Mark ltac:(lia))as(top & next & P & Al' & Grow & Name' & Live' & Gap' & WC & DM).
assert(Pu:heap_ptr_at u top)by(change(heap_ptr_at(state_frame u)top);rewrite Exit;exact P).
assert(Gu:globals u=globals mid)by exact(f_equal (@globals 64 _) Exit);rewrite <-Gu in Name'.
destruct(scan_data_alloc start u last top buf rv bs msg st ws pl (read_mark_regions before mid X) next M Base Root Pu Al' (proj2 Grow) ltac:(lia) L PL ltac:(lia) BM ltac:(lia)
Align LocalK (scan_data_frame mid u ws bs pl msg _ next L Exit DM)(witness_cache_frame_eq mid u top ws next Exit WC)
Name' Size (Qz1657.ready_frame mid u top st Exit Live') Floor Gap' Ev)as(Final & G).
exists next;refine(scan_data_extend last ws bs pl msg _ _ next Final _).
intros b len _ [J|(J & Wide & From & To)];[now left|right].
split;[exact J|split;[exact Wide|split]].
+ intros q Q;exact(N.le_trans _ _ _ (proj2(proj2(proj2(proj2 Words)))q h Q H)(From h H)).
+ intros q Q;apply(N.le_trans _ _ _ (To top P));apply G.
change(heap_ptr_at(state_frame last)q);rewrite <-E;exact Q.
Qed.
End Qz26f6.

Module Qz26f7.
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
Import Qzd6b Qz2692 Qz26f6 Qz2679 Qz2691 Qz268e Qz268b Qz268c Qz13e5 Qzd62 Qz266e Qz3 Qz19fe Qz1 Qzd68 Qz436 Qz2671 Qz1a3f Qz2658 Qzdfe Qz60f Qz7e Qzefa Qz5 Qz1d Qz1a11 Qz1a40 Qz211a Qz1444 Qz1830 Qzc31.
Open Scope N_scope.

Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Abbreviation index_body := (function_body guestFn_idx_start_storage).
Local Opaque guest_table guestAst evaluate.
Lemma scan_data_geometry {F}(en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item:
FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->
scan_cache_data en ws bs pl msg X item ->
beacon_scan_body en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
scan_cache_geometry en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item.
Proof.
intros Name (_ & _ & (_ & Slot) & _ & _ & (h & Live) & _) (w & r & Geometry).
assert(Ready:exists top,witness_storage_cache en top w r).
{ destruct Geometry as[(_ & W)|( (top & _ & W) & _)];[exists bs|exists top];exact W. }
destruct Ready as(top & N & (_ & SlotR) & _ & _ & R).
rewrite Name in N;injection N as <-.
assert(item=r).
{ apply(reusable_address_unique en h top item r(fresh_instance_is_reusable _ _ _ Live)(fresh_instance_is_reusable _ _ _ R)).
rewrite Slot in SlotR;now injection SlotR. }
now subst r.
Qed.
End Qz26f7.

Module Qz26f8.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Parameters.
Import alignment.
Import Qzd6b Qz13e7 Qzd5f Qzdb Qz18b6 Qzc30 Qzefa Qz843 Qz175c Qz1758 Qz1a0e Qzdea Qzd6c Qz1642 Qzf0b Qz1a34 Qz67b Qz9fd Qz266f Qz1a40 Qz2645 Qz2650 Qz6b0 Qz162 Qz1444 Qz18b3.
Open Scope N_scope.
Import Qz268e Qz1a3f Qz1a11 Qz1654 Qz19b6 Qz50 Qz46 Qz11fa Qz1a22 Qz19a2.
Import Qz1e5b.
Lemma scan_headers_frame {F}(s t:state 64 F)msg:
state_frame t=state_frame s ->scan_headers s msg ->scan_headers t msg.
Proof.
intros E H hp ix P N R.
change(heap_ptr_at(state_frame t)hp)in P;change(instance_ready(state_frame t)hp ix)in R.
change(FLOOKUP(globals(state_frame t))(builder_index_name true)=Some(ValWord(table_address ix)))in N.
rewrite E in P,N,R;destruct(H hp ix P N R)as(A & M & W).
split;[change(protected_warm_headers(state_frame t)msg ix);rewrite E;exact A|split;[exact M|]].
intros ws q Bind J Q.
change(List.Forall2(represents_block_row(state_frame t)msg)message_access_rows ws)in Bind.
rewrite E in Bind;exact(W ws q Bind J(reusable_ready_frame t s hp q(eq_sym E)Q)).
Qed.

Lemma scan_headers_at_mid {F}(s:state 64 F)msg dir buf:
named_storage_index_span s dir buf ->w2n buf<=w2n msg ->message_warm_order s msg ->scan_headers s msg.
Proof.
intros Span B (M & K) hp ix H N R;split;split.
- intros p w S;right;pose proof(Span hp ix H N R p w S);lia.
- intros ws q Bind J p w S;right;pose proof(Span hp ix H N R p w S).
pose proof(warm_header_after_message s msg ws Bind M K q J);lia.
- intros p w S;right;pose proof(Span hp ix H N R p w S);lia.
- intros ws q Bind J Q b n p w I S;right;pose proof(Span hp ix H N R p w S).
pose proof(warm_header_after_message s msg ws Bind M K q J);pose proof(reusable_table_start s hp q b n Q I);lia.
Qed.

Lemma scan_message_words {F}(s t:state 64 F)msg:
w2n msg+176<=dimword 64 ->
(forall a,contained_word msg 176 a ->memory t a=memory s a) ->
forall spec,List.In spec message_access_rows ->gas_cell t msg(record_offset spec)=gas_cell s msg(record_offset spec).
Proof.
intros Fit W spec [<-|[<-|[]]];unfold gas_cell;apply W;unfold contained_word;cbn[record_offset];rewrite frame_slot_offset by lia;lia.
Qed.

Lemma scan_headers_kept {F}(u v:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X:
owns_kept X u v ->
indexed_storage_loop_state u bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->
account_scan_workspace u bs tx buf arr msg owns X ->
FLOOKUP(globals v)(builder_index_name true)=FLOOKUP(globals u)(builder_index_name true) ->
scan_headers u msg ->scan_headers v msg.
Proof.
intros Keep(Initial & Cov & _ & _)(_ & _ & _ & _ & Cover)Nt P hp' ix H' G' I'.
destruct Initial as(Runtime & hu & parts & records & zones & o0 & f0 & ix0 & Hu & Dir & B0 & T0 & G0 & Strong & Span & Name & Width & Start & Ready & Rest).
destruct Rest as(_ & _ & _ & _ & _ & _ & (_ & _ & st & Nx & Size & Rst & Cst) & _).
assert(Eix:ix=st).
{ apply(unchanged_row_header_identity u v hu hp' st ix(fresh_instance_is_reusable u hu st Rst)(fresh_instance_is_reusable v hp' ix I')).
- rewrite Nt,Nx in G';unfold ValWord in G';congruence.
- intros a C;exact(Keep _ _ a(Cov hu st Hu Nx Rst _ _ (or_introl(conj eq_refl eq_refl))) C). }
subst ix.
destruct(P hu st Hu Nx Rst)as((M & W) & _ & Whole).
destruct(runtime_group_snapshot u bs tx msg fence first hu owns Runtime Hu)as(os & fs & ws & Bl & Tr & Warm & Gr & _).
pose proof Runtime as(h1 & o1 & f1 & w1 & Ph1 & _ & Max & BsFit & TxFit & FM & MF & FH & _).
assert(WordEq:forall a,contained_word msg 176 a ->memory v a=memory u a).
{ intros a C;destruct(Cover hu os fs ws Hu Bl Tr Warm Gr a(or_intror(or_intror(or_introl C))))as(b & n & Xb & D);exact(Keep b n a Xb D). }
split;split;[exact M| |exact M|].
intros warm q Bind J b len S.
destruct(bound_row_address_origin u v msg _ _ _ Warm Bind
(scan_message_words u v msg ltac:(pose proof(w2n_lt h1);lia) WordEq)q J)as(r & I & E).
rewrite E;exact(W ws r Warm I b len S).
intros warm q Bind J Q b len p w Iq S.
destruct(bound_row_address_origin u v msg _ _ _ Warm Bind
(scan_message_words u v msg ltac:(pose proof(w2n_lt h1);lia) WordEq)q J)as(r & I & E).
assert(InR:List.In r((os++fs)++ws))by(apply in_or_app;now right).
pose proof(proj1(proj1 Gr r InR))as R.
assert(q=r).
{ apply(unchanged_row_header_identity u v hu hp' r q R Q E).
intros a C;destruct(Cover hu os fs ws Hu Bl Tr Warm Gr a
(or_intror(or_intror(or_intror(ex_intro _ r(ex_intro _ (table_address r)(ex_intro _ 88
(conj InR(conj(or_introl(conj eq_refl eq_refl))C)))))))))as(z & k & Jz & D).
exact(Keep z k a Jz D). }
subst q;exact(Whole ws r Warm I R b len p w Iq S).
Qed.
End Qz26f8.

Module Qz26f9.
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
Import Qz2565 Qz2226 Qz2566 Qz2217 Qz25d4 Qzd62 Qz3 Qz2da Qz1bf Qz46 Qze5 Qzd8a Qzd57 Qz17 Qz90 Qz2ff Qzef9 Qz31f Qz7e Qz9ff Qz50 Qz5 Qz100d.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table dispatcher guestAst.

Section Layout.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>destruct_layout_step s x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

Definition band_sites main (start:state 64 F) lower ws:Prop:=
forall h site f args x body ls rt v z,reached main start opcode h ->state_frame h=state_frame s ->
List.In f destruct_writers ->lreach opcode h site x ->calls_here site f args ->Step x ->
Qz7e.entry_call x f args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->setter_band x z ws bs.

Theorem destruct_tree_band main (start t:state 64 F) lower ev rec ws:
mapped start ->startup_stack s ev rec ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
frame_record ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n bs<=scratchStart ->lower<=clock(snd(evaluate(main,start))) ->
destruct_sites s bs pl rows n bo arr tx log buf address msg fence first lo kb main start lower ->
band_sites main start lower ws ->
evaluate(frame_dispatch_call,s)=(None,t) ->setter_band s t ws bs.
Proof.
intros Map Live Site Fetch Fe Gap Lo Roof Time Writers Keep Call q Lq Hq.
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(Outside:handler_outside ev rec q).
{ pose proof Fe as(Base & End & _).
change(w2n ev+280<=2965299200)in End.
split;[intros i I Eq|intro Eq];apply(f_equal w2n)in Eq;
rewrite frame_slot_offset in Eq by(change(dimword 64)with 18446744073709551616;try cbn in I;lia);
[cbn in I|];lia. }
refine(proj2(simple2_word_dispatch 255 (or_intror(or_introl eq_refl)) main start s t ev rec q
Live Site Fetch M Fe Gap Outside _ Call)).
intros h y r Hit Eq Run Good.
pose proof(N.le_trans _ _ _ Time(reached_return_time _ _ _ _ Hit))as End;rewrite Run in End.
assert(Ev:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact(proj1 Live)).
set(P:=fun x:state 64 F=>Step x /\memory x q=memory s q).
enough(Done:P y)by exact(proj2 Done).
refine(destruct_flow h y ev P r lower (path_mapped _ _ _ _ Map Hit) Ev Fe _ _ _ Run Good End).
- intros x z _ Move (Old & Q);split.
+ exact(layout_move s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After x z Move Old).
+ exact(eq_trans(proj2(proj2(proj2 Move))q ltac:(lia)) Q).
- intros site f args x p ls rt v z Name At Here (Old & Q) En Eval Bound;split.
+ exact(Writers h site f args x p ls rt v z Hit Eq Name At Here Old En Eval Bound).
+ exact(eq_trans(Keep h site f args x p ls rt v z Hit Eq Name At Here Old En Eval Bound q Lq Hq)Q).
- split;[|exact(f_equal(fun x:state 64 F=>memory x q)Eq)].
apply(layout_same s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s h Eq).
intros w item L _ _ Rows Cache;exact(conj Rows Cache).
Qed.
End Layout.
End Qz26f9.

Module Qz26fa.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.

Import panSem panProps.
Import Ast.

Import SourceSemantics.
Import Qz1cba Qz20b5 Qz2565 Qz2589 Qz2104 Qz1f40 Qz1a44 Qz21b1 Qz21b3 Qz20fe Qz2430 Qz1f41 Qzd62 Qz3 Qz436 Qz1bf Qzd8a Qz1ba9 Qzd57 Qz1ad0 Qz17 Qz2a3 Qz60f Qz7e Qz1a3 Qz5 Qz1d.
Import Qz2100 Qz25ef.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Definition cache_placement_step {F}(s t:state 64 F)bs:=
forall ws item,live_cache s ws item ->cache_placed s ws bs ->cache_placed t ws bs.

Theorem destruct_storage_step input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
reached Qz1d.entry_call start main sys ->reached main sys driver head ->reached driver head frame_dispatch_call s ->
lower<=clock(snd(evaluate(main,sys))) ->
layout_funding start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n sponge_frontier<=w2n bs ->eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
evaluate(frame_dispatch_call,s)=(None,t) ->w2n log+journal_bytes<=w2n tx ->
w2n bs+80<=w2n log ->joint_live bs pl rows n bo arr tx log builder msg fence first s ->
head_orders msg tx s ->readable_launcher bs tx msg fence first s ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
cache_placement_step s t bs ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
storage_layout start t bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Orders (Loc & Marks & _) Good Keep Layout.

destruct(layout_funded_frame start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo
M Base U P Root Path At Time AtHead)as(Arena & Copy & root & stack & ev & rec & tail & l & N & X & C & Buf).
pose proof(proj1(proj1 X))as(E & R & _).
destruct Joint as(Ix & (child & r & aa & ak & Fr & Lo & Sep & (E' & R' & _) & L) & _).
unfold active_child in E,E';rewrite E in E';injection E' as <-.
rewrite R in R';injection R' as <-.
pose proof(proj1 L)as(hp & _ & _ & _ & _ & _ & Hi & BT & TF & FM & MF & FH & Bs & Ts & _).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(initialized_dispatch_key_order input ctxt s0 k s bs tx D (reached_trans _ _ _ _ _ _ Root Site) Bs Ts BT ltac:(lia))as Order.
pose proof(destruct_layout_preserved s bs pl rows n bo arr tx log buf address msg fence first lo kb
input ctxt s0 k sys t lower root stack ev rec tail l aa ak D Root Site U P Time Floor Before After Orders Marks Good Layout
(conj N(conj (conj X(conj C(fun _ _=>eq_refl)))(conj (conj (proj1(proj1 X)) L)Ix))) (Loc ev E) Order Fetch Call)as Step.
destruct(destruct_common_rows s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Good E)
as(ws & item & items & Placed & Gap0 & Common & Prefix).
destruct(Step ws item items Placed Gap0 Common Prefix)as(PostRows & PostCache).
destruct Layout as(w & row & _ & Work & PW & _ & Position & Original & _).
destruct(live_cache_unique s ws item w row (proj1 Prefix)(proj1 Original))as(-> & ->).
exists ws,item,items;exact(conj Work(conj PW(conj (Keep ws item (proj1 Prefix) Placed)
(conj Position(conj PostCache(conj (proj1 Gap0) PostRows)))))).
Qed.
End Qz26fa.

Module Qz26fb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1d6c Qz2567 Qz26f9 Qz2565 Qz2588 Qz2585 Qz2568 Qz257e Qz26fa Qz2569 Qz1a44 Qz21b1 Qz21b3 Qz20fd Qz242d Qz1f41 Qz1f42 Qzd62 Qzdb Qz3 Qz13d6 Qz436 Qz1bf Qz22 Qzd57 Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qz7e Qz12f9 Qz5 Qz1d.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

Section Sites.
Context (s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:S=>destruct_layout_step s x bs pl rows n bo arr tx log buf address msg fence first lo kb).

Theorem destruct_placement input ctxt s0 k sys t lower root stack ev rec tail l a b:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
reached Qz1d.entry_call start main sys ->reached main sys frame_dispatch_call s ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
head_orders msg tx s ->remaining_links s tx ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->evaluate(frame_dispatch_call,s)=(None,t) ->
(forall ws,88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->
band_sites s bs pl rows n bo arr tx log buf address msg fence first lo kb main sys lower ws) ->
cache_placement_step s t bs.
Proof.
intros D start main Sys Site U P Time Floor Before After Orders Marks Packet Layout B Loc Order Fetch Run Band ws item Live Placed.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Sys)as M.
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
pose proof(proj1(proj1(proj1(proj2 B))))as St.
pose proof Layout as(w & row & _ & Work & _ & _ & _ & Prefix & _).
destruct(live_cache_unique s ws item w row Live(proj1 Prefix))as(-> & ->).
apply(cache_placed_slab s t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
assert(Bounds:88<=w2n ws /\w2n ws+40<=w2n bs).
{ destruct Live as(hp & _ & _ & _ & Base & _ & (_ & Sl) & _ & A & _).
destruct Placed as(u & v & _ & tab & _ & _ & _ & _ & SlotWs & Bound & _).
unfold gas_cell in Sl;rewrite SlotWs in Sl;injection Sl as Id;rewrite Id in Bound.
change sourceBase with 2701131776 in Base;lia. }
assert(Roof:w2n bs<=scratchStart).
{ destruct Prefix as(_ & _ & _ & h & old & fresh & warm & (_ & _ & Max & BT & TF & FM & MF & FH & _) & _).
change(w2n h<=scratchStart)in Max;lia. }
intros q Lq Hq.
refine(destruct_tree_band s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After main sys t lower ev rec ws
M (proj1 St) Site Fetch Fr Gap (executing_stack_floor s ev rec St) Roof Time _ (Band ws (proj1 Bounds)(proj2 Bounds)Work) Run q ltac:(lia) Hq).
intros h site f args x body ls rt v z Hit Eq Name At Here Old En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct(head_transfer_rows start s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout (proj1(proj2(proj2(proj2 B)))) Orders Marks)as(Init & Journal).
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(destruct_warm_layout s bs pl rows n bo arr tx log buf address msg fence first lo kb Before After
h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Old).
- exact(destruct_alive_layout input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh At Here En Call Old).
- exact(destruct_getter_layout input ctxt s0 k sys h x z s root stack ev rec tail l a b site args body ls rt v lower kb
bs pl rows n bo arr tx log buf address msg fence first lo D Sys Hit U P Time Floor Before After Layout Mh Bh Eq Loc Order At Here En Call Bound Old).
- exact(destruct_move_layout input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(destruct_emit_layout input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
- exact(destruct_deletion_layout input ctxt s0 k address lo kb sys s h site args x body ls rt v z root stack ev rec tail l
bs pl rows n bo arr tx log buf msg fence first a b lower D Orders Marks Layout Packet Sys U P Before After M Site Fetch B Loc Order Floor Time
Init Journal Hit Eq At Here En Call Bound Old).
Qed.
End Sites.
End Qz26fb.

Module Qz26fc.
Import asm.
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
Import Qz1d6c Qz2565 Qz2233 Qz25d4 Qzd62 Qzdb Qz3 Qz1 Qzd91 Qz46 Qzd57 Qz17 Qz13a3 Qz2ff Qz2e4 Qz31f Qz7e Qzefa Qz1a70 Qz5 Qz67b Qz9fd Qz100d Qz25f4 Qz4b.
Open Scope N_scope.
Import ListNotations.
Local Opaque guest_table guestAst evaluate.
Import extra.

Import alignment.

Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(fun x:state 64 F=>destruct_layout_step o x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.

Lemma destruct_warm_band ws (h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:
mapped h ->bal_inv o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->
lreach opcode h site x ->calls_here site(strlit "warm_address")args ->
Qz7e.entry_call x(strlit "warm_address")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->88<=w2n ws ->w2n ws+40<=w2n bs ->setter_band x z ws bs.
Proof.
intros M B At Here En Run Low End.
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx & Addr & ->).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mx.
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in * end.
pose proof(bal_inv_frame o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)
as(N & Ix & LF & LH).
destruct(nested_frame_geometry _ _ _ N)as((Fr & _ & _) & _).
pose proof Fr as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n heap_limit<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n heap_limit)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act & _) & RM & (fl & Rows) & Links).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(Hp & Al & Lim & _).
pose proof(rebase_child_rows_to_runtime y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA & _ & Bytes & _ & Row & _ & _).
assert(S168:gas_cell y ev 168=Word(table_address a))by(rewrite TA;apply load_cell_word).
assert(S152:gas_cell y msg 152=Word(table_address a))by(rewrite TA,(proj1 Links);apply load_cell_word).
assert(Key:has_word y(strlit "addr")(ev+n2w 240)%w)by reflexivity.
pose proof Lay as(_ & _ & _ & BT & TF & FM & MF & FH & _ & _ & _ & _ & Warm & Gr & _).
inversion Warm as[|spec peer specs peers Pair Rest];subst warm.
pose proof Pair as((_ & Slot) & _).
change(gas_cell y msg 152=Word(table_address peer))in Slot.
assert(I:List.In peer((old++fresh)++(peer::peers))).
{ apply in_or_app;right;now left. }
rewrite S152 in Slot;injection Slot as Eq.
pose proof(reusable_address_unique y hp hp a peer (proj1 Row)(proj1(proj1 Gr _ I))Eq)as Id.
subst peer.
assert(Away:apart_from (fun c len=>c=(n2w 88:word 64) /\len=w2n bs+80-88)a).
{ intros c len d n0 (-> & ->) Seg;refine(proj2(proj1 Gr _ I)_ _ _ _ _ Seg).
left;left;right;right;right;right;right;split;reflexivity. }
intros q L U.
refine(warm_address_keeps_segment y z ev hp a _ v (n2w 88)(w2n bs+80-88) Mx Act
(conj (scalar_frame_access y ev 168 Mx Fr ltac:(lia) eq_refl) S168) Key(proj1 Row)Hp Lim Run
ltac:(now change(w2n(n2w 88:word 64))with 88)
ltac:(lia) ltac:(change(w2n(n2w 88:word 64))with 88;lia)
(proj1(apart_as_segments _ _)Away _ _ (conj eq_refl eq_refl)) q _).
unfold contained_word;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End Warm.
End Qz26fc.

Module Qz26fd.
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
Import Qz1e66 Qz1d6c Qz2565 Qz2437 Qz226a Qz24bd Qz242d Qz1a59 Qz25d4 Qz1f41 Qz260a Qz109f Qz1502 Qzd59 Qzd62 Qz3 Qz2f5 Qz1 Qz437 Qz436 Qz1bf Qz46b Qz22 Qz99a Qz1ebf Qzd57 Qzd06 Qzced Qz99b Qz17 Qzdfe Qz2ff Qz60f Qz9e5 Qz19d Qz31f Qz1db0 Qz7e Qz12f9 Qz50 Qz51 Qz1a3 Qz5 Qz1181 Qz100d Qz1d Qz9ec Qz6b7.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem move_packet_band ws input ctxt s0 k sys origin address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step origin y bs pl rows n bo arr tx log buf address msg fence first lo kb in
reached Qz1d.entry_call start main sys ->reached main sys move en ->
storage_layout start origin bs pl rows n bo arr tx log buf address msg fence first lo kb ->
unpaired_releases_from Qz1d.entry_call start lower ->saved_pair_words Qz1d.entry_call start lower ->
evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
readable_key bs tx msg fence first en sender ->separated_block_account_key bs recipient ->
88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces start ws ->setter_band en t ws bs.
Proof.
intros D start main builder Step Sys Site Layout U P Whole Cut Live Journal Sender Recipient SR RR Low Top Work.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct ProofBatch0086.Qz1db0.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good move_initialized Pro)as(q & st & Q & Init & Path).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(tail_transaction_floor input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
destruct journal_globals_fixed as((JStable & JK) & (CapStable & CK)).
rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as <-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ _ _ _ C (proj2 block_pointer_after_init) Path)),BG in B;injection B as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
destruct(initialized_storage_key_table input ctxt s0 k st D Init)as(sk & _ & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(initialized_tail_journal start st M (declaration_base _ _ _ D)Init)as(buf' & log' & stop & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(block_key_address block))by(apply block_key_above_record;lia).
assert(Order:storage_key_order block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(block_key_address block)))by(rewrite(proj2(reached_keeps_key _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(reached_keeps_key _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w journal_capacity)))by(rewrite(proj2(reached_keeps_key _ _ CK _ _ _ _ C CapStable Path));exact Cap).
exact(proj2(proj2(transfer_move_protected ws sys input ctxt s0 k en t v lower block pl rows n bo arr tx j builder msg fence first sender recipient
D Sys Site Low Top Work Live U P Whole Cut Sponge Sender Recipient SR (or_introl RR) Order Buf Before BeforeTx Log Cap0))).
Qed.

Theorem destruct_move_band ws input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
reached Qz1d.entry_call boot main start ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "move_ether")args ->
Qz7e.entry_call x(strlit "move_ether")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
88<=w2n ws ->w2n ws+40<=w2n bs ->witness_cache_after_workspaces boot ws ->setter_band x z ws bs.
Proof.
intros D boot main builder Step Layout Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Low Top Work.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(indexed_transfer_tables_same_data s h bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals _)Eq)(f_equal (@memaddrs 64 _)Eq)(f_equal (@be 64 _)Eq)Init)as Ih.
destruct(readable_move_input input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower
D Sys Hit U P Mh Eq (bal_inv_frame s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)
Loc Floor Order Time Ih At Here)as(Ix & key & Sender & SR & Recipient & RR & ->).
pose proof(lreach_reached _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")after_init_name opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(reached_keeps_key _ _ (proj2(proj1 journal_globals_fixed)) _ _ _ _ (proj1 Mh) Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs & Read & L & _).
cbn[extra.OPT_MMAP eval]in Read;unfold has_word in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as <-|discriminate].
assert(Fn:FLOOKUP guest_table(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(function_body guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.
exact(move_packet_band ws input ctxt initial k start s address lo kb lower y v z bs pl rows n bo arr tx log buf msg fence first key (ev+n2w 240)%w
D Sys (reached_trans _ _ _ _ _ _ Hit Into) Layout U P Call Bound
(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)
Jx eq_refl eq_refl (readable_key_keep x y bs tx msg fence first key (preserve_reservations_frame x y bs tx msg fence first eq_refl) SR) RR
Low Top Work).
Qed.
End Qz26fd.

Module Qz26fe.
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
Import Qz1d6c Qz2565 Qz2226 Qz2260 Qz2580 Qz21e7 Qz222b Qz21b3 Qz24c5 Qz242d Qz25d4 Qz1f41 Qz109f Qzd62 Qzdb Qz3 Qz2f5 Qz352 Qz436 Qz1bf Qz1b09 Qzd8a Qz22 Qzd57 Qz17 Qzdfe Qz13a3 Qz2ff Qz60f Qz31f Qz7e Qz50 Qz1a3 Qz5 Qz1181 Qz100d Qz1d.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem destruct_emit_band ws input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
reached Qz1d.entry_call boot main start ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "emit_transfer_log")args ->
Qz7e.entry_call x(strlit "emit_transfer_log")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Step x ->setter_band x z ws bs.
Proof.
intros D boot main builder Step Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).
pose proof(readable_emit_branch_covered input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(emit_site_branch h x site args At Here))as Prefix.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(watch_header s x ev l Slot (fun q W=>proj2(proj2(Prefix q (or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(declaration_domain guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(lreach_reached _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Mh) destruct_active Trail))Eh)as Ex.
destruct En as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(function_body guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in * end.

destruct(destruct_common_rows s bs pl rows n bo arr tx log buf address msg fence first lo boot ev kb Layout Good Ev)
as(w & item & L0 & Placed & Gap0 & Seed & Pref0).
destruct(Old w item L0 Placed Gap0 Seed Pref0)as(_ & _ & _ & _ & hp & old & fresh & warm & (H & _ & Max & BT & TF & FM & MF & FH & _) & _).
intros q Low Top.
refine(emitter_older_word input ctxt initial k y z ev hp v q D M0
(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into)) Fr Ex H Max ltac:(lia) _ Call).
refine(separated_vector_frame s y ev rec l q Packet Fr Slot Header _ _).
- change(w2n hp<=scratchStart)in Max;lia.
- intros data cap Data Size Small Heap.
destruct(proj1(proj1 Good) ev Ev l data cap Slot Data Size Small Heap)as(Above & _);left;lia.
Qed.
End Qz26fe.

Module Qz26ff.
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
Import Qz1d6c Qz221e Qz2264 Qz2261 Qz2563 Qz2565 Qz2226 Qz2260 Qz257f Qz222b Qz1a44 Qz21b3 Qz24c9 Qz24c5 Qz24c7 Qz242d Qz1a59 Qz24cd Qz25d4 Qz1f41 Qz1f42 Qz109f Qz101c Qzd62 Qz319 Qzdb Qz3 Qz2f5 Qz1afd Qz352 Qz436 Qz1bf Qze5 Qz1b09 Qzd8a Qz22 Qzd57 Qz1c2b Qz17 Qz654 Qzdfe Qz13a3 Qz2ff Qz60f Qz2e4 Qz31f Qz7e Qz50 Qz1b90 Qz1a3 Qz1a51 Qz5 Qz1181 Qz100d Qz1d Qz152 Qzda Qz162 Qz1a2.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import Parameters.
Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem deletion_call_band {F} ws(start s h x t:state 64 F) pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt ret:
let Q:=fun u=>destruct_layout_step s u bs pl rows n bo arr tx log buf address msg fence first lo kb in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
active_child s ev ->preserves_reservations s x bs tx msg fence first ->Q x ->
mapped h ->active_child h ev ->frame_record ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
heap_ptr_at s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->
full_packet s ev rec ->
covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,gas_cell s ev 136=Word tab ->
forall a,deletion_log_cells s tab ev a ->memory x a=memory s a) ->
heap_in_range x ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
Qz7e.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->
setter_band x t ws bs.
Proof.
intros Q Before After Layout Packet Es Pres Old M Ev Fr Res H Msg Tx (tab & ok & on & oo & oc & size & stride & Pub & R & Order & _ & BoundRec & _)
Step Dom Keep Heap At Here (vs & Args & Look & Tick) Run.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M) destruct_active At))Ev)as Eu.
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mu) setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(setter_lookup_words _ _ _ Look)as(d & key & val & -> & T & K & V).
pose proof(allcalls_reach _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qz101c.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w & [= <-] & Arg).
assert(Slot:gas_cell x ev 136=Word tab).
{ unfold gas_cell;rewrite (Keep tab Pub _ (or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(frame_slot 136)=Some(ValWord d))in Arg.
rewrite(frame_slot_read x ev 136 tab Eu (scalar_frame_access x ev 136 Mu Fr ltac:(lia) eq_refl)Slot)in Arg.
injection Arg as <-.
set(y:=set_locals ls(dec_clock x)).
pose proof(covered_trans s x y tx msg Step (covered_data x y tx msg eq_refl eq_refl eq_refl))as Sy.

assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor & P & Lo & Max & A).
assert(Py:heap_ptr_at y cursor)by exact P.
destruct(destruct_common_rows s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Packet Es)
as(w & item & L0 & Placed & Gap0 & Seed & Prefix).
destruct(Old w item L0 Placed Gap0 Seed Prefix)as(_ & _ & _ & _ & ptr & old & fresh & warm & (Now & _ & _ & BT & TF & FM & MF & FH & _) & _).
intros a Low Top.
refine(deletion_protected_word s y t ev tx msg hp a tab ok on oo oc size stride key (Word val) ret
H Pub Order R Sy Dom (fun p B=>Keep tab Pub p (or_intror(or_intror B))) My Heap T K V Run
_ _).
- exists ptr;split;[exact Now|lia].
-
intros base len Seg;destruct Res as(owns & Rt & Tickets).
destruct(Tickets ev rec (or_introl eq_refl) base len Seg)as(Own & Above);left;lia.
Qed.

Theorem destruct_deletion_band ws input ctxt initial k address lo kb start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=function_body guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>destruct_layout_step s y bs pl rows n bo arr tx log buf address msg fence first lo kb in
head_orders msg tx s ->remaining_links s tx ->
storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
log_packet_head s bs pl rows n bo arr tx log buf address msg fence first lo ->
reached Qz1d.entry_call boot main start ->
unpaired_releases_from Qz1d.entry_call boot lower ->saved_pair_words Qz1d.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped start ->reached main start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
reached main start opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "htab_set")args ->
Qz7e.entry_call x(strlit "htab_set")args body ls rt ->
evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
Step x ->setter_band x z ws bs.
Proof.
intros D boot main builder Step Orders Links Layout Good Sys U P Before After M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound Old.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:full_packet s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(nested_frame_geometry _ _ _ (proj1 B))as((Fr & Gap & _) & _).
assert(Eh:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals 64 _) Eq:globals h=globals s);exact Ev).

pose proof(proj1(proj1 Good) ev Ev)as Log.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:preserves_reservations s x bs tx msg fence first).
{ refine(before_deletion h x site args (fun u=>preserves_reservations s u bs tx msg fence first)
Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(runtime_tables_heap_frame u w bs tx msg fence first owns (Pre owns Rt) Dm By _ _).
+ intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+ intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(emit_relocation_step input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(readable_emit_branch_covered input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal
(emit_site_branch h u q argv A C))as Prefix.
assert(Slot:gas_cell s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(watch_header s u ev l Slot (fun q W=>proj2(proj2(Prefix q (or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(declaration_domain guestAst _ initial D)).

pose proof(lreach_reached _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(enter_observed_call _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Mh) destruct_active Trail))Eh)as Ex.
destruct Ent as(vs & _ & L & _).
assert(Fn:FLOOKUP guest_table(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(function_body guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in * end.

exact(saved_emitter input ctxt initial k s y w ev rec bs tx msg fence first val D M0
(reached_trans _ _ _ _ _ _ Sys (reached_trans _ _ _ _ _ _ Hit Into)) Fr Ex Packet Log Header
(preserve_reservations_trans s u y _ _ _ _ _ Pre (preserve_reservations_frame u y _ _ _ _ _ eq_refl)) R). }
destruct(readable_destruct_deletion_input input ctxt initial k main start s boot address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log
(fun h' mid H E Path=>readable_relocated_branch input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log
(BuilderKeyBuffer buf) msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)
h site args x Hit Eq At Here)as(Hx & Cov & Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp & old & fresh & warm & Ptr & _ & Hi & BT & TF & FM & MF & FH & _).

pose proof(path_mapped _ _ _ _ Mh (lreach_reached _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
exact(deletion_call_band ws boot s h x z pl rows n bo arr log buf address lo kb ev rec tail bs tx msg fence first hp site args body ls rt v
Before After Layout Good Ev Prev Old Mh Eh Fr (proj1(proj2(proj1(proj2 B)))) Ptr ltac:(lia) ltac:(lia) Packet Cov
(eq_trans(proj2 Mx)(eq_sym(proj2 Ms))) Cells Hx At Here En Call).
Qed.
End Qz26ff.
