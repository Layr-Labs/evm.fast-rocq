From Candidate Require Import ProofBatch0003 ProofBatch0000 ProofBatch0007 ProofBatch0014 ProofBatch0154 ProofBatch0155 ProofBatch0019 ProofBatch0159 ProofBatch0001 ProofBatch0004 ProofBatch0005 ProofBatch0030 ProofBatch0013 ProofBatch0034 ProofBatch0043 ProofBatch0009 ProofBatch0012 ProofBatch0022 ProofBatch0006 ProofBatch0044 ProofBatch0024 ProofBatch0018 ProofBatch0035 ProofBatch0052 ProofBatch0070 ProofBatch0023 ProofBatch0039 ProofBatch0047 ProofBatch0042 ProofBatch0008 ProofBatch0015 ProofBatch0087 ProofBatch0148 ProofBatch0150 ProofBatch0021 ProofBatch0068 ProofBatch0151 ProofBatch0040 ProofBatch0017 ProofBatch0016 ProofBatch0041 ProofBatch0027 ProofBatch0020 ProofBatch0045 ProofBatch0026 ProofBatch0119 ProofBatch0010 ProofBatch0156 ProofBatch0060 ProofBatch0157 ProofBatch0168 ProofBatch0169 ProofBatch0170 ProofBatch0084 ProofBatch0093 ProofBatch0088 ProofBatch0091 ProofBatch0066 ProofBatch0036 ProofBatch0057 ProofBatch0054 ProofBatch0126 ProofBatch0138 ProofBatch0095 ProofBatch0081 ProofBatch0092 ProofBatch0123 ProofBatch0132 ProofBatch0146 ProofBatch0099 ProofBatch0059 ProofBatch0083 ProofBatch0105 ProofBatch0097 ProofBatch0100 ProofBatch0090 ProofBatch0067 ProofBatch0077 ProofBatch0080 ProofBatch0131 ProofBatch0082 ProofBatch0058 ProofBatch0147 ProofBatch0141 ProofBatch0142 ProofBatch0122 ProofBatch0089 ProofBatch0053 ProofBatch0065 ProofBatch0128 ProofBatch0121 ProofBatch0116 ProofBatch0120 ProofBatch0144 ProofBatch0149 ProofBatch0011 ProofBatch0086 ProofBatch0134 ProofBatch0061 ProofBatch0037 ProofBatch0063 ProofBatch0161 ProofBatch0162 ProofBatch0163 ProofBatch0164 ProofBatch0046 ProofBatch0166 ProofBatch0160 ProofBatch0165 ProofBatch0152 ProofBatch0025 ProofBatch0038 ProofBatch0055 ProofBatch0071 ProofBatch0051 ProofBatch0074 ProofBatch0125 ProofBatch0078 ProofBatch0075 ProofBatch0073 ProofBatch0137 ProofBatch0136 ProofBatch0114 ProofBatch0124 ProofBatch0133 ProofBatch0062 ProofBatch0069 ProofBatch0129 ProofBatch0139 ProofBatch0079 ProofBatch0118 ProofBatch0140 ProofBatch0112 ProofBatch0111 ProofBatch0106 ProofBatch0076 ProofBatch0056 ProofBatch0072 ProofBatch0049 ProofBatch0117 ProofBatch0029 ProofBatch0050 ProofBatch0158 ProofBatch0167 ProofBatch0028 ProofBatch0031 ProofBatch0032 ProofBatch0033 ProofBatch0104 ProofBatch0171 ProofBatch0172Heap ProofBatch0172EndRate ProofBatch0172Rate10 ProofBatch0064 ProofBatch0094 ProofBatch0096 ProofBatch0098 ProofBatch0101 ProofBatch0102 ProofBatch0107 ProofBatch0172RateFix ProofBatch0172Frames10 ProofBatch0172TightEnd ProofBatch0172FramesFix.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte bitstring.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang loopLang pan_common crepLang crep_to_loop crep_arith.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps loopSem loopProps crepSem crepProps.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations SourceAllocation SourceDeclarations SourceOrder.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.compiler.backend Require wordLang backend_common.
From Galette.HOL.src.coretypes Require option pair.
Import Lia List Relations ZArith Classical_Prop NArith.
From Galette.cakeml.pancake.proofs Require pan_globalsProof loop_liveProof crep_arithProof crep_to_loopProof pan_to_wordProof.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.semantics Require ast.
From Galette.cakeml.compiler.backend.semantics Require targetSem.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.cakeml.misc Require misc.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From InitE.Compilation Require FrontendCrep FrontendLoops.
From Galette.HOL.src.n_bit.words Require fcp_defs.

Local Opaque Qts.walk Q1e.lwalk QIB.grow QaWw.tier Qb7c.spine HeapPath.spine Q6k.YbFr QbIH.surcharge QbVR.prefix_quote QbVP.deep_quote Qb1b.pool QDW.awalk QdUZ.mwalk.

Module TxBytes28744.
Import Base Classical ListNotations.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import Qhj QaM Qct Qdg QcI Qlb QaRr.
Import QcSb Qiq QfC.
Import QcSc Qdg5.
Import QcSe QGl Qh4 QiJ Qb7K.
Local Opaque evaluate_decls QbVP.deep_quote Q0K.YoU.

(* Sizes are attached to constructor calls, never to an arbitrary alloc.
   The returning calls are also used below to pay the continuation. *)
Definition size (f:mlstring) : option N :=
  if bool_decide(f=strlit "te_new") then Some 200 else
  if bool_decide(f=strlit "msg_new") then Some 176 else None.
Definition mark (p:prog 64) :=
  match p with
  | DecCall _ _ f _ _ => match size f with Some _ => true | None => false end
  | _ => false
  end.
Lemma closed : forallb (YaE mark Qct.writer_family) (functions guestAst)=true.
Proof. vm_cast_no_check (eq_refl true). Qed.

Definition sites {F} root (start:state 64 F) :=
  forall p s, mark p=true -> reached root start p s -> Y7 s.
Lemma entry_sites {F} (start:state 64 F) :
  mapped start -> base_addr start=n2w sourceBase ->
  YC QG.entry_call start 0 -> YB QG.entry_call start 0 ->
  sites QG.entry_call start.
Proof.
intros M B U P q u Target Site.
refine (YkX mark start u q 0 _ _ eq_refl eq_refl _ _ _ M B U P Target Site (N.le_0_l _)).
- vm_cast_no_check (eq_refl true).
- vm_cast_no_check (eq_refl true).
- vm_cast_no_check (eq_refl true).
- destruct tag; reflexivity.
- intros tag tail; destruct tag; reflexivity.
Qed.

Lemma environment_code : FLOOKUP Yi (strlit "te_new") =
  Some ([],(Yh guestFn_te_new,One)).
Proof. match goal with |- _=Some ?v => vm_cast_no_check (eq_refl (Some v)) end. Qed.
Lemma message_code : FLOOKUP Yi (strlit "msg_new") =
  Some ([],(Yh guestFn_msg_new,One)).
Proof. match goal with |- _=Some ?v => vm_cast_no_check (eq_refl (Some v)) end. Qed.

Lemma factory {F} (s z:state 64 F) h f d vs pc ls rt v :
  size f=Some d -> code s=Yi -> Yo s h -> w2n h<=w2n Yy ->
  lookup_code (code s) f vs=Some (pc,(ls,rt)) ->
  evaluate (pc,set_locals ls (dec_clock s))=(Some (panSem.Return v),z) ->
  Yo z (Yaa h (n2w d)) /\ w2n h+d<=w2n (Yaa h (n2w d))<=w2n Yy.
Proof.
intros Size C Ptr Top Look Run.
set (en:=set_locals ls (dec_clock s)) in *.
assert (Code:code en=Yi) by exact C.
assert (Heap:Yo en h) by exact Ptr.
unfold size in Size.
destruct (bool_decide (f=strlit "te_new")) eqn:E.
- injection Size as <-. apply bool_decide_spec in E. subst f.
  pose proof (Yai _ _ _ _ _ _ _ _ _ C environment_code Look) as ->.
  destruct (QOb.YdHp en z v Code Run) as (ptr & Old & _ & Next & _).
  unfold Yo in Heap,Old. rewrite Heap in Old. injection Old as <-.
  exact (conj Next (Qanv.YfUl en z h v Code Ptr Top Run)).
- destruct (bool_decide (f=strlit "msg_new")) eqn:A; [|discriminate Size].
  injection Size as <-. apply bool_decide_spec in A. subst f.
  pose proof (Yai _ _ _ _ _ _ _ _ _ C message_code Look) as ->.
  destruct (QcCL.YjMb en z v Code Run) as (ptr & Old & _ & Next & _).
  unfold Yo in Heap,Old. rewrite Heap in Old. injection Old as <-.
  exact (conj Next (Qao8.YjGf en z h v Code Ptr Top Run)).
Qed.

Lemma factory_room {F} root (start:state 64 F) key sh f args q d :
  sites root start -> size f=Some d ->
  forall s body ls rt v z, reached root start (DecCall key sh f args q) s ->
    mapped s -> QJ.entry_call s f args body ls rt ->
    evaluate (body,set_locals ls (dec_clock s))=(Some (panSem.Return v),z) ->
    room z+d<=room s.
Proof.
intros Sites Size s body ls rt v z R Ms (vs & _ & Look & _) Run.
assert (Mark:mark (DecCall key sh f args q)=true) by
  (change ((match size f with Some _ => true | None => false end)=true); rewrite Size; reflexivity).
destruct (Sites _ _ Mark R) as (h & fp & sp & (Ptr & _) & (_ & Top & _)).
destruct (factory s z h f d vs body ls rt v Size (proj1 Ms) Ptr Top Look Run)
  as (Next & Fit & Limit).
rewrite (YD9 z _ Next Limit), (YD9 s h Ptr Top). lia.
Qed.

(* A checked prefix can cross heap releases. Yo8 supplies the saved
   floor, and YlqI identifies the return globals after locals unwind. *)
Lemma before_factory {F} root (start:state 64 F) p s t h ret q :
  Qd8.YBT p=true -> prefix_target mark [] p=Some q -> mark q=true ->
  reached root start p s -> mapped s -> heap_at s h ->
  evaluate (p,s)=(Some (panSem.Return ret),t) ->
  exists u last ptr, reached root start q u /\
    Yo u ptr /\ w2n h<=w2n ptr<=w2n Yy /\
    evaluate (q,u)=(Some (panSem.Return ret),last) /\ globals t=globals last.
Proof.
intros Check Cut Hit At M (Ptr & _ & _ & Top) Run.
destruct (YlqI _ _ _ Cut _ _ _ _ _ (reached_root p s) Run) as (u & last & V & E & G).
destruct (QcG.Yo8 mark p s u q (w2n h) closed (proj1 M) Check
  (ex_intro _ h (conj Ptr (conj (N.le_refl _) Top))) V Hit) as (hp & Ph & Bounds).
exists u,last,hp. exact (conj (Yn _ _ _ _ _ _ At V) (conj Ph (conj Bounds (conj E G)))).
Qed.

Lemma through_factory {F} (start s t:state 64 F) p h ret key f q d :
  size f=Some d -> Qd8.YBT p=true ->
  prefix_target mark [] p=Some (DecCall key One f [] q) ->
  mapped start -> reached QG.entry_call start p s -> heap_at s h ->
  evaluate (p,s)=(Some (panSem.Return ret),t) ->
  exists u last ptr, reached QG.entry_call start q u /\ heap_at u ptr /\
    w2n h+d<=w2n ptr /\ evaluate (q,u)=(Some (panSem.Return ret),last) /\
    globals t=globals last.
Proof.
intros Size Check Cut M At H E.
assert (Hit:mark (DecCall key One f [] q)=true) by
  (change ((match size f with Some _ => true | None => false end)=true); rewrite Size; reflexivity).
pose proof (proj1 (proj2 (proj2 H))) as Low.
destruct (before_factory _ _ _ _ _ _ _ _ Check Cut Hit At (path_mapped _ _ _ _ M At) H E)
  as (a & ta & ha & R & P & (Lo & Hi) & Call & G).
destruct (YAU _ _ _ _ _ _ _ _ _ _ R Call) as
  (vs & pc & ls & rt & v & z & last & A & L & _ & New & Site & Tail).
destruct (Ya8 _ _ _ _ _ _ _ _ Call) as
  (vs' & pc' & ls' & rt' & v' & z' & last' & A' & L' & New' & Tail' & ->).
rewrite A in A'; injection A' as <-. rewrite L in L'; injection L' as <- <- <-.
rewrite New in New'; injection New' as <- <-. rewrite Tail in Tail'; injection Tail' as <-.
destruct (factory a z ha f d vs pc ls rt v Size (YN _ _ (proj1 M) _ _ R) P Hi L New)
  as (Next & Fit & Limit).
assert (Fresh:heap_at z (Yaa ha (n2w d))).
{ split; [exact Next|]. split; [apply aligned_align|lia]. }
exists (set_var key v (set_locals (locals a) z)),last,(Yaa ha (n2w d)).
split; [exact Site|]. split; [exact Fresh|].
split; [lia|]. split; [exact Tail|exact G].
Qed.

Definition env_rest := Eval vm_compute in
  match prefix_target mark [] (YdF false) with Some (DecCall _ _ _ _ q) => q | _ => panLang.Skip end.
Definition msg_rest := Eval vm_compute in
  match prefix_target mark [] env_rest with Some (DecCall _ _ _ _ q) => q | _ => panLang.Skip end.
Local Opaque env_rest msg_rest warm_tail warm_rest key_tail key_rest.
Lemma env_cut : prefix_target mark [] (YdF false)=
  Some (DecCall (strlit "te") One (strlit "te_new") [] env_rest).
Proof. vm_cast_no_check (eq_refl (Some (DecCall (strlit "te") One (strlit "te_new") [] env_rest))). Qed.
Lemma msg_cut : prefix_target mark [] env_rest=
  Some (DecCall (strlit "m") One (strlit "msg_new") [] msg_rest).
Proof. vm_cast_no_check (eq_refl (Some (DecCall (strlit "m") One (strlit "msg_new") [] msg_rest))). Qed.
Lemma warm_cut : prefix_target hot [] msg_rest=Some warm_tail.
Proof. vm_cast_no_check (eq_refl (Some warm_tail)). Qed.
Lemma key_cut : prefix_target hot [] warm_rest=Some key_tail.
Proof. vm_cast_no_check (eq_refl (Some key_tail)). Qed.
Lemma aa_binding : warm_tail=binding (strlit "aa") 20 32 warm_rest.
Proof. vm_cast_no_check (eq_refl (binding (strlit "aa") 20 32 warm_rest)). Qed.
Lemma ak_binding : key_tail=binding (strlit "ak") 52 8 key_rest.
Proof. vm_cast_no_check (eq_refl (binding (strlit "ak") 52 8 key_rest)). Qed.

Lemma later_grows {F} (start s t:state 64 F)h ret:
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start(YdF false)s ->heap_at s h ->
evaluate(YdF false,s)=(Some(panSem.Return ret),t) ->
exists ptr,Yo t ptr /\ w2n h+6344<=w2n ptr<=w2n Yy.
Proof.
intros M B U P At H E.
destruct (through_factory start s t (YdF false) h ret (strlit "te") (strlit "te_new") env_rest 200
  eq_refl ltac:(vm_cast_no_check (eq_refl true)) env_cut M At H E)
  as (e & te & he & Re & He & Le & Ee & Ge).
destruct (through_factory start e te env_rest he ret (strlit "m") (strlit "msg_new") msg_rest 176
  eq_refl ltac:(vm_cast_no_check (eq_refl true)) msg_cut M Re He Ee)
  as (m & tm & hm & Rm & Hm & Lm & Em & Gm).
destruct (Ygrt start M B U P msg_rest m tm hm ret warm_tail
  ltac:(vm_cast_no_check (eq_refl true)) ltac:(vm_cast_no_check (eq_refl true))
  ltac:(vm_cast_no_check (eq_refl true)) warm_cut ltac:(vm_cast_no_check (eq_refl true)) Rm Hm Em)
  as (a & ta & ha & Ra & Ha & La & Ea & Ga).
rewrite aa_binding in Ra,Ea.
destruct(YfuX _ _ a ta(strlit "aa")20 24 32 warm_rest ret ha
ltac:(vm_cast_no_check (eq_refl true)) (path_mapped _ _ _ _ M Ra)Ha Ra Ea)as(b & tb & hb & Rb & Hb & Lb & Eb & Gb).
destruct(Ygrt start M B U P warm_rest b tb hb ret key_tail
ltac:(vm_cast_no_check (eq_refl true))ltac:(vm_cast_no_check (eq_refl true))ltac:(vm_cast_no_check (eq_refl true))
key_cut ltac:(vm_cast_no_check (eq_refl true)) Rb Hb Eb)as(c & tc & hc & Rc & Hc & Lc & Ec & Gc).
rewrite ak_binding in Rc,Ec.
destruct(YfuX _ _ c tc(strlit "ak")52 56 8 key_rest ret hc
ltac:(vm_cast_no_check (eq_refl true)) (path_mapped _ _ _ _ M Rc)Hc Rc Ec)as(d & td & hd & Rd & Hd & Ld & Ed & Gd).
destruct(Yhk key_rest d td(w2n hd)ret(YN _ _(proj1 M)_ _ Rd)
ltac:(vm_cast_no_check (eq_refl true))ltac:(vm_cast_no_check (eq_refl true))ltac:(vm_cast_no_check (eq_refl true))
(ex_intro _ hd(conj(proj1 Hd)(conj(N.le_refl _)(proj2(proj2(proj2 Hd))))))Ed)as(ptr & Ptr & Grow).
exists ptr;split;[unfold Yo;rewrite Ge,Gm,Ga,Gb,Gc,Gd;exact Ptr|].
change(Yas 24 32)with 4248 in Lb;change(Yas 56 8)with 1720 in Ld;lia.
Qed.

Definition transaction_bytes:=28344.
Theorem body_grows {F}(start s t:state 64 F)h fp sp ret:mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start Yar s ->mapped s ->YaL s h fp sp ->YbK h fp sp ->
evaluate(Yar,s)=(Some(panSem.Return ret),t) ->
exists h',Yo t h' /\w2n h+transaction_bytes<=w2n h'<=w2n Yy.
Proof.
intros M0 B U P Site M Ptr O E.
change(evaluate(Seq Qc1.fresh_tx_call(YdF false),s)=(Some(panSem.Return ret),t))in E.
destruct(YaB Qc1.fresh_tx_call _ s t ret eq_refl E)as(mid & New & Tail).
destruct(YcW s mid None _ _ New)as(p & ls & sh & v & fin & (vs & A & L & Tick) & Run & Frame & Loc).
cbn[extra.OPT_MMAP]in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 M),Yevq in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
destruct(Yevj en fin h fp sp v M Ptr O Run)as(h1 & H1 & G1).
assert(Hm:heap_at mid h1).
{ apply(YcSN fin mid h1);[|exact H1].
change(globals(Yl fin)=globals(Yl mid));rewrite Frame;reflexivity. }
destruct(later_grows start mid t h1 ret M0 B U P
(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ New))Hm Tail)as(h2 & H2 & G2).
change(w2n h+22000<=w2n h1)in G1;exists h2;split;[exact H2|unfold transaction_bytes;lia].
Qed.

Definition row_bytes:=28744.
Theorem iteration_grows {F}(start st u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start Yd1 st ->evaluate(Yd1,st)=(None,u) ->
sourceBase<=Y1d st /\Y1d st+row_bytes<=Y1d u<=w2n Yy.
Proof.
intros M B U P At Run;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ybtj start st 0 M B U P(N.le_0_l _)At)as(h & fp & sp & Ptr & Ord).
pose proof(proj1 Ptr)as Ph;pose proof Ord as(Low & High & _);change(Yo st h)in Ph.
destruct(YaQ YI Yd1 st)as(k & W).
destruct(YbEt st u k(proj1 Ms)Run W)as
(decode & dend & entry & z & tx & rv & d & j & Dec & _ & De & Dd & Dc & Dg & Eg & Tg & Tx & Ce & _ & To & _).
pose proof(f_equal snd Dg)as G1;pose proof(f_equal snd Eg)as G2;pose proof(f_equal snd Tg)as G3;cbn[Yx snd]in G1,G2,G3.
assert(Hd:Yo decode h)by(unfold Yo;rewrite G1;exact Ph).
assert(Pd:YaL decode h fp sp)by(unfold YaL;rewrite G1;exact Ptr).
assert(Md:mapped decode)by(split;[exact(eq_trans Dc(proj1 Ms))|rewrite Dd;exact(proj2 Ms)]).
destruct(Yau9 decode dend h fp sp tx(n2w 0)Md Pd Ord ltac:(change(0+8<=w2n h);change(2701131776<=w2n h)in Low;lia)Dec)
as(h1 & (H1 & _) & _ & Grow1 & _).
pose proof(Yn _ _ _ _ _ _ At To)as En.
destruct(YcNm start entry 0 M B U P(N.le_0_l _)En)as(h2 & fp2 & sp2 & Ptr2 & Ord2).
assert(h2=h1).
{ pose proof(proj1 Ptr2)as X;change(Yo entry h2)in X;unfold Yo in X;rewrite G2 in X;rewrite H1 in X;now injection X. }
subst h2.
destruct(body_grows start entry z h1 fp2 sp2 rv M B U P En(path_mapped _ _ _ _ M En)Ptr2 Ord2 Tx)as(h3 & H3 & Grow3).
assert(Hu:Yo u h3)by(unfold Yo;rewrite G3;exact H3).
rewrite(Ybsu _ _ Ph),(Ybsu _ _ Hu);split;[exact Low|change(w2n h1+28344<=w2n h3<=w2n Yy)in Grow3;unfold row_bytes;lia].
Qed.
 
Definition heap_rank {F}(s:state 64 F):=(w2n Yy-N.max sourceBase(Y1d s))/row_bytes.
Lemma heap_rank_step {F}(s u:state 64 F):sourceBase<=Y1d s ->Y1d s+row_bytes<=Y1d u<=w2n Yy ->
heap_rank u+1<=heap_rank s.
Proof.
unfold heap_rank,row_bytes;change(w2n Yy)with 2952790016;unfold sourceBase;intros A B.
rewrite !N.max_r by lia.
rewrite <-(N.div_add(2952790016-Y1d u)1 28744)by lia.
apply N.Div0.div_le_mono;lia.
Qed.
End TxBytes28744.

Module TxCharge28744.
Import Base Classical string mlstring finite_map panLang panSem Ast SourceSemantics.
Import QN QT QJ Qay Qcg Qh4 QnC QaT8 QbES QbQS Qb7K.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst evaluate_decls Q0K.YoU.
(* Ydew already accounts for the 4248 and 1720 byte warm tables. *)
Definition credit k sh f args (q:prog 64) :=
  match TxBytes28744.size f with
  | Some d => Some d
  | None => QdXQ.Ydew k sh f args q
  end.
Definition allocated {F} root (start:state 64 F) :=
  Ybmu root start /\ TxBytes28744.sites root start.
Lemma paid_binding {F} C root (start:state 64 F) k sh f args q a b d :
  allocated root start -> credit k sh f args q=Some d ->
  (forall ps body rt, FLOOKUP Yi f=Some (ps,(body,rt)) -> Ycj root start body a) ->
  floor_ok (DecCall k sh f args panLang.Skip)=true -> Ych C root start q b ->
  Ych C root start (DecCall k sh f args q) (YI (DecCall k sh f args q)+(a+(b-C*d))).
Proof.
intros (Tables & Factories) Size. unfold credit in Size.
destruct (TxBytes28744.size f) as [bytes|] eqn:E.
- injection Size as <-.
  exact (QdXP.YkZ2 C root start k sh f args q a b bytes
    (TxBytes28744.factory_room root start k sh f args q bytes Factories E)).
- exact (QdXQ.YhJU C root start k sh f args q a b d Tables Size).
Qed.

(* Preserve the maximum and truncated subtraction at each reached call.
   On a failed constructor no continuation credit is required. *)
Section Surcharge.
Variable C:N.
Variables(flat:N)(plain:prog 64->option N)(prices rate:mlstring->option N).
Fixpoint surcharge(p:prog 64):option N:=
match p with
|Seq a b=>plus(Some 1)(plus(if has_loop pivot a then surcharge a else plain a)
(if has_loop pivot a then plain b else surcharge b))
|Dec _ _ _ b=>plus(Some(YI p))(surcharge b)
|DecCall key sh f args b=>match credit key sh f args b with
|Some d=>plus(Some(YI p))(plus(flat_call prices key sh f args)(option_map(fun cost=>cost-C*d)(surcharge b)))
|None=>plus(Some(YI p))(plus(match YauO prices rate f with Some n=>Some n|None=>flat_call prices key sh f args end)(surcharge b))end
|panLang.Call(Some(None,None))f _=>if bool_decide(f=strlit "incorporate_tx_into_block")then Some(YI p+flat)else None
|_=>None end.
Context {F:Type} (root:prog 64) (start:state 64 F) (extra:N).
Hypothesis Sites:allocated root start.
Hypothesis plain_ok:forall p n,plain p=Some n ->Ych C root start p n.
Hypothesis prices_ok:Ykr root start prices.
Hypothesis rate_ok:Yfq C root start rate.
Hypothesis body_ok:Ych C root start(Yh guestFn_incorporate_tx_into_block) (flat+extra).
Theorem surcharge_ok:forall p n,surcharge p=Some n ->Ych C root start p(n+extra).
Proof.
fix IH 1;intros p n Q;destruct p;cbn[surcharge]in Q;try discriminate Q.
- apply Ykq in Q as(x & y & [= <-] & Q & ->).
eapply Y8r;[exact(paid_dec C _ _ _ _ _ _ _(IH _ _ Q))|lia].
- apply Ykq in Q as(x & y & [= <-] & Q & ->);apply Ykq in Q as(a & b & Qa & Qb & ->).
destruct(has_loop pivot p1).
+ eapply Y8r;[exact(paid_seq C _ _ _ _ _ _(IH _ _ Qa)(plain_ok _ _ Qb))|lia].
+ eapply Y8r;[exact(paid_seq C _ _ _ _ _ _(plain_ok _ _ Qa)(IH _ _ Qb))|lia].
- lazymatch type of Q with context[match ?o with _=>_ end]=>destruct o as[[[d|][h|]]|];try discriminate Q end.
destruct(bool_decide _)eqn:D in Q;[|discriminate Q];injection Q as <-;apply bool_decide_spec in D;subst.
eapply Y8r;[apply(paid_call C root start _ _ _(flat+extra)0)|lia].
+ intros ps body rt H;rewrite incorporated_lookup in H;injection H as <- <- <-;exact body_ok.
+ vm_cast_no_check (eq_refl true).
+ intros;discriminate.
- lazymatch type of Q with context[credit ?key ?sh ?f ?args ?tail]=>destruct(credit key sh f args tail)as[d|]eqn:Size end.
{ apply Ykq in Q as(x & y & [= <-] & Q & ->);apply Ykq in Q as(a & b & Qa & Qb & ->).
lazymatch type of Qb with context[surcharge ?u]=>destruct(surcharge u)as[c|]eqn:Qc;[|discriminate Qb]end.
injection Qb as <-;unfold flat_call in Qa;lazymatch type of Qa with(if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa]end.
eapply Y8r;[refine(paid_binding C root start _ _ _ _ _ a(c+extra)d Sites Size _ Fl(IH _ _ Qc))|lia].
intros ps body rt D;exact(prices_ok _ _ _ _ _ D Qa). }
apply Ykq in Q as(x & y & [= <-] & Q & ->);apply Ykq in Q as(a & b & Qa & Qb & ->).
rewrite <-!N.add_assoc.
lazymatch type of Qa with match ?w with _=>_ end=_=>destruct w as[a0|]eqn:Ca end.
+ injection Qa as <-;exact(YaPT C _ _ _ _ _ _ _ _ _(Y0P C prices rate root start prices_ok rate_ok _ _ Ca) (IH _ _ Qb)).
+ unfold flat_call in Qa;lazymatch type of Qa with(if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa]end.
refine(QRM.Yb5E C root start _ _ _ _ _ a(b+extra)_ Fl(IH _ _ Qb));intros ps body rt D;exact(prices_ok _ _ _ _ _ D Qa).
Qed.
End Surcharge.
End TxCharge28744.

Module TxCopy28744.
Import Base Classical words alignment lemmas finite_map extra list string mlstring asm.
Import panLang panSem panProps SourceSemantics Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3 Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm Qu1 QUx QavZ QaBN QaNb.
Import QAL Qas3 IRBackCapDecoderItems Qa7F QbcJ.
Import QE5 QaVI QDB QaOT Qbqn Q9i Q4h QZW Qa2t ListNotations.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.

Theorem inner_ok F : @Ycm F YI YeDC 1006200000000.
Proof.
refine(Yta F YejJ 30 _[strlit "j";strlit "ns";strlit "acc2";strlit "al_keys";strlit "k"]_(Yiav F)_).
intros vs w L;destruct vs as[|j[|ns[|acc[|ak[|k[|? ?]]]]]];try discriminate L;clear L.
rewrite Yjm3;unfold Ygfq,YejJ.
destruct j as[[j]|?|? ?],ns as[[ns]|?|? ?],ak as[[ak]|?|? ?],k as[[k]|?|? ?].
1:{ apply(YfE(fun l _ a=>exists m,l=[(strlit "j",ValWord(j+n2w m)%w);
(strlit "ns",ValWord ns);(strlit "acc2",acc);(strlit "al_keys",ValWord ak);
(strlit "k",ValWord(k+n2w m)%w)] /\chain(ak+k*n2w 52)%w 52 m /\a<=2000+1682*m)).
1:{ exists 0;split;[rewrite !(proj1 WORD_ADD_0);reflexivity|split;[left;reflexivity|unfold after;lia]]. }
intros l u a(m & -> & Ch & Co);pose proof(Yamo _ 52 m eq_refl Ch)as Top;unfold YjN in Top.
reduce;split;[cbv beta;nums|split;intro G;walk].
all:cbv beta;try solve[nums].
exists(m+1);split;[rewrite <-!WORD_ADD_ASSOC,!word_add_n2w;reflexivity|split;[|nums]].
match goal with S:copied[Val(Word(ak+(k+n2w m)*n2w 52)%w);_;_]_ |- _=>
 cbn[copied]in S;pose proof(YcpN _ _ S ltac:(apply N.eqb_neq;vm_cast_no_check(eq_refl false)))as P end.
replace(ak+(k+n2w m)*n2w 52)%w with(ak+k*n2w 52+n2w(52*m))%w in P.
2:{ rewrite <-(n2w_w2n ak),<-(n2w_w2n k),!word_add_n2w,!word_mul_n2w,!word_add_n2w;f_equal;lia. }
apply(Ydmp _ 52 m eq_refl Ch P);change(2^63)with 9223372036854775808;lia. }
all:try(match goal with |- goes _ _(While _ _) ?E ?W ?a0 _ _ _ _=>
apply(YfE(fun l _ a=>l=E /\a=a0));[split;reflexivity|intros ? ? ? (-> & ->);reduce;split;[cbv beta;nums|split;intro;walk;cbv beta;nums]]end).
Qed.

Definition inner_rows := [(QaSb.inner_mark,1006200000000)].
Definition copy_row : N := 1006200000025.
Definition tx_loops :=
 (QaVJ.copy_mark,QvI.scan_cost (QvI.below (strlit "i") QaVJ.YbuS)
    Q4h.Y74 copy_row QbRh.address_limit) :: Qcfb.tx_loops.
Local Opaque QaPE.Yh7 Q0K.YoU QaT8.YKK Qcfb.tx_loops.
Lemma row_ok : QaT8.YKK inner_rows (QaPE.Yh7 Q0K.YoU) Q4h.Y74 = Some copy_row.
Proof. vm_cast_no_check (eq_refl (Some copy_row)). Qed.

Lemma sharpen (start:state 64 HostMemory.HostMemory) (M:QQ.mapped start)
 (Counts:QbRh.row_counts start)
 (G:List.Forall (QuR.Ycg QG.entry_call start) Q0K.YoU)
 (Old:QaT8.YaaG QG.entry_call start Qcfb.tx_loops) :
 QaT8.YaaG QG.entry_call start tx_loops.
Proof.
destruct QaSb.Yc9J as (S1 & _ & S3 & _).
assert (Inner:QaT8.YaaG QG.entry_call start inner_rows).
{ apply List.Forall_cons;[|apply List.Forall_nil].
  exact (QaSb.YagE start _ _ _ (proj1 M) S1 (QJ.Yfu _ _ _ _ (inner_ok _))). }
pose proof (QaT8.YNd QG.entry_call start inner_rows _
  (QaPE.YIu _ _ _ G) Inner _ _ row_ok) as B.
apply List.Forall_cons;[|exact Old].
exact (QaSb.YagE start _ _ _ (proj1 M) S3 (QbRh.copy_loop_work start M Counts _ B)).
Qed.
End TxCopy28744.

Module Depth0Precompile.
Import Base Classical words finite_map string mlstring panLang panSem panProps Ast SourceSemantics.
Import ListNotations QT QN QU QQ QJ Qaa Qam Qay QaH QdG Qag Qa1 Qbj Qb0.
Import QiJ QaQ QwQ QdW Qlo Qh4 QnC QaPE QaT8 QbVz QdYm TxFix.
Import Qgi Qgl Q0k QaaH QaaX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work Yh7 YKK row_quote exit_quote
  exit_price way_table normal_depth_rows.

Local Ltac d0lit := match goal with
 | |- _=Some ?v => vm_cast_no_check (eq_refl (Some v))
 | |- _=true => vm_cast_no_check (eq_refl true)
 end.

Local Abbreviation St := (state 64 HostMemory.HostMemory).
Local Abbreviation prices := (Yh7 sign_tx).
Local Abbreviation rates := (Ydb normal_depth_rows).
Local Abbreviation plain := (YKK [] prices).
Local Abbreviation zero := (ValWord (n2w 0 : word 64)).

Definition closed := Qbvs.YavI CleanupFix.YcNn YBu 0.

Definition stopped (x:St) := forall h, reached Yar x driver h ->
  YpH h -> mapped h -> has_heap h -> Yga YrH h driver closed.

Theorem covered : QmQ.Yjj Q0K.YDV Qt9.YDg -> Q0K.YJF ->
 covered_starts (fun _ _ s0 k => forall row fin x,
 reached QG.entry_call (set_clock k s0) Yd1 row ->
 evaluate (Yd1,row)=(None,fin) -> reached Yd1 row Yar x -> stopped x).
Proof.
intros A C.
refine (Yb9 _ _ _ (YaI _ _ QhM.Ydh (YaI _ _ Q70.YbaF
 (YaI _ _ (QKe.YaAs _ 3 QE2.stopped_rounds)
 (FramesFix.normal_exit (QKE.Ybki (QJv.Y9T YU _ _ A) C)))))).
intros input ctxt s0 k (Facts & Fund & Stop & Row)
 row fin x Root Run Site h At Done M H.
unfold Ygu in Facts; cbv zeta in Facts.
destruct Facts as (Map & _ & _ & _ & Pay & _).
pose proof (Yn _ _ _ _ _ _ Root Site) as Top.
destruct (Fund x h Top At M) as (n & q & Pot & Cap & _).
assert (Step:QkS.Y6H Yar x).
{ intros s t i R; exact (Pay s t i (Yn _ _ _ _ _ _ Top R)). }
assert (Last:Ych YrH Yar x YU CleanupFix.YcNn).
{ intros a R Ma Ha.
  destruct (QdYi.Yjvw row fin a
    (eq_trans (Qa8.YlG _ _ _ _ Root) (proj1 Map))
    Run (Yn _ _ _ _ _ _ Site R)) as (b & E).
  exact (Row a b (Yn _ _ _ _ _ _ Top R) E Ma Ha). }
set (head := Qcy.YcY h).
assert (No:Qbvs.paid_rounds Yar x (fun s _ => s=head) YrH).
{ intros s u m p j R Ms On Tick _ Same _ B Active _.
  change (s=head) in Same; subst s; exfalso.
  assert (High:reached QG.entry_call (set_clock (k+3) s0)
    driver (more 3 h)).
  { rewrite <- YagH.
    exact (YadX 3 _ _ _ _ (Yn _ _ _ _ _ _ Top At)). }
  assert (First:QbE.driver_prefix (more 3 h) (more 3 head)).
  { change (QbE.driver_prefix (more 3 h) (Qcy.YcY (more 3 h))).
    apply QbE.prefix_entry. }
  assert (Next:evaluate (YU,dec_clock (more 3 head))=(None,more 3 u)).
  { rewrite (YagI 3 _ Tick); apply YMp; [exact B|discriminate]. }
  pose proof (Stop _ _ High Done
    (QbE.prefix_next _ _ _ First
     (Q20.YTv 3 head On ltac:(lia)) Next)
    (Q20.YTv 3 u Active ltac:(lia))
    ltac:(change (2<=clock u+3);lia)) as Eq.
  apply (f_equal (@clock 64 HostMemory.HostMemory)) in Eq.
  change (clock u+3=clock head+3) in Eq.
  pose proof (evaluate_clock _ _ _ _ B) as Le.
  change (clock u<=clock head-1) in Le; lia. }
unfold closed,Qbvs.YavI.
replace (5+(4+4*YBu+CleanupFix.YcNn+0))
 with (2+(1+((4+4*YBu+CleanupFix.YcNn+0)+2))) by lia.
refine (dec_at YrH h (strlit "go") One (panLang.Const (n2w 1)) _
 (Seq Ycc (panLang.Return (panLang.Const (n2w 0)))) _ eq_refl _).
refine (seq_at YrH _ Ycc _ _ 2 _
 (fun u _ Hu => return_at YrH u Hu)).
assert (Rh:reached Yar x
 (Seq Ycc (panLang.Return (panLang.Const (n2w 0)))) head).
{ eapply reached_child; [exact At|eapply dec_run;reflexivity]. }
intros r t j E Nt W.
destruct (Qbvs.YiN2 Yar x (fun s _ => s=head) CleanupFix.YcNn YrH
 Step No Last n 0 head r t j
 (QY9.YOs h head n eq_refl eq_refl Pot) eq_refl H
 (reached_child _ _ _ _ _ _ Rh (seq_left_run _ _ _))
 M E Nt W) as (K & Kept).
split; [|exact Kept].
change (j+owed YrH r t<=4+4*YBu+CleanupFix.YcNn+0+YrH*room head).
lia.
Qed.

Definition pc : prog 64 := panLang.Call
 (Some (Some (Local,strlit "done"),
  Some (strlit "EvmErr",(strlit "err",QAA.Y6L))))
 (strlit "frame_prologue") [].

Definition child_ret : prog 64 :=
 panLang.Return (Var Local (strlit "child")).

Definition transfer := Eval vm_compute in
 match way_price [] prices normal_depth_rows Yug with
 | Some n=>n | None=>0 end.

Definition guard_out := Eval vm_compute in
 match exit_quote plain prices rates QbyT.dispatch_guard with
 | Some o=>o | None=>(None,0) end.

Definition guard_fee := Eval vm_compute in
 match fst guard_out with Some n=>n|None=>0 end.

Definition pro_fee :=
 1+(1+(5+(1+(transfer+(5+(1+(guard_fee+4))))))).

Definition live_fee0 := 2+(2+(1+((1+pro_fee)+12))).
Definition launch : N := 670313887458788935.
Definition saving : N := 657475980348073600.

Local Opaque transfer guard_out guard_fee closed.

Section Row.
Context (x:St) (E:Ykr Yar x prices) (D:Yfq YrH Yar x rates).

Local Abbreviation hit := (reached Yar x).
Local Abbreviation bill := (Yga YrH).
Local Abbreviation fixed := (Ych YrH Yar x).

Lemma quoted p n :
 way_price [] prices normal_depth_rows p=Some n -> fixed p n.
Proof.
exact (Ycmv plain prices rates YrH Yar x
 (YNd _ _ [] _ E (List.Forall_nil _)) E D p n).
Qed.

Lemma split_at p q s u a b :
 hit (Seq p q) s -> mapped s ->
 evaluate (p,s)=(None,u) -> bill s p a ->
 (hit q u -> mapped u -> has_heap u -> bill u q b) ->
 bill s (Seq p q) (1+(a+b)).
Proof.
intros R M L P Q; refine (seq_at YrH s p q a b P _).
intros v B; rewrite L in B; injection B as <-.
exact (Q (reached_child _ _ _ _ _ _ R (seq_right_run _ _ _ _ L))
 (YP _ _ _ _ L M)).
Qed.

Lemma bind_return k sh e q s t r n :
 hit (Dec k sh e q) s ->
 evaluate (Dec k sh e q,s)=(Some (panSem.Return r),t) ->
 (forall v z,hit q (set_var k v s) ->
  evaluate (q,set_var k v s)=(Some (panSem.Return r),z) ->
  Yx z=Yx t -> bill (set_var k v s) q n) ->
 bill s (Dec k sh e q) (YI (Dec k sh e q)+n).
Proof.
intros R B P; rewrite evaluate_eqn in B; cbn [evaluate_body] in B.
destruct (eval s e) as [v|] eqn:V; [|discriminate B].
destruct (bool_decide _) eqn:A; [|discriminate B].
apply bool_decide_spec in A.
change (set_locals (locals s |+ (k,v)) s) with (set_var k v s) in B.
destruct (evaluate (q,set_var k v s)) as [o z] eqn:Z in B.
injection B as -> <-.
exact (dec_at YrH s k sh e v q n V
 (P v z (reached_child _ _ _ _ _ _ R
   (dec_run _ _ _ _ _ _ V A)) Z eq_refl)).
Qed.

Lemma guard s t :
 hit QbyT.dispatch_guard s -> mapped s -> has_heap s ->
 evaluate (QbyT.dispatch_guard,s)=(None,t) ->
 bill s QbyT.dispatch_guard guard_fee.
Proof.
intros R M H L r u j B Nt W; rewrite L in B; injection B as <- <-.
assert (Q:exit_quote plain prices rates QbyT.dispatch_guard=Some guard_out)
 by d0lit.
destruct (YiGb plain prices rates YrH Yar x
 (YNd _ _ [] _ E (List.Forall_nil _))
 E D _ _ Q s R M H None t j L Nt W) as (n & A & P).
change (fst guard_out=Some n) in A.
assert (F:fst guard_out=Some guard_fee) by d0lit.
rewrite F in A; injection A as <-; exact P.
Qed.

Lemma pro_zero s t :
 hit prologue s -> mapped s -> has_heap s ->
 evaluate (prologue,s)=(Some (panSem.Return zero),t) ->
 bill s prologue pro_fee.
Proof.
intros R M H B.
destruct (QaB.YaB panLang.Skip _ s t zero eq_refl B)
 as (a & A & T).
refine (split_at _ _ _ _ 1 _ R M A _ _).
{ refine (quoted panLang.Skip 1 _ s
   (reached_child _ _ _ _ _ _ R (seq_left_run _ _ _)) M H).
  d0lit. }
intros Ra Ma Ha.
refine (bind_return _ _ _ _ _ _ _ _ Ra T _).
intros v z Rz Z _.
destruct (QaB.YaB Yug YjT _ _ _ eq_refl Z) as (b & L & U).
refine (split_at _ _ _ _ transfer _ Rz Ma L _ _).
{ refine (quoted Yug transfer _ _
   (reached_child _ _ _ _ _ _ Rz (seq_left_run _ _ _)) Ma Ha).
  d0lit. }
intros Rb Mb Hb.
refine (bind_return _ _ _ _ _ _ _ _ Rb U _).
intros w y Ry Y _.
set (c:=set_var (strlit "ca") w b).
change (evaluate (Seq QbyT.dispatch_guard Qa3Y.YaIm,c)=
 (Some (panSem.Return zero),y)) in Y.
rewrite evaluate_eqn in Y; cbn [evaluate_body] in Y.
rewrite fix_clock_evaluate in Y.
destruct (evaluate (QbyT.dispatch_guard,c)) as [[o|]u] eqn:G in Y.
- injection Y as -> ->.
  assert (OneRet:forall a b:St,forall r,
   evaluate (QbyT.dispatch_guard,a)=(Some (panSem.Return r),b) ->
   r=ValWord (n2w 1)).
  { apply (Qhj.YK8 Qqs.YgjE (fun r=>r=ValWord (n2w 1))).
    - intros e Test st r V; destruct e; try discriminate Test;
      apply bool_decide_spec in Test; subst; injection V; auto.
    - reflexivity. }
  discriminate (OneRet _ _ _ G).
- refine (split_at _ _ _ _ guard_fee 4 Ry Mb G _ _).
  + exact (guard c u
     (reached_child _ _ _ _ _ _ Ry (seq_left_run _ _ _)) Mb Hb G).
  + exact (quoted Qa3Y.YaIm 4 ltac:(d0lit) u).
Qed.

Lemma pc_path (s t:St) r :
 mapped s ->
 evaluate (Seq pc Y9g,s)=(Some (panSem.Return r),t) ->
 ~YpH t ->
 exists u ls rt z, evaluate (pc,s)=(None,u) /\
 QJ.entry_call s (strlit "frame_prologue") [] prologue ls rt /\
 evaluate (prologue,set_locals ls (dec_clock s))=
   (Some (panSem.Return zero),z) /\
 Yx u=Yx z.
Proof.
intros M B Off.
rewrite evaluate_eqn in B; cbn [evaluate_body] in B.
rewrite fix_clock_evaluate in B.
destruct (evaluate (pc,s)) as [o u] eqn:L in B.
exists u; pose proof L as A; unfold pc in A.
rewrite evaluate_eqn in A; cbn [evaluate_body] in A.
assert (Args:extra.OPT_MMAP (eval s) []=Some []) by reflexivity.
rewrite ?Args in A.
destruct (lookup_code (code s) (strlit "frame_prologue") [])
 as [[body [ls rt]]|] eqn:Look in A;
 [|injection A as <- <-;discriminate B].
destruct (clock s=?0) eqn:Nz in A;
 [injection A as <- <-;discriminate B|].
apply N.eqb_neq in Nz; rewrite fix_clock_evaluate in A.
assert (Fn:FLOOKUP Yi (strlit "frame_prologue")=
 Some ([],(prologue,One))) by d0lit.
pose proof (Yai s _ _ _ _ _ _ _ _ (proj1 M) Fn Look) as ->.
assert (En:QJ.entry_call s (strlit "frame_prologue") [] prologue ls rt)
 by (exists []; auto).
destruct (evaluate (prologue,set_locals ls (dec_clock s)))
 as [[res|]z] eqn:Run in A;
 [destruct res as [| | | |v|tag err|ev]|]; cbn beta iota in A;
 try solve [injection A as <- <-; discriminate B].
- destruct (negb _) in A;
   [injection A as <- <-;discriminate B|].
  destruct (is_valid_value _ _ _ _) in A;
   injection A as <- <-; [|discriminate B].
  destruct (YhaE _ _ _ B) as [Bad|(Done & _)]; [contradiction|].
  unfold Ya in Done.
  lazymatch type of Done with ?a=_ =>
    assert (Dst:a=Some v) by
     (unfold set_kvar;cbn [set_var set_locals locals];
      rewrite FLOOKUP_UPDATE;reflexivity)
  end.
  rewrite Dst in Done; injection Done as ->.
  exists ls,rt,z; split; [exact L|split;
   [exact En|split;[exact Run|reflexivity]]].
- destruct (bool_decide (tag=strlit "EvmErr")) eqn:Tag in A;
   [apply bool_decide_spec in Tag;subst tag|
    injection A as <- <-;discriminate B].
  destruct (FLOOKUP _ _) in A;
   [|injection A as <- <-;discriminate B].
  destruct (_ && _)%bool in A;
   [|injection A as <- <-;discriminate B].
  destruct o as [out|].
  + injection B as -> _.
    exact (False_rect _ (QcE.Yih QAA.Y6L eq_refl _ _ _ A)).
  + destruct (YhaE _ _ _ B) as [Bad|(_ & Same)]; [contradiction|].
    exfalso; apply Off; apply (YbqN u t Same); apply Yhbd.
    refine (Qdu.Yeuy _ _ _ A).
    exact (eq_trans (evaluate_code_invariant _ _ _ _ Run) (proj1 M)).
Qed.

Lemma frame_seq s t r :
 hit (Seq pc Y9g) s -> mapped s -> has_heap s ->
 evaluate (Seq pc Y9g,s)=(Some (panSem.Return r),t) ->
 ~YpH t -> bill s (Seq pc Y9g) (1+((1+pro_fee)+12)).
Proof.
intros R M H T Off.
destruct (pc_path _ _ _ M T Off)
 as (u & ls & rt & z & A & En & Run & Same).
refine (split_at _ _ _ _ (1+pro_fee) 12 R M A _
 (quoted Y9g 12 ltac:(d0lit) u)).
assert (Hit:hit prologue (set_locals ls (dec_clock s))).
{ eapply reached_child.
  - exact (reached_child _ _ _ _ _ _ R (seq_left_run _ _ _)).
  - exact (called_run _ _ _ _ _ _ _ En). }
intros o y k B Nt W; rewrite A in B; injection B as <- <-.
destruct En as (vs & Args & Look & Tick).
unfold pc in W; rewrite Ybn in W; cbn [work_layer] in W.
unfold Yi4 in W.
rewrite Args,Look,(proj2 (N.eqb_neq _ _) Tick),Run in W.
destruct (YaQ YI prologue (set_locals ls (dec_clock s))) as (j & J).
rewrite J in W; injection W as <-.
destruct (pro_zero _ _ Hit M H Run _ _ _ Run ltac:(discriminate) J)
 as (K & Keep).
change (j+YrH*room z<=pro_fee+YrH*room s) in K.
assert (G:globals u=globals z) by exact (f_equal snd Same).
assert (Room:room u=room z) by (unfold room;rewrite G;reflexivity).
split.
- change (1+(j+0)+YrH*room u<=1+pro_fee+YrH*room s); lia.
- intros _; pose proof (Keep eq_refl) as Kept.
  unfold has_heap in *; rewrite G; exact Kept.
Qed.

Lemma live s t r :
 hit (Yh guestFn_frame_start) s -> mapped s -> has_heap s ->
 evaluate (Yh guestFn_frame_start,s)=(Some (panSem.Return r),t) ->
 ~YpH t -> bill s (Yh guestFn_frame_start) live_fee0.
Proof.
intros R M H T Off.
refine (bind_return _ _ _ _ _ _ _ _ R T _).
intros v u Ru U Eq.
refine (bind_return _ _ _ _ _ _ _ _ Ru U _).
intros w z Rz Z Ez.
refine (frame_seq _ _ _ Rz M H Z _).
intro Bad; exact (Off (YbqN z t (eq_sym (eq_trans Ez Eq)) Bad)).
Qed.

Lemma direct (s:St) f b n :
 mapped s ->
 FLOOKUP Yi f=Some ([],(b,One)) ->
 (forall ls rt,QJ.entry_call s f [] b ls rt ->
   bill (set_locals ls (dec_clock s)) b n) ->
 bill s (panLang.Call (Some (None,None)) f []) (1+n).
Proof.
intros M Fn P r t k B Nt W.
rewrite Ybn in W; cbn [work_layer] in W; unfold Yi4 in W.
rewrite evaluate_eqn in B; cbn [evaluate_body] in B.
change (YI (panLang.Call (Some (None,None)) f [])) with 1 in W.
assert (Args:extra.OPT_MMAP (eval s) []=Some []) by reflexivity.
rewrite ?Args in B,W.
destruct (lookup_code (code s) f []) as [[body [ls rt]]|] eqn:L;
 [|injection W as <-;injection B as <- <-;
   split;[cbn [owed resumes];lia|discriminate]].
destruct (clock s=?0) eqn:Z; [injection B as <- _;contradiction|].
apply N.eqb_neq in Z; rewrite fix_clock_evaluate in B.
pose proof (Yai s _ _ _ _ _ _ _ _ (proj1 M) Fn L) as ->.
assert (En:QJ.entry_call s f [] b ls rt) by (exists []; auto).
set (h:=set_locals ls (dec_clock s)) in *.
destruct (evaluate (b,h)) as [o z] eqn:Run.
assert (Good:o<>Some TimeOut)
 by (intros ->;injection B as <- _;contradiction).
destruct (YaQ YI b h) as (j & J); rewrite J in W.
destruct (P _ _ En _ _ _ Run Good J) as (X & Y).
change (room h) with (room s) in X.
assert (W0:k=1+j)
 by (destruct o as [[]|];injection W as <-;change (1+(j+0)=1+j);lia).
subst k; clear W.
destruct o as [res|]; [destruct res|].
all: cbn beta iota in B.
all: try (exfalso; exact (Good eq_refl)).
all: try (destruct (negb _) in B).
all: injection B as <- <-.
all: split.
all: try (unfold owed, room in *; cbn [resumes globals empty_locals set_locals dec_clock set_clock] in *; lia).
all: try discriminate; intros _; exact (Y eq_refl).
Qed.

Lemma live_start s u :
 hit Qcl.start_call s -> mapped s -> has_heap s ->
 evaluate (Qcl.start_call,s)=(None,u) -> ~YpH u ->
 bill s Qcl.start_call (1+live_fee0).
Proof.
intros R M H T Off.
refine (direct s (strlit "frame_start") (Yh guestFn_frame_start) _ M _ _).
- d0lit.
- intros ls rt En.
  destruct (Qav.YbI _ _ _ _ _ T Logic.I)
   as (vs & p & l & a & v & z & A & L & Run & _ & ->).
  pose proof En as (vs' & A' & L' & _).
  rewrite A in A'; injection A' as <-.
  rewrite L' in L; injection L as <- <- <-.
  exact (live _ _ _
   (reached_child _ _ _ _ _ _ R (called_run _ _ _ _ _ _ _ En))
   M H Run Off).
Qed.

Lemma short_drive s :
 stopped x -> hit YDi s -> YpH s -> mapped s -> has_heap s ->
 bill s YDi (1+((1+closed)+2)).
Proof.
intros Stop R Mark M H.
refine (seq_at YrH s drive child_ret (1+closed) 2 _ _).
- refine (direct s (strlit "run_frames") driver _ M _ _).
  + d0lit.
  + intros ls rt En.
    refine (Stop (set_locals ls (dec_clock s)) _ Mark M H).
    exact (reached_child _ _ _ _ _ _
     (reached_child _ _ _ _ _ _ R (seq_left_run _ _ _))
     (called_run _ _ _ _ _ _ _ En)).
- intros u L Hu.
  exact (quoted child_ret 2 ltac:(d0lit) u
   (reached_child _ _ _ _ _ _ R (seq_right_run _ _ _ _ L))
   (YP _ _ _ _ L M) Hu).
Qed.

Lemma launch_ok : stopped x -> fixed Qcl.Ycq launch.
Proof.
intros Stop s R M H.
pose proof (reached_child _ _ _ _ _ _ R
 (seq_left_run Qcl.start_call YDi s)) as L.
assert (Pay:forall n,bill s Qcl.Ycq n ->
 n<=launch -> bill s Qcl.Ycq launch).
{ intros n P Le r t j B Nt W.
  destruct (P r t j B Nt W) as (X & Y); split; [lia|exact Y]. }
destruct (classic (exists u:St,
 evaluate (Qcl.start_call,s)=(None,u) /\ ~YpH u))
 as [(u & T & Off)|Other].
- refine (Pay _ (split_at _ _ _ _ _ 658482207543723656 R M T
   (live_start _ _ L M H T Off)
   (quoted YDi 658482207543723656 ltac:(d0lit) u)) _).
  apply N.leb_le; d0lit.
- refine (Pay _ (seq_at YrH s Qcl.start_call YDi
   669307660263138894 (1+((1+closed)+2))
   (quoted Qcl.start_call 669307660263138894 ltac:(d0lit) s L M H)
   _) _).
  + intros u T Hu.
    assert (Mark:YpH u).
    { destruct (classic (YpH u)) as [P|N].
      - exact P.
      - exfalso;apply Other;exists u;auto. }
    exact (short_drive _ Stop
     (reached_child _ _ _ _ _ _ R (seq_right_run _ _ _ _ T))
     Mark (YP _ _ _ _ T M) Hu).
  + apply N.leb_le; d0lit.
Qed.
End Row.

Local Abbreviation pre d n :=
 (QbVR.prefix_quote 400%nat n plain prices rates d).

Definition back := Eval vm_compute in
 match pre 3%nat launch prepared with Some n=>n|_=>0 end.

Definition mid := Eval vm_compute in
 match exit_quote plain prices rates preparation with
 | Some o=>o | _=>(None,0) end.

Definition center := Eval vm_compute in worst (YbkR mid (Some back,back)).

Definition front := Eval vm_compute in
 match pre 6%nat center Ycl with Some n=>n|_=>0 end.

Definition message := Eval vm_compute in
 match rates (strlit "process_message") with
 | Some n=>n-saving | _=>0 end.

Definition depth := (strlit "process_message",message)::normal_depth_rows.
Local Opaque back mid center front message.

Lemma depth_ok (x:St) (E:Ykr Yar x prices) (D:Yfq YrH Yar x rates) :
 stopped x -> Yfq YrH Yar x (Ydb depth).
Proof.
intro Stop.
assert (P:forall d n p a,pre d n p=Some a ->
 Ych YrH Yar x (QbVR.stop_at d p) n -> Ych YrH Yar x p a).
{ intros d n.
  exact (QbVR.prefix_ok 400%nat n plain prices rates YrH Yar x
    (YNd _ _ [] _ E (List.Forall_nil _)) E D d). }
assert (B:Ych YrH Yar x prepared back).
{ refine (P 3%nat launch prepared back _ (launch_ok x E D Stop)).
  d0lit. }
assert (A:YWI YrH Yar x preparation mid).
{ refine (YiGb plain prices rates YrH Yar x
   (YNd _ _ [] _ E (List.Forall_nil _)) E D preparation mid _).
  d0lit. }
assert (C:Ych YrH Yar x (Seq preparation prepared) center).
{ assert (Eq:worst (YbkR mid (Some back,back))=center)
    by (vm_cast_no_check (eq_refl center)).
  rewrite <- Eq.
  exact (Yb5o YrH Yar x _ _
   (Yb5n YrH Yar x _ _ _ _ A (Yb5L YrH Yar x _ _ B))). }
refine (QaSb.Y38 YrH Yar x normal_depth_rows
 (strlit "process_message") Ycl message _ _ D).
- d0lit.
- refine (Y8r YrH Yar x Ycl front message
   (P 6%nat center Ycl front _ C) _).
  + d0lit.
  + apply N.leb_le; d0lit.
Qed.

Local Abbreviation create :=
 (QbVR.prefix_quote 10%nat tail_fee plain prices
  (Ydb depth) 6%nat QcQ.creation_body).

Definition create_fee := Eval vm_compute in
 match create with Some n=>n|_=>0 end.

Lemma create_ok : create=Some create_fee.
Proof. d0lit. Qed.

Definition creates := (strlit "process_create_message",create_fee)::depth.

Definition rows := Eval vm_compute in
 match way_table [] prices creates [strlit "process_message_call"] with
 | Some l=>l | _=>[] end.

Local Opaque rows create_fee.

Lemma rows_ok :
 way_table [] prices creates [strlit "process_message_call"]=Some rows.
Proof. d0lit. Qed.
End Depth0Precompile.

Module TxPrice28744.
Import QI5 QOa QQa QT6 Qig QarA QVe Lia Q1A QQw Qvq QfG Qzn Q6J.
Import QCn Qtb QaKV QaIx Qasp Qad9 QaBL QaOm QaL9 QaM9 Q7Y QjQ panLang ffi.
Import string mlstring Base extra GasLimit Submission Relations panSem lemmas asm finite_map alist panProps words.
Import alignment option ZArith Classical SourceAllocation Ast Challenge NatE Observations SourceSemantics SubmissionModel pan_commonProps HostMemory Classical_Prop.
Import list rich_list FunctionalExtensionality PropExtensionality List Q9I Q9R QOo Qalw Qms QUw Q7x QaeD QWj.
Import Qbo QBS QaL Qc4 QQ QG QN QJ Qaf Qaa Qcq QaO Qar Qas.
Import Qac QU Qab Qtm Qa2 ProtectedGlobal Q3U QT QQL Q3L Q5o Q4E QaM Qn0.
Import Qaw Qat Qam QA9 Q3K Quu Ql7 QcR Q6s QpB Qbu Q5p QVq QMX.
Import QaaN Q1u Qbe Qa3 Qei Qiw QbD Qc2 QgF QZ3 Qa8 Q9G Qah Qc1.
Import QEd Qiu QaAj Qb0 QJO Qtp QbK Qcg Qdv QaTl QadV Qd5 QaLb QdR.
Import Qa4 QfT Qd8 Qct QeZ QcG Qde Qa0 Qfa Qbz QbO QcS Qef QcN.
Import Qgy QeB Qanm Qcw Q49 QbN QasC QaWg Q0w QaPq QnV Qbw QaH Qay.
Import Qa5 QaRZ Qax QaZ QaU Qxb Qbk QZZ QEY Qk1 Qgi Qgl QdC QX6.
Import QaZp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaU Qaa QvI Qa2s QaVJ Qb09 QzC QaP Qh4 QnC QaPE QaT8 Qt9 QuR Qa1w.
Import QmQ Qat4 QaQQ Qam Qb0 Qb6 Q0K QaSb Qbhg QbsW.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QbES Qb0J QbL2 QRM QbQS QbBx QiJ Q5l Qws Qb6W Qb6X Qbvl QaaI QJv.
Import QKE QbL3 Qb0M QbcM QbVz Qcfa Qb0 FramesFix.
Import QdYm QbRh Qcfb QaBO QbQ8 Qco4 Qb7J Qcfe.
Import QcQ QbVP.
Import WarmLoopsFix QbVP.
Import Qcfg QcA8.
Import QbIH Qb7K.
Import QcSd Qaw.
Import TxFix.
Local Opaque TxCharge28744.surcharge QbVR.prefix_quote Yh7 YoU message_rows row_table
  way_table exit_price row_price row_quote YKK YeS TxCopy28744.tx_loops copy_price warm_price
  slots_price YaVt YaUB del_paid_price deep_quote depth_rows pre_rows
  normal_depth_rows normal_pre_rows.
Local Abbreviation pre_plain:=(deep_quote live_mark live_fee(YKK TxCopy28744.tx_loops(Yh7 sign_tx)) (Yh7 sign_tx) (Ydb pre_rows)400%nat).
Local Abbreviation small_quote:=(TxCharge28744.surcharge YrH small_entry pre_plain(Yh7 sign_tx) (Ydb pre_rows)).
Definition later_cost:=Eval vm_compute in match small_quote later_op with Some n=>n|None=>0 end.
Lemma later_ok:YOa(small_quote later_op)later_cost=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition small_flat:=Eval vm_compute in 1+N.max first_cost(first_cost+later_cost-credit_rate*22000).
Lemma reduced:forall d,1+N.max first_cost(first_cost+(later_cost+both_bytes*d)-credit_rate*22000)<=small_flat+both_bytes*d.
Proof.
intros d;change small_flat with(1+N.max first_cost(first_cost+later_cost-credit_rate*22000));lia.
Qed.
Section Transaction.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Theorem both_local:TxCharge28744.allocated QG.entry_call start ->(forall x,reached QG.entry_call start Yar x ->Y7 x) ->List.Forall(Ycg QG.entry_call start)YoU ->Ych YrH QG.entry_call start(Yh guestFn_set_delegation)SignerFix.signer_flat ->
(WarmFix.evidence start /\ row_counts start) ->YaaG QG.entry_call start TxCopy28744.tx_loops ->Ycj QG.entry_call start(Yh guestFn_encode_receipt)receipt_price ->
Ycj QG.entry_call start(Yh guestFn_state_restore)Qbvw.capped_restore_price ->
Ych YrH QG.entry_call start(Yh guestFn_state_restore)RestoreFix.open_fee ->
(forall u,reached QG.entry_call start Yiv u ->Ycj Yiv u(Yh guestFn_state_restore)Q4n.YRm) ->
(forall sys s,reached QG.entry_call start Yar sys ->reached Yar sys merge_program s ->Qdx.YbV s merge_program Y50) ->
Ych YrH QG.entry_call start Y7D DelFix.del_paid_price ->
forall x,reached QG.entry_call start Yar x ->mapped x ->has_heap x ->cheap_destroys Yar x ->Ych YrH Yar x(Yh guestFn_run_frames)FramesFix.open_frames_total ->
forall d,Ych YrH Yar x YaiT(low_builder+low_both*d) ->
Ycj Yar x merge_program(Yakd+Y8d*d) ->
Yga credit_rate x Yar(small_flat+both_bytes*d).
Proof.
intros Hot Arenas G Rows Counts Loops Receipt Undo Restore Quick Merge Sweep x Rx Mx Hx Destroy Frames d Builder Cheap.
assert(Gl:List.Forall(Ycg Yar x)sign_tx).
{ apply List.Forall_cons;[refine(QaSb.put_given _ _ _ _ _ _(Yfu _ _ _ _ Qdhe.YilL));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end|].
apply List.Forall_cons;[refine(QaSb.put_given _ _ _ _ _ _(YaMC _ _ _ _ Rx _ _ Undo));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end|].
apply List.Forall_cons;[exact(put_given _ _ _ _ _ YcNx(YaMC _ _ _ _ Rx _ _ Receipt))|].
apply List.Forall_cons;[refine(put_given _ _ _ _ _ YaNq _);intros s r t k R _;exact(Merge x s Rx R r t k)|].
apply(check_ok _ _ _ M Rx);apply(YeBO _ _ _ M Rx);apply YdTh;[exact Destroy|];refine(List.Forall_impl _ _ G);intros a;exact(YaHA _ _ _ _ Rx a). }
pose proof(YIu Yar x sign_tx Gl)as E.
assert(Seed:Yfq YrH Yar x(Ydb pre_seed))by exact(Y38 _ _ _ _ _ _ _ YkLA(YoE _ _ _ _ _ _ _ Rx Restore) (Y38 _ _ _ _ _ _ _ YkbT(modexp_paid Yar x) (Y38 _ _ _ _ _ _ _ YcNt Frames(Y38 _ _ _[]_ _ _ Ybqk(YoE _ _ _ _ _ _ _ Rx Rows) (Yakm _ _ _))))).
pose proof(way_table_ok YrH Yar x[] (Yh7 sign_tx)_ E(List.Forall_nil _)pre_seed depth_rows Seed depth_checked)as Depth.
assert(Tail:Ych YrH Yar x Yiv tail_fee).
{ intros u Hit Mu Hu.
assert(Special:List.Forall(Ycg Yiv u)tail_tx).
{ apply List.Forall_cons.
- refine(QaSb.put_given _ _ _ _ _ _(Quick u(Yn _ _ _ _ _ _ Rx Hit)));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end.
- refine(List.Forall_impl _ _ Gl);intros a;exact(YaHA _ _ _ _ Hit a). }
pose proof(YIu _ _ _ Special)as ET.
exact(Ycmv _ _ _ YrH Yiv u(YNd _ _[]_ ET(List.Forall_nil _))ET(Yakm _ _ _)_ _ tail_checked u(reached_root _ _)Mu Hu). }
assert(Created:Yfq YrH Yar x(Ydb create_rows)).
{ refine(YLy _ _ _ _ _ _ Depth _).
intros ps p rt L;assert(Fn:FLOOKUP Yi(strlit "process_create_message")=Some([(strlit "msg",One)],(creation_body,One)))by(match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end).
rewrite Fn in L;injection L as <- <- <-.
refine(QbVR.prefix_ok 10%nat tail_fee _ _ _ YrH Yar x
(YNd _ _[]_ E(List.Forall_nil _))E Depth 6%nat _ _ creation_checked _).
rewrite tail_position;exact Tail. }
pose proof(way_table_ok YrH Yar x[] (Yh7 sign_tx)_ E(List.Forall_nil _)create_rows pre_rows Created pre_rows_are)as Paid.
assert(Marked:forall p,live_mark p=true ->Ych YrH Yar x p(live_fee p)).
{ intros p Mk s R;pose proof(Yn _ _ _ _ _ _ Rx R)as Rs.
unfold live_mark in Mk;unfold live_fee.
destruct Yc7p as(_ & R2 & R3 & _);destruct Yc9J as(_ & _ & _ & S4 & S5 & _).
pose proof(YIu QG.entry_call start YoU G)as Orig.
assert(Empty:YaaG QG.entry_call start[])by apply List.Forall_nil.
destruct(warm_mark p)eqn:Wa.
{ pose proof(Yc9 _ _ _ _ _(proj1 M)Rs Wa)as In;rewrite S4 in In;destruct In as[<-|[]].
exact(warm_live start M Counts _(YNd _ _[]_ Orig Empty _ _(some_value _ _ R2))s Rs). }
destruct(Y6E p)eqn:Sl.
{ pose proof(Yc9 _ _ _ _ _(proj1 M)Rs Sl)as In;rewrite S5 in In;destruct In as[<-|[]].
exact(slots_live start M Counts _(YNd _ _[]_ Orig Empty _ _(some_value _ _ R3))s Rs). }
pose proof(Yc9 _ _ _ _ _(proj1 M)Rs Mk)as In;rewrite YdbX in In;destruct In as[<-|[]];exact(Sweep s Rs). }
assert(Plain:forall p n,pre_plain p=Some n ->Ych YrH Yar x p n).
{ exact(deep_quote_ok live_mark live_fee _ _(Ydb pre_rows)400%nat YrH Yar x(YNd Yar x TxCopy28744.tx_loops(Yh7 sign_tx)E(YcXg _ _ _ _ Rx _ Loops))E Paid Marked). }
assert(Body:Ych YrH Yar x(Yh guestFn_incorporate_tx_into_block) (small_entry+both_bytes*d)).
{ rewrite incorporation_body_exact.
assert(Ret:Ych YrH Yar x short_exit exit_fee).
{ exact(Yatu YrH Yar x[] (Yh7 sign_tx) []short_exit exit_fee E(List.Forall_nil _) (Yakm _ _ _) (some_value _ _ exit_ok)). }
assert(Exit:Ych YrH Yar x YbuC(small_exit+Y8d*d)).
{ eapply Y8r;[refine(paid_seq _ _ _ Y51 short_exit _ _ _ Ret)|].
- apply(paid_call _ _ _ _ _ _(Yakd+Y8d*d)0).
+ intros ps body rt H;pose proof YaNq as D;rewrite H in D;injection D as ->.
exact(YFS YrH Yar x merge_program(Yakd+Y8d*d)ltac:(match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end)Cheap).
+ match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end.
+ intros;discriminate.
- unfold small_exit,Y51;lia. }
eapply Y8r;[refine(paid_seq _ _ _ YbG YbuC _ _ _ Exit)|].
- apply(paid_call _ _ _ _ _ _(low_builder+low_both*d)0).
+ intros ps body rt H;pose proof Ybp9 as D;rewrite H in D;injection D as ->;exact Builder.
+ match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end.
+ intros;discriminate.
- change small_entry with(1+(YI YbG+(low_builder+0)+small_exit)).
unfold YbG,both_bytes;rewrite N.mul_add_distr_r;lia. }
assert(First:forall c,Ych c Yar x first_op first_cost).
{ intro c;exact(Yatu c Yar x[] (Yh7 sign_tx) []first_op first_cost E(List.Forall_nil _) (Yakm _ _ _) (some_value _ _ first_ok)). }
assert(LocalHot:TxCharge28744.allocated Yar x).
{ destruct Hot as (Tables & Factories). split.
  - intros pp uu h rr. exact (Tables pp uu h (Yn _ _ _ _ _ _ Rx rr)).
  - intros pp uu h rr. exact (Factories pp uu h (Yn _ _ _ _ _ _ Rx rr)). }
pose proof(some_value _ _ later_ok)as Computed.
pose proof(TxCharge28744.surcharge_ok YrH small_entry pre_plain(Yh7 sign_tx) (Ydb pre_rows)Yar x(both_bytes*d)LocalHot)as StageOne.
pose proof(StageOne Plain E Paid Body)as StageTwo.
pose proof(StageTwo later_op later_cost Computed)as Later.
assert(Lift:Ych credit_rate Yar x later_op(later_cost+both_bytes*d)).
{ intros z Rz Mz Hz;exact(Later z Rz Mz Hz). }
pose proof(YeSp credit_rate Yar x first_op later_op first_cost(later_cost+both_bytes*d)first_cost
(First _) (First _)Lift x(reached_root _ _)Mx Hx(fun mid=>fresh_room x mid Mx(Arenas x Rx)))as Z.
intros r t n Ev Nt W;destruct(Z _ _ _ Ev Nt W)as[X H];split;[|exact H].
exact(N.le_trans _ _ _ X(proj1(N.add_le_mono_r _ _ _) (reduced d))).
Qed.
End Transaction.
Import QbL3 RateHashes.
Definition both_iteration_rows:list(mlstring*N):=[(strlit "process_transaction",small_flat);(strlit "decode_transaction",transaction_paid)].
Definition both_iteration_flat:=Eval vm_compute in match row_price[] (Yh7 YoU)both_iteration_rows Yd1 with Some n=>n|None=>0 end.
Lemma both_iteration_computed:YOa(row_price[] (Yh7 YoU)both_iteration_rows Yd1)both_iteration_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Section Transaction.
Context(start:state 64 HostMemory.HostMemory).
Theorem both_iteration_paid:List.Forall(Ycg QG.entry_call start)YoU ->Ych both_rate QG.entry_call start Yar small_flat ->
Ych both_rate QG.entry_call start Yd1 both_iteration_flat.
Proof.
intros G P;refine(Yatu both_rate QG.entry_call start[] (Yh7 YoU)both_iteration_rows Yd1 both_iteration_flat(YIu _ _ _ G) (List.Forall_nil _)_(some_value _ _ both_iteration_computed)).
refine(Y38 _ _ _ _ _ _ _ YcNB P(Y38 _ _ _[]_(Yh guestFn_decode_transaction)_ _ _(Yakm _ _ _))).
- match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end.
- intros s At Ms Hs;refine(YPG decode_rate both_rate _ _ _ _ _ Ms Hs(RateHashes.transaction_ok _ _ s At Ms Hs));[apply N.leb_le;vm_cast_no_check(eq_refl true)|vm_cast_no_check(eq_refl true)].
Qed.
End Transaction.
Local Opaque Depth0Precompile.rows.
Local Abbreviation normal_pre_plain:=(deep_quote live_mark live_fee(YKK TxCopy28744.tx_loops(Yh7 sign_tx)) (Yh7 sign_tx) (Ydb Depth0Precompile.rows)400%nat).
Local Abbreviation normal_small_quote:=(TxCharge28744.surcharge YrH small_entry normal_pre_plain(Yh7 sign_tx) (Ydb Depth0Precompile.rows)).
Definition normal_later_cost:=Eval vm_compute in match normal_small_quote later_op with Some n=>n|None=>0 end.
Lemma normal_later_ok:YOa(normal_small_quote later_op)normal_later_cost=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition normal_small_flat:=Eval vm_compute in 1+N.max first_cost(first_cost+normal_later_cost-credit_rate*22000).
Lemma normal_reduced:forall d,1+N.max first_cost(first_cost+(normal_later_cost+both_bytes*d)-credit_rate*22000)<=normal_small_flat+both_bytes*d.
Proof.
intros d;change normal_small_flat with(1+N.max first_cost(first_cost+normal_later_cost-credit_rate*22000));lia.
Qed.
Section Transaction.
Context(start:state 64 HostMemory.HostMemory) (M:mapped start).
Theorem normal_both_local:TxCharge28744.allocated QG.entry_call start ->(forall x,reached QG.entry_call start Yar x ->Y7 x) ->List.Forall(Ycg QG.entry_call start)YoU ->Ych YrH QG.entry_call start(Yh guestFn_set_delegation)SignerFix.signer_flat ->
(WarmFix.evidence start /\ row_counts start) ->YaaG QG.entry_call start TxCopy28744.tx_loops ->Ycj QG.entry_call start(Yh guestFn_encode_receipt)receipt_price ->
Ycj QG.entry_call start(Yh guestFn_state_restore)Qbvw.capped_restore_price ->
(forall u,reached QG.entry_call start Yiv u ->Ycj Yiv u(Yh guestFn_state_restore)Q4n.YRm) ->
(forall sys s,reached QG.entry_call start Yar sys ->reached Yar sys merge_program s ->Qdx.YbV s merge_program Y50) ->
Ych YrH QG.entry_call start Y7D DelFix.del_paid_price ->
forall x,reached QG.entry_call start Yar x ->mapped x ->has_heap x ->cheap_destroys Yar x ->Ych YrH Yar x(Yh guestFn_run_frames)FramesFix.joint_frames_total ->
Ych YrH Yar x(Yh guestFn_state_restore)RestoreFix.YdQI ->
Depth0Precompile.stopped x ->
forall d,Ych YrH Yar x YaiT(low_builder+low_both*d) ->
Ycj Yar x merge_program(Yakd+Y8d*d) ->
Yga credit_rate x Yar(normal_small_flat+both_bytes*d).
Proof.
intros Hot Arenas G Rows Counts Loops Receipt Undo Quick Merge Sweep x Rx Mx Hx Destroy Frames Restore Stop d Builder Cheap.
assert(Gl:List.Forall(Ycg Yar x)sign_tx).
{ apply List.Forall_cons;[refine(QaSb.put_given _ _ _ _ _ _(Yfu _ _ _ _ Qdhe.YilL));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end|].
apply List.Forall_cons;[refine(QaSb.put_given _ _ _ _ _ _(YaMC _ _ _ _ Rx _ _ Undo));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end|].
apply List.Forall_cons;[exact(put_given _ _ _ _ _ YcNx(YaMC _ _ _ _ Rx _ _ Receipt))|].
apply List.Forall_cons;[refine(put_given _ _ _ _ _ YaNq _);intros s r t k R _;exact(Merge x s Rx R r t k)|].
apply(check_ok _ _ _ M Rx);apply(YeBO _ _ _ M Rx);apply YdTh;[exact Destroy|];refine(List.Forall_impl _ _ G);intros a;exact(YaHA _ _ _ _ Rx a). }
pose proof(YIu Yar x sign_tx Gl)as E.
assert(Seed:Yfq YrH Yar x(Ydb normal_pre_seed))by exact(Y38 _ _ _ _ _ _ _ YkLA Restore (Y38 _ _ _ _ _ _ _ YkbT(modexp_paid Yar x) (Y38 _ _ _ _ _ _ _ YcNt Frames(Y38 _ _ _[]_ _ _ Ybqk(YoE _ _ _ _ _ _ _ Rx Rows) (Yakm _ _ _))))).
pose proof(way_table_ok YrH Yar x[] (Yh7 sign_tx)_ E(List.Forall_nil _)normal_pre_seed normal_depth_rows Seed normal_depth_checked)as OldDepth.
pose proof(Depth0Precompile.depth_ok x E OldDepth Stop)as Depth.
assert(Tail:Ych YrH Yar x Yiv tail_fee).
{ intros u Hit Mu Hu.
assert(Special:List.Forall(Ycg Yiv u)tail_tx).
{ apply List.Forall_cons.
- refine(QaSb.put_given _ _ _ _ _ _(Quick u(Yn _ _ _ _ _ _ Rx Hit)));match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end.
- refine(List.Forall_impl _ _ Gl);intros a;exact(YaHA _ _ _ _ Hit a). }
pose proof(YIu _ _ _ Special)as ET.
exact(Ycmv _ _ _ YrH Yiv u(YNd _ _[]_ ET(List.Forall_nil _))ET(Yakm _ _ _)_ _ tail_checked u(reached_root _ _)Mu Hu). }
assert(Created:Yfq YrH Yar x(Ydb Depth0Precompile.creates)).
{ refine(YLy _ _ _ _ _ _ Depth _).
intros ps p rt L;assert(Fn:FLOOKUP Yi(strlit "process_create_message")=Some([(strlit "msg",One)],(creation_body,One)))by(match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end).
rewrite Fn in L;injection L as <- <- <-.
refine(QbVR.prefix_ok 10%nat tail_fee _ _ _ YrH Yar x
(YNd _ _[]_ E(List.Forall_nil _))E Depth 6%nat _ _ Depth0Precompile.create_ok _).
rewrite tail_position;exact Tail. }
pose proof(way_table_ok YrH Yar x[] (Yh7 sign_tx)_ E(List.Forall_nil _)Depth0Precompile.creates Depth0Precompile.rows Created Depth0Precompile.rows_ok)as Paid.
assert(Marked:forall p,live_mark p=true ->Ych YrH Yar x p(live_fee p)).
{ intros p Mk s R;pose proof(Yn _ _ _ _ _ _ Rx R)as Rs.
unfold live_mark in Mk;unfold live_fee.
destruct Yc7p as(_ & R2 & R3 & _);destruct Yc9J as(_ & _ & _ & S4 & S5 & _).
pose proof(YIu QG.entry_call start YoU G)as Orig.
assert(Empty:YaaG QG.entry_call start[])by apply List.Forall_nil.
destruct(warm_mark p)eqn:Wa.
{ pose proof(Yc9 _ _ _ _ _(proj1 M)Rs Wa)as In;rewrite S4 in In;destruct In as[<-|[]].
exact(warm_live start M Counts _(YNd _ _[]_ Orig Empty _ _(some_value _ _ R2))s Rs). }
destruct(Y6E p)eqn:Sl.
{ pose proof(Yc9 _ _ _ _ _(proj1 M)Rs Sl)as In;rewrite S5 in In;destruct In as[<-|[]].
exact(slots_live start M Counts _(YNd _ _[]_ Orig Empty _ _(some_value _ _ R3))s Rs). }
pose proof(Yc9 _ _ _ _ _(proj1 M)Rs Mk)as In;rewrite YdbX in In;destruct In as[<-|[]];exact(Sweep s Rs). }
assert(Plain:forall p n,normal_pre_plain p=Some n ->Ych YrH Yar x p n).
{ exact(deep_quote_ok live_mark live_fee _ _(Ydb Depth0Precompile.rows)400%nat YrH Yar x(YNd Yar x TxCopy28744.tx_loops(Yh7 sign_tx)E(YcXg _ _ _ _ Rx _ Loops))E Paid Marked). }
assert(Body:Ych YrH Yar x(Yh guestFn_incorporate_tx_into_block) (small_entry+both_bytes*d)).
{ rewrite incorporation_body_exact.
assert(Ret:Ych YrH Yar x short_exit exit_fee).
{ exact(Yatu YrH Yar x[] (Yh7 sign_tx) []short_exit exit_fee E(List.Forall_nil _) (Yakm _ _ _) (some_value _ _ exit_ok)). }
assert(Exit:Ych YrH Yar x YbuC(small_exit+Y8d*d)).
{ eapply Y8r;[refine(paid_seq _ _ _ Y51 short_exit _ _ _ Ret)|].
- apply(paid_call _ _ _ _ _ _(Yakd+Y8d*d)0).
+ intros ps body rt H;pose proof YaNq as D;rewrite H in D;injection D as ->.
exact(YFS YrH Yar x merge_program(Yakd+Y8d*d)ltac:(match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end)Cheap).
+ match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end.
+ intros;discriminate.
- unfold small_exit,Y51;lia. }
eapply Y8r;[refine(paid_seq _ _ _ YbG YbuC _ _ _ Exit)|].
- apply(paid_call _ _ _ _ _ _(low_builder+low_both*d)0).
+ intros ps body rt H;pose proof Ybp9 as D;rewrite H in D;injection D as ->;exact Builder.
+ match goal with |- _=Some ?v=>vm_cast_no_check(eq_refl(Some v)) | |- _=true=>vm_cast_no_check(eq_refl true) end.
+ intros;discriminate.
- change small_entry with(1+(YI YbG+(low_builder+0)+small_exit)).
unfold YbG,both_bytes;rewrite N.mul_add_distr_r;lia. }
assert(First:forall c,Ych c Yar x first_op first_cost).
{ intro c;exact(Yatu c Yar x[] (Yh7 sign_tx) []first_op first_cost E(List.Forall_nil _) (Yakm _ _ _) (some_value _ _ first_ok)). }
assert(LocalHot:TxCharge28744.allocated Yar x).
{ destruct Hot as (Tables & Factories). split.
  - intros pp uu h rr. exact (Tables pp uu h (Yn _ _ _ _ _ _ Rx rr)).
  - intros pp uu h rr. exact (Factories pp uu h (Yn _ _ _ _ _ _ Rx rr)). }
pose proof(some_value _ _ normal_later_ok)as Computed.
pose proof(TxCharge28744.surcharge_ok YrH small_entry normal_pre_plain(Yh7 sign_tx) (Ydb Depth0Precompile.rows)Yar x(both_bytes*d)LocalHot)as StageOne.
pose proof(StageOne Plain E Paid Body)as StageTwo.
pose proof(StageTwo later_op normal_later_cost Computed)as Later.
assert(Lift:Ych credit_rate Yar x later_op(normal_later_cost+both_bytes*d)).
{ intros z Rz Mz Hz;exact(Later z Rz Mz Hz). }
pose proof(YeSp credit_rate Yar x first_op later_op first_cost(normal_later_cost+both_bytes*d)first_cost
(First _) (First _)Lift x(reached_root _ _)Mx Hx(fun mid=>fresh_room x mid Mx(Arenas x Rx)))as Z.
intros r t n Ev Nt W;destruct(Z _ _ _ Ev Nt W)as[X H];split;[|exact H].
exact(N.le_trans _ _ _ X(proj1(N.add_le_mono_r _ _ _) (normal_reduced d))).
Qed.
End Transaction.
End TxPrice28744.

Module TxRows28744.
Import QkM QQa QT6 Qig QarA QVe Lia Qzn Qtb Qad9 QaBL QaL9 Q7Y QjQ.
Import panLang ffi string mlstring Base extra GasLimit Submission Relations panSem lemmas asm finite_map alist.
Import panProps words alignment option ZArith Classical SourceAllocation Ast Challenge NatE Observations SourceSemantics SubmissionModel pan_commonProps.
Import HostMemory Classical_Prop list rich_list FunctionalExtensionality PropExtensionality List Qbo QaL Qc4 QG QN QJ Qaf.
Import Qcq QaO Qar Qas Qac QU Qtm ProtectedGlobal Qau Q3U QT Q3L QaM Qat.
Import QA9 Q3K Quu QcR Qbu QVq QMX Qbe Qa3 Qei QbD QgF Qa8 Qah.
Import Qiu QaAj QbK Qdv Qd5 QaLb QdR Qa4 QfT Qd8 Qct QeZ QcG Qde.
Import Qa0 Qfa Qbz QbO Qef QcN Qgy QeB Qcw QbN Q0w QaPq QnV Qbw.
Import QaH Qay Qa5 QaRZ Qax QaZ Qxb Qbk QZZ QEY Qgi Qgl QhM QkJ.
Import QdC QcB QbkA QaU Qaa QvI QaVJ Qb09 QzC QaP Qh4 QnC QaT8 Qt9.
Import QuR QmQ Qa83 Qam Qb0 Qb6 Q0K QaSb QbES Qb0J QbL2 QRM QbQS QbBx.
Import QiJ Qws Qb6W Qb6X QD0 QKE QbRh Qcfb Qcfc Qcfd Qco4 Qcfe QbVP Qcff.
Import Qcfg QdYm QcSl Qb7K.
Open Scope N_scope.
Import QdC QcB QaKY Qgl TxFix.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls Q0K.YoU TxCharge28744.surcharge.
Definition row_fee:=Eval vm_compute in RateCharge.row_fee both_rate TxPrice28744.normal_small_flat.
Theorem warm_tx_paid:Yjj YDV YDg ->YJF ->
 covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
 List.Forall(Ycg QG.entry_call start)YoU /\ Ych both_rate QG.entry_call start Yar TxPrice28744.small_flat).
Proof.
intros G Bl;
assert(D:Ydrn)by(refine(Yb9 _ _ _(YbXz Ydh Yf7));intros input ctxt s0 k H u R _;exact(H u R)).
refine(Yb9 _ _ _(YaI _ _(YaI _ _(YaI _ _(YaI _ _ Yh1 Ydh)YgnG) (YgK0 Ydh Yf7))(YaI _ _(YbEI G Bl)(YaI _ _(YaI _ _ WarmFix.covered covered_row_counts)(YaI _ _(YaI _ _ covered_receipt(YaI _ _ Qbvw.state_restore_covered Qco5.Yhg6))(YaI _ _(transaction_merge_work Ydh Yf7)(YaI _ _(BuilderFix.billed_delta Ydh Yf7)(YaI _ _(YaI _ _(Yfe0 Ydh Yf7)D)(YaI _ _(tx_frame_seed G Bl)(DelFix.deletions_paid_fix G Bl)))))))))).
intros input ctxt s0 k((((Setup & Facts) & Destroy) & Log) & (L & _) & Counts & (Receipt & Undo & Quick) & Merge & Bld & (Mrg & Dels) & (Frames & Rows) & Sweep).
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
unfold start_setup in Setup;pose proof(Yad _ _ _ Setup)as B.
destruct(YhG(set_clock k s0)M B(YhK _(proj1 M)Sites))as(U & P).
split;[exact L|].
intros x Rx Mx Hx;refine(YfVg credit_rate TxPrice28744.small_flat both_bytes x Mx Hx tx_floor_ok _).
intros d Delta Acc;refine(TxPrice28744.both_local _ M(conj (Yf8q _ M B U P) (TxBytes28744.entry_sites _ M B U P)) (fun x R=>YcNm _ x 0 M B U P(N.le_0_l _)R)L Rows Counts(TxCopy28744.sharpen _ M (proj2 Counts) L (Qcfb.tx_loops_ok _ M (proj2 Counts) Dels L Log))Receipt Undo(RestoreFix.YkBc _ _ k Setup M)Quick Merge Sweep x Rx Mx Hx(Destroy x Rx) (YoE _ _ _ _ _ _ _ Rx Frames)d(Bld x Rx d _ _)_).
- intros z Rz;exact(Acc(YhN 1 z)(You 1 _ _ _ _ Rz)).
- intros z Rz;exact(Delta(YhN 1 z)(You 1 _ _ _ _ Rz)).
- intros s r t j Rs _;exact(Mrg x s Rx Rs d Delta r t j).
Qed.
Theorem all_paid:Yjj YDV YDg ->YJF ->YGj both_rate Yd1 TxPrice28744.both_iteration_flat.
Proof.
intros G Bl;refine(Yb9 _ _ _(warm_tx_paid G Bl));intros input ctxt s0 k(L & T).
exact(TxPrice28744.both_iteration_paid _ L T).
Qed.
Theorem normal_paid:Yjj YDV YDg ->YJF ->QcSl.normal_rows both_rate row_fee.
Proof.
intros G Bl;
assert(D:Ydrn)by(refine(Yb9 _ _ _(YbXz Ydh Yf7));intros input ctxt s0 k H u R _;exact(H u R)).
refine(Yb9 _ _ _(YaI _ _(YaI _ _(YaI _ _(YaI _ _ Yh1 Ydh)YgnG) (YgK0 Ydh Yf7))(YaI _ _(YbEI G Bl)(YaI _ _(YaI _ _ WarmFix.covered covered_row_counts)(YaI _ _(YaI _ _ covered_receipt(YaI _ _ Qbvw.state_restore_covered(YaI _ _ Qco5.Yhg6 RestoreRows.covered)))(YaI _ _(transaction_merge_work Ydh Yf7)(YaI _ _(BuilderFix.billed_delta Ydh Yf7)(YaI _ _(YaI _ _(Yfe0 Ydh Yf7)D)(YaI _ _(YaI _ _(Depth0Precompile.covered G Bl)(FramesFix.joint_frames_hold G Bl))(YaI _ _(tx_frame_seed G Bl)(DelFix.deletions_paid_fix G Bl))))))))))).
intros input ctxt s0 k((((Setup & Facts) & Destroy) & Log) & (L & _) & Counts & (Receipt & Undo & Quick & Repairs) & Merge & Bld & (Mrg & Dels) & (Stops & Frames) & (_ & Rows) & Sweep).
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
unfold start_setup in Setup;pose proof(Yad _ _ _ Setup)as B.
destruct(YhG(set_clock k s0)M B(YhK _(proj1 M)Sites))as(U & P).
intros row fin Site Run Map Heap.
refine(RateCharge.row_paid _ row fin both_rate TxPrice28744.normal_small_flat M B U P Site Run Heap _ _).
- apply N.leb_le;vm_cast_no_check(eq_refl true).
- intros x Here Mx Hx.
pose proof(Yn _ _ _ _ _ _ Site Here)as Rx.
refine(YfVg credit_rate TxPrice28744.normal_small_flat both_bytes x Mx Hx tx_floor_ok _).
intros d Delta Acc;refine(TxPrice28744.normal_both_local _ M(conj (Yf8q _ M B U P) (TxBytes28744.entry_sites _ M B U P)) (fun x R=>YcNm _ x 0 M B U P(N.le_0_l _)R)L Rows Counts(TxCopy28744.sharpen _ M (proj2 Counts) L (Qcfb.tx_loops_ok _ M (proj2 Counts) Dels L Log))Receipt Undo Quick Merge Sweep x Rx Mx Hx(Destroy x Rx)(Frames row fin x Site Run Here)(RestoreRows.project YrH _ row fin x Repairs Site Run Here)(Stops row fin x Site Run Here)d(Bld x Rx d _ _)_).
+ intros z Rz;exact(Acc(YhN 1 z)(You 1 _ _ _ _ Rz)).
+ intros z Rz;exact(Delta(YhN 1 z)(You 1 _ _ _ _ Rz)).
+ intros s r t j Rs _;exact(Mrg x s Rx Rs d Delta r t j).
Qed.
End TxRows28744.

Module Tx28744.
Import Base Classical words finite_map string mlstring panLang panSem panProps Ast SourceSemantics.
Import QN QT QU QQ QJ QG Qaa Qaf Qad Qae Qai Qam Qay Qb0 Qib Qh4 QnC.
Import Qgi Qgl QhM Qau QdC QcB Q0K Qb0z Qced QaRr TxBytes28744.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst evaluate_decls Q0K.YoU TxCharge28744.surcharge.
Local Abbreviation S := (state 64 HostMemory.HostMemory).
Definition both_iteration_flat := TxPrice28744.both_iteration_flat.
Definition row_fee := TxRows28744.row_fee.
Definition live_rows : N := 8171.
Definition short_rows : N := 7084.

(* Re-evaluate both quote paths. These equalities check that the
   continuation subtractions stayed above zero at both new calls. *)
Definition extra_credit := LoopFix.R_exec * 376 + (10000000000000-1006200000000)*13098.
Lemma credit_bytes : TxBytes28744.transaction_bytes=22000+4248+1720+200+176.
Proof. vm_cast_no_check (eq_refl 28344). Qed.
Lemma tx_prices :
  TxPrice28744.small_flat+extra_credit=TxFix.small_flat /\
  TxPrice28744.normal_small_flat+extra_credit+Depth0Precompile.saving=TxFix.normal_small_flat.
Proof. split;apply N.eqb_eq;vm_cast_no_check (eq_refl true). Qed.
Lemma row_prices :
  both_iteration_flat+extra_credit=LoopFix.both_iteration_flat /\
  row_fee+extra_credit+Depth0Precompile.saving=LoopFix.row_fee.
Proof. split;apply N.eqb_eq;vm_cast_no_check (eq_refl true). Qed.

(* The normal quote covers every None result, even with fewer than
   two ticks left. Only a non-resuming exit needs the open quote. *)
Definition budget flat fixed count := flat + (4+fixed)*count.
Definition live_loop := Eval vm_compute in 4+budget both_iteration_flat row_fee live_rows.
Definition short_loop := Eval vm_compute in 4+budget both_iteration_flat row_fee short_rows.

Lemma ranked_loop (start:S) C flat fixed n :
  mapped start -> base_addr start=n2w 2701131776 ->
  YC QG.entry_call start 0 -> YB QG.entry_call start 0 ->
  Ych C QG.entry_call start Yd1 flat ->
  (forall s t,reached QG.entry_call start Yd1 s -> evaluate (Yd1,s)=(None,t) ->
    mapped s -> has_heap s -> Yga C s Yd1 fixed) ->
  (forall s,reached QG.entry_call start YeU s -> heap_rank s<=n) ->
  Ych C QG.entry_call start YeU (4+budget flat fixed n).
Proof.
intros Ms Base U P Flat Small Bound s At M Hs r t k E Good Work.
set (credit:=fun st:S => budget flat fixed (heap_rank st)).
destruct (QcA9.YhmJ C QG.entry_call start tx_guard Yd1 (fun st j=>j=credit st))
  with (n:=credit s) (s:=s) (r:=r) (t:=t) (k:=k) as (X & Heap);
  [|exact At|exact M|exact Hs|reflexivity|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map H -> G Nz Tick Step NT.
  assert (Row:reached QG.entry_call start Yd1 (dec_clock st))
    by (eapply reached_child;[exact Visit|eapply while_body_run;eassumption || lia]).
  destruct res as [exit|].
  - exists flat. split; [exact (Flat _ Row Map H)|].
    destruct exit; try solve [unfold credit,budget;lia].
    exfalso. exact (YFQ Yd1 eq_refl _ _ Step).
  - exists fixed. split; [exact (Small _ _ Row Step Map H)|].
    destruct (iteration_grows start (dec_clock st) u Ms Base U P Row Step) as (Lo & Up).
    pose proof (heap_rank_step st u Lo Up) as Drop.
    change (YI (While tx_guard Yd1)) with 4.
    exists (credit u). split; [unfold credit,budget;nia|].
    split; [reflexivity|unfold credit,budget;nia]. }
change (YI (While tx_guard Yd1)) with 4 in X.
specialize (Bound _ At).
split; [unfold credit,budget in *;nia|exact Heap].
Qed.

Lemma rank_bound (s:S) low n :
  QaS.YaG low (globals s) -> (2952790016-low)/28744<=n -> heap_rank s<=n.
Proof.
intros (hp & Ph & Low & High) Bound.
unfold heap_rank,row_bytes. rewrite (Ybsu s hp Ph).
change (w2n Yy) with 2952790016.
eapply N.le_trans; [|exact Bound]. apply N.Div0.div_le_mono. lia.
Qed.

Theorem warm_tx_paid : YGj LoopFix.C_new Yd1 both_iteration_flat.
Proof. exact (TxRows28744.all_paid (YaUP YaTe YaXD) QbEO.sharp_blob_price). Qed.
Theorem warm_normal : QcSl.normal_rows LoopFix.C_new row_fee.
Proof. exact (TxRows28744.normal_paid (YaUP YaTe YaXD) QbEO.sharp_blob_price). Qed.
Lemma live_price : 4+budget both_iteration_flat row_fee live_rows=live_loop.
Proof. vm_cast_no_check (eq_refl live_loop). Qed.
Lemma short_price : 4+budget both_iteration_flat row_fee short_rows=short_loop.
Proof. vm_cast_no_check (eq_refl short_loop). Qed.

Theorem live_loop_paid : YGj LoopFix.C_new YeU live_loop.
Proof.
rewrite <-live_price.
refine (Yb9 _ _ _ (YaI _ _ Yh1 (YaI _ _ Ydh (YaI _ _ warm_tx_paid warm_normal)))).
intros input ctxt s0 k (D & Facts & Flat & Small).
unfold start_setup in D. unfold Ygu in Facts. cbv zeta in Facts.
destruct Facts as (M & Sites & _).
pose proof (Qau.Yad _ _ _ D) as Base.
destruct (YhG (set_clock k s0) M Base (YhK _ (proj1 M) Sites)) as (U & P).
refine (ranked_loop _ _ _ _ _ M Base U P Flat Small _).
intros s At. refine (rank_bound s 2717909712 _ (Qcfh.YglU input ctxt s0 k s D M U P At) _).
apply N.leb_le. vm_cast_no_check (eq_refl true).
Qed.

Theorem short_loop_paid : covered_starts (fun _ _ s0 k =>
  ~QbVS.Ycbd (set_clock k s0) ->
  Ych LoopFix.C_new QG.entry_call (set_clock k s0) YeU short_loop).
Proof.
rewrite <-short_price.
refine (Yb9 _ _ _ (YaI _ _ Yh1 (YaI _ _ Ydh (YaI _ _ warm_tx_paid warm_normal)))).
intros input ctxt s0 k (D & Facts & Flat & Small) Large.
unfold start_setup in D. unfold Ygu in Facts. cbv zeta in Facts.
destruct Facts as (M & Sites & _).
pose proof (Qau.Yad _ _ _ D) as Base.
destruct (YhG (set_clock k s0) M Base (YhK _ (proj1 M) Sites)) as (U & P).
refine (ranked_loop _ _ _ _ _ M Base U P Flat Small _).
intros s At. refine (rank_bound s 2749148992 _ (QdYn.YjnW input ctxt s0 k s D M U P Large At) _).
apply N.leb_le. vm_cast_no_check (eq_refl true).
Qed.
End Tx28744.
