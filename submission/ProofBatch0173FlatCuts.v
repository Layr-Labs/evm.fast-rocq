From Candidate Require Import ProofBatch0003 ProofBatch0000 ProofBatch0007 ProofBatch0014 ProofBatch0154 ProofBatch0155 ProofBatch0019 ProofBatch0159 ProofBatch0001 ProofBatch0004 ProofBatch0005 ProofBatch0030 ProofBatch0013 ProofBatch0034 ProofBatch0043 ProofBatch0009 ProofBatch0012 ProofBatch0022 ProofBatch0006 ProofBatch0044 ProofBatch0024 ProofBatch0018 ProofBatch0035 ProofBatch0052 ProofBatch0070 ProofBatch0023 ProofBatch0039 ProofBatch0047 ProofBatch0042 ProofBatch0008 ProofBatch0015 ProofBatch0087 ProofBatch0148 ProofBatch0150 ProofBatch0021 ProofBatch0068 ProofBatch0151 ProofBatch0040 ProofBatch0017 ProofBatch0016 ProofBatch0041 ProofBatch0027 ProofBatch0020 ProofBatch0045 ProofBatch0026 ProofBatch0119 ProofBatch0010 ProofBatch0156 ProofBatch0060 ProofBatch0157 ProofBatch0168 ProofBatch0169 ProofBatch0170 ProofBatch0084 ProofBatch0093 ProofBatch0088 ProofBatch0091 ProofBatch0066 ProofBatch0036 ProofBatch0057 ProofBatch0054 ProofBatch0126 ProofBatch0138 ProofBatch0095 ProofBatch0081 ProofBatch0092 ProofBatch0123 ProofBatch0132 ProofBatch0146 ProofBatch0099 ProofBatch0059 ProofBatch0083 ProofBatch0105 ProofBatch0097 ProofBatch0100 ProofBatch0090 ProofBatch0067 ProofBatch0077 ProofBatch0080 ProofBatch0131 ProofBatch0082 ProofBatch0058 ProofBatch0147 ProofBatch0141 ProofBatch0142 ProofBatch0122 ProofBatch0089 ProofBatch0053 ProofBatch0065 ProofBatch0128 ProofBatch0121 ProofBatch0116 ProofBatch0120 ProofBatch0144 ProofBatch0149 ProofBatch0011 ProofBatch0086 ProofBatch0134 ProofBatch0061 ProofBatch0037 ProofBatch0063 ProofBatch0161 ProofBatch0162 ProofBatch0163 ProofBatch0164 ProofBatch0046 ProofBatch0166 ProofBatch0160 ProofBatch0165 ProofBatch0152 ProofBatch0025 ProofBatch0038 ProofBatch0055 ProofBatch0071 ProofBatch0051 ProofBatch0074 ProofBatch0125 ProofBatch0078 ProofBatch0075 ProofBatch0073 ProofBatch0137 ProofBatch0136 ProofBatch0114 ProofBatch0124 ProofBatch0133 ProofBatch0062 ProofBatch0069 ProofBatch0129 ProofBatch0139 ProofBatch0079 ProofBatch0118 ProofBatch0140 ProofBatch0112 ProofBatch0111 ProofBatch0106 ProofBatch0076 ProofBatch0056 ProofBatch0072 ProofBatch0049 ProofBatch0117 ProofBatch0029 ProofBatch0050 ProofBatch0158 ProofBatch0167 ProofBatch0028 ProofBatch0031 ProofBatch0032 ProofBatch0033 ProofBatch0104 ProofBatch0064 ProofBatch0094 ProofBatch0096 ProofBatch0098 ProofBatch0101 ProofBatch0102 ProofBatch0103 ProofBatch0107 ProofBatch0127 ProofBatch0130 ProofBatch0145 ProofBatch0171.
From Candidate Require Import ProofBatch0172Heap ProofBatch0172EndRate ProofBatch0172TightEnd ProofBatch0172RateFix.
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
From Stdlib Require Lia List Relations ZArith Classical_Prop NArith.
From Galette.cakeml.pancake.proofs Require pan_globalsProof loop_liveProof crep_arithProof crep_to_loopProof pan_to_wordProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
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
Import Lia List Relations ZArith Classical_Prop NArith.
Import Classical_Prop FunctionalExtensionality PropExtensionality.

Module ThinMerkleFix.
Import Base Classical words lemmas finite_map extra string mlstring panLang panSem panProps Ast SourceSemantics.
Import QaH QT QN QU QQ Qay Qdt Qb3 Qb6 Qdx Qdn QJ Qaa QzL Qex QVA Qau Qaj.
Import Qa2u Qban QcRC Qcpa QdYw Qdhj QdYr.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst evaluate_decls source_work fast_leaves.

(* The active-fields bitmap sees 19 fields in the payload and 5 in
   the request container. Price the actual calls with this range. *)
Definition fields:=take [] (fast_leaves,[]) (Row 21 "htr_pcontainer" [top;(0,19);top]).
Definition literal p:=option_map rc (body_price (fst fields) (snd fields) 0 p []).
Local Opaque Qdhj.price Qdhj.known.
Lemma literal_ok {F} p n:literal p=Some n -> @Ycm F YI p n.
Proof.
assert(G:good F fields).
{ unfold fields;refine(take_good F [] (List.Forall_nil _)(fast_leaves,[]) _ _);split;[exact fast_sound|constructor]. }
destruct G as[Env Rows].
unfold literal,body_price;destruct(price _ _ _ _ _)as[o|]eqn:Q;[|discriminate].
intros[= <-]s r t k M E Nt W.
exact(proj1(price_sound _ _ 0 F(known_ok F _ _ Env Rows)(loop_ok F _ Env)
 p s [] o M(knows_none F s)Q r t k E Nt W)).
Qed.

Module RequestKinds.
Import QaP Qa3D Qa7J Qbqx QcRy Qdf6 Qdhk Qdhl QcSp QAi Qaw Qrp.
(* Keep the dispatch tag throughout the loop. Its literal value selects
   exactly one leaf quote and pays the existing 60 units of dispatch. *)
Definition leaf_fee f:=match Qdhk.selected_price f with Some n=>n|None=>0 end.
Definition row_fee c:=match pick(n2w c)YTJ with Some f=>leaf_fee f+60|None=>0 end.
Local Opaque Qdhk.selected_price.
Lemma leaf c:c<=4 ->exists f n,pick(n2w c)YTJ=Some f /\ List.In(f,1%nat)YQz /\
 Qdhk.selected_price f=Some n /\row_fee c=n+60.
Proof.
intro B;assert(C:c=0 \/c=1 \/c=2 \/c=3 \/c=4)by lia.
destruct C as[->|[->|[->|[->| ->]]]].
- exists(strlit "htr_deposit"),(leaf_fee(strlit "htr_deposit"));split;[reflexivity|split;[exact Ydrx|]].
  split;[vm_cast_no_check(eq_refl(Some(leaf_fee(strlit "htr_deposit"))))|reflexivity].
- exists(strlit "htr_wdreq"),(leaf_fee(strlit "htr_wdreq"));split;[reflexivity|split;[exact Yd40|]].
  split;[vm_cast_no_check(eq_refl(Some(leaf_fee(strlit "htr_wdreq"))))|reflexivity].
- exists(strlit "htr_cons"),(leaf_fee(strlit "htr_cons"));split;[reflexivity|split;[exact Ydn3|]].
  split;[vm_cast_no_check(eq_refl(Some(leaf_fee(strlit "htr_cons"))))|reflexivity].
- exists(strlit "htr_bdep"),(leaf_fee(strlit "htr_bdep"));split;[reflexivity|split;[exact Ydi4|]].
  split;[vm_cast_no_check(eq_refl(Some(leaf_fee(strlit "htr_bdep"))))|reflexivity].
- exists(strlit "htr_bexit"),(leaf_fee(strlit "htr_bexit"));split;[reflexivity|split;[exact Ydjz|]].
  split;[vm_cast_no_check(eq_refl(Some(leaf_fee(strlit "htr_bexit"))))|reflexivity].
Qed.
Local Transparent Qdhk.selected_price.
Lemma picked {F} w f n(s:state 64 F)r t k:
pick w YTJ=Some f ->Qdhk.selected_price f=Some n ->
mapped s ->Ya s YDp w ->evaluate(rb,s)=(r,t)->r<>Some TimeOut->
source_work YI rb s=Some k->k<=n+60.
Proof.
intros P Q M K E G W;unfold Qdhk.selected_price in Q.
destruct(YaQ YI(Qdhk.selected_call f)s)as(j&J).
destruct(YdL5 YQY w f YTJ s j K P J)as(l&T&H).
unfold rb in *;rewrite W in T;injection T as <-.
destruct(evaluate(Qdhk.selected_call f,s))as[x u]eqn:X.
assert(B:x<>Some TimeOut).
{intro Bad;subst x;unfold Qdhk.selected_call in X.
rewrite(YbqE YQY w f _ s K P)in E;unfold counted_call in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,X in E;inversion E;congruence. }
pose proof(Ye7 _ fast_sound _ _ Q s x u j M X B J)as C.
change(k<=50+10+j)in H;lia.
Qed.
Lemma run {F} c:c<=4 ->forall s:state 64 F,mapped s ->Ya s YDp(n2w c) ->
 Qdx.YbV s request_loop(YaPz rg rb(row_fee c)).
Proof.
intros Small;destruct(leaf c Small)as(f & n & P & In & Val & ->).
refine(Yb3Y rg rb (n+60)(fun u:state 64 F=>Ya u YDp(n2w c))(fun _ H=>H)eq_refl _ _).
- intros a Ma Ka x t k;exact(picked _ f n a x t k P Val Ma Ka).
- intros a t Ma Ka E;unfold rb in E;rewrite(YbqE YQY _ f _ a Ka P)in E.
refine(Ya3i YQz f YQY i_key(Var Local YaDT)32 1(fun u=>Ya u YDp(n2w c))YaVU In(proj2 Qa2u.request_shape)eq_refl _ a t Ma Ka E).
intros b u _ Kb G;split;[unfold Ya;rewrite(Ybl YDp(counted_call f YQY i_key)ltac:(vm_cast_no_check(eq_refl true))_ _ _ G Logic.I);exact Kb|].
refine(YbgS _ _ _ _ _ _ _ G);vm_cast_no_check(eq_refl false).
Qed.
Definition suffix:=match Yahr with DecCall _ _ _ _ (DecCall _ _ _ _ (Dec _ _ _ (Seq _ q)))=>q|_=>panLang.Skip end.
Definition value(o:option N):=match o with Some n=>n|None=>0 end.
Definition mark_fee:=Eval vm_compute in value(YaZ fast_leaves(strlit "heap_mark")).
Definition alloc_fee:=Eval vm_compute in value(YaZ fast_leaves(strlit "alloc")).
Definition suffix_fee:=Eval vm_compute in value(YdL(YaZ fast_leaves)suffix).
Definition list_fee c:=1+(mark_fee+(6+(alloc_fee+(2+(1+(YaPz rg rb(row_fee c)+suffix_fee)))))).
Local Opaque row_fee Qdhk.selected_price suffix_fee mark_fee alloc_fee.
Lemma list_work {F} c:c<=4 -> @keyed F YDp(n2w c)Yahr(list_fee c).
Proof.
intro C;unfold list_fee,Yahr;cbn[Yh guestFn_htr_request_list body].
eapply YgfD;[exact fast_sound|vm_cast_no_check(eq_refl(Some mark_fee))|discriminate|].
eapply YgfD;[exact fast_sound|vm_cast_no_check(eq_refl(Some alloc_fee))|discriminate|].
eapply Yjnj;[discriminate|].
intros s M K;eapply YGN;[exact M|exact(run c C s M K)|].
eapply Ye7;[exact fast_sound|vm_cast_no_check(eq_refl(Some suffix_fee))].
Qed.
Definition YdCB(p:prog 64):option N:=match p with
| panLang.Call(Some(None,None))f(Const w::_) =>
if bool_decide(f=strlit "htr_request_list")then
if w2n w <=? 4 then Some(YI p+list_fee(w2n w))else None else None
|_=>None end.
Lemma YjnD {F} p n:YdCB p=Some n->@Ycm F YI p n.
Proof.
destruct p;try discriminate;unfold YdCB.
repeat match goal with |- (match ?x with _=>_ end) = _ -> _ =>destruct x eqn:?;try discriminate end.
intro H;injection H as <-.
match goal with B:bool_decide(?f=strlit "htr_request_list")=true |- _=>apply bool_decide_spec in B;subst f end.
match goal with L:(w2n _ <=? 4)=true |- _=>apply N.leb_le in L end.
intros s r t k M;refine(Yiu9 _ _ _ _ M _ r t k).
intros body ls rt(vs & Args & Look & _);rewrite(proj1 M)in Look.
lazymatch type of Args with context[panLang.Const ?w] =>
destruct(Qa3D.YcW6 _ _ _ _ _ _ _ _ 0%nat YDp One w Qban.YdRT Look eq_refl(Qa3D.YcZh s _ _ 0%nat(panLang.Const w)_ Args eq_refl eq_refl))as(-> & K);
refine(list_work(w2n w)ltac:(assumption) (set_locals ls(dec_clock s))M _);rewrite n2w_w2n;exact K end.
Qed.
End RequestKinds.
Definition is_container(p:prog 64):bool:=match p with
|panLang.Call _ f _=>bool_decide(f=strlit "htr_pcontainer")|_=>false end.
Definition request_site p:=if is_container p then literal p else RequestKinds.YdCB p.
Definition request_total:=Eval vm_compute in match call_site_quote request_site
 (YaZ fast_leaves)Qban.requests with Some n=>n|None=>0 end.
Local Opaque fields literal call_site_quote.
Lemma requests_paid {F}:@Ycm F YI Qban.requests request_total.
Proof.
refine(Yfzk request_site _ _ fast_sound _ _ _).
- intros p n;unfold request_site;destruct(is_container p).
  + exact(literal_ok p n).
  + exact(RequestKinds.YjnD p n).
- vm_cast_no_check(eq_refl(Some request_total)).
Qed.
Definition bitmap p:=if is_container p then literal p else None.
Definition payload_total:=Eval vm_compute in match region_quote bitmap QdYx.thin_loop_fee
 (YaZ fast_leaves)payload with Some n=>n|None=>0 end.
Local Opaque region_quote request_site.
Module LoopEntry.
Import Base Classical words lemmas finite_map extra string mlstring panLang panSem panProps Ast SourceSemantics.
Import QN QT QU QQ QJ Qaa Qab Qad Qae QaS QkY Qaj QcAL.
Import QaBS QbbM QbcZ Qa7W Qbjj QawY QaJF.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst evaluate_decls source_work.

Definition gate (p:prog 64) :=
  match p with
  | Seq (panLang.Call _ f _) _ =>
      bool_decide (f = strlit "decode_host_input")
  | _ => false
  end.

Definition allowed f :=
  bool_decide (f = strlit "main") || outside_hash f.

Lemma closed_gate :
  forallb (Qbk.cut_entry gate Ybsl allowed)
    (functions guestAst) = true.
Proof.
  vm_cast_no_check (eq_refl true).
Qed.

Lemma only_gate :
  QaU.YeS gate QG.entry_call = [Seq Ygc Yns].
Proof.
  vm_cast_no_check (eq_refl [Seq Ygc Yns]).
Qed.

Lemma decoder_prefix {F} (start u:state 64 F) :
  code start = Yi ->
  reached QG.entry_call start Y9u u ->
  exists d c,
    reached QG.entry_call start Ygc d /\
    evaluate (Ygc,d) = (None,c) /\
    reached QG.entry_call start Yns c /\
    reached Yns c Y9u u.
Proof.
  intros C Path.
  destruct (Qbk.Yft gate Ybsl allowed closed_gate
    QG.entry_call start Y9u u C eq_refl eq_refl Path)
    as (q & d & Mark & At & Tail).
  pose proof (QaU.Yc9 gate _ _ _ _ C At Mark) as InGate.
  rewrite only_gate in InGate.
  destruct InGate as [<-|[]].
  destruct (Qbx7.down_seq_at Ybsl outside_hash hash_exclusions
    Ygc Yns d Y9u u Tail (Qaf.YN _ _ C _ _ At)
    eq_refl tx_loop_body_marked eq_refl)
    as (c & Dec & Rest & Step).
  exists d,c.
  split.
  - eapply reached_child; [exact At|apply seq_left_run].
  - exact (conj Dec
      (conj (Qaa.Yn _ _ _ _ _ _ At Step) Rest)).
Qed.

Lemma alloc_path {F} key e tail (s u:state 64 F) hp n :
  code s = Yi ->
  Yo s hp ->
  w2n hp <= w2n Yy ->
  n < dimword 64 ->
  eval s e = Some (ValWord (n2w n)) ->
  reached (DecCall key One (strlit "alloc") [e] tail) s Y9u u ->
  exists c,
    reached (DecCall key One (strlit "alloc") [e] tail) s tail c /\
    reached tail c Y9u u /\
    locals c = locals s |+ (key,ValWord hp) /\
    memory c = memory s /\
    Yo c (Yaa hp (n2w n)) /\
    w2n hp+n <= w2n (Yaa hp (n2w n)) /\
    w2n (Yaa hp (n2w n)) <= w2n Yy.
Proof.
  intros C H Hi Small V Path.
  destruct (Qbx7.down_bound Ybsl outside_hash hash_exclusions
    key One (strlit "alloc") [e] tail s Y9u u
    Path C eq_refl tx_loop_body_marked eq_refl)
    as (pc & ls & rt & val & z &
        (vs & Args & Look & _) & Call & Next & Site).
  cbn [extra.OPT_MMAP] in Args.
  rewrite V in Args.
  injection Args as <-.
  unfold lookup_code in Look.
  rewrite C,Qat.Yet in Look.
  destruct (_ && _)%bool in Look;
    [injection Look as <- <- <-|discriminate Look].
  lazymatch type of Call with
  | evaluate (_,?en) = _ =>
      destruct (YdK en z (n2w n) val C eq_refl Call)
        as (p & Hp & Room & Limit & -> & Mem & Gl)
  end.
  change (Yo s p) in Hp.
  unfold Yo in H,Hp.
  rewrite H in Hp.
  injection Hp as <-.
  specialize (Room Hi).
  rewrite w2n_n2w,N.mod_small in Room by exact Small.
  eexists.
  split; [exact Site|].
  split; [exact Next|].
  split; [reflexivity|].
  split; [exact Mem|].
  split.
  - unfold Yo.
    cbn [set_var set_locals globals].
    rewrite Gl,FLOOKUP_UPDATE.
    reflexivity.
  - exact (conj Room Limit).
Qed.

Definition reserve (mark key:mlstring) (e:exp 64) (tail:prog 64) :=
  DecCall mark One (strlit "heap_mark") []
    (DecCall key One (strlit "alloc") [e] tail).

Lemma reserve_path {F} mark key e tail (s u:state 64 F) hp n :
  code s = Yi ->
  Yo s hp ->
  w2n hp <= w2n Yy ->
  n < dimword 64 ->
  (forall b:state 64 F,
     locals b = locals s |+ (mark,ValWord hp) ->
     eval b e = Some (ValWord (n2w n))) ->
  reached (reserve mark key e tail) s Y9u u ->
  exists c,
    reached (reserve mark key e tail) s tail c /\
    reached tail c Y9u u /\
    locals c = locals s |+ (mark,ValWord hp) |+ (key,ValWord hp) /\
    memory c = memory s /\
    Yo c (Yaa hp (n2w n)) /\
    w2n hp+n <= w2n (Yaa hp (n2w n)) /\
    w2n (Yaa hp (n2w n)) <= w2n Yy.
Proof.
  intros C H Hi Small Size Path.
  destruct (Qbx7.down_bound Ybsl outside_hash hash_exclusions
    mark One (strlit "heap_mark") []
    (DecCall key One (strlit "alloc") [e] tail)
    s Y9u u Path C eq_refl tx_loop_body_marked eq_refl)
    as (pc & ls & rt & v & z &
        (vs & A & L & _) & Run & Rest & Site).
  pose proof
    (Qam.Yai _ _ _ _ _ _ _ _ _ C QcAL.mark_lookup L) as ->.
  destruct (Qfk.Yly (set_locals ls (dec_clock s)) z
    (Var Global (strlit "heap_ptr")) hp v H Run)
    as (-> & ->).
  lazymatch type of Rest with
  | reached _ ?b _ _ =>
      destruct (alloc_path key e tail b u hp n C H Hi Small
        (Size b eq_refl) Rest)
        as (c & At & Way & Lc & Mem & Next & Room & Top)
  end.
  exists c.
  split; [exact (Qaa.Yn _ _ _ _ _ _ Site At)|].
  exact (conj Way
    (conj Lc (conj Mem (conj Next (conj Room Top))))).
Qed.

Lemma first_call {F} f a args key ps body tail (s u:state 64 F) w :
  code s = Yi ->
  no_hash tail = true ->
  FLOOKUP Yi f = Some ((key,One)::ps,(body,One)) ->
  (forall v, eval s a = Some v -> v = ValWord w) ->
  reached
    (Seq (panLang.Call (Some (None,None)) f (a::args)) tail)
    s Y9u u ->
  exists b,
    reached
      (Seq (panLang.Call (Some (None,None)) f (a::args)) tail)
      s body b /\
    reached body b Y9u u /\
    Ya b key w /\
    memory b = memory s /\
    globals b = globals s.
Proof.
  intros C Off D V Path.
  pose proof (Qa4W.down_left Ybsl outside_hash hash_exclusions
    _ _ s Y9u u Path C eq_refl tx_loop_body_marked Off) as Left.
  destruct (Qbsb.Ybs8 None f (a::args) s Y9u u Left)
    as [Bad|(pc & ls & rt & Entry & Next)].
  - pose proof tx_loop_body_marked as Hit.
    rewrite Bad in Hit.
    discriminate Hit.
  - pose proof
      (called_run (Some (None,None)) f (a::args)
        s pc ls rt Entry) as Edge.
    destruct Entry as (vs & Args & Look & _).
    rewrite C in Look.
    assert (Head:eval s a = Some (ValWord w)).
    { cbn [extra.OPT_MMAP] in Args.
      destruct (eval s a) as [v|] eqn:E in Args;
        [|discriminate Args].
      rewrite <- (V v E).
      exact E. }
    destruct (Qa3D.YcW6 _ _ _ _ _ _ _ _ 0%nat key One w
      D Look eq_refl
      (Qa3D.YcZh s _ _ 0%nat a _ Args eq_refl Head))
      as (-> & K).
    exists (set_locals ls (dec_clock s)).
    split.
    + eapply reached_child.
      * eapply reached_child;
          [apply reached_root|apply seq_left_run].
      * exact Edge.
    + exact (conj Next (conj K (conj eq_refl eq_refl))).
Qed.

Lemma field_path {F} (start:state 64 F) ch :
  mapped start ->
  YaG (w2n ch) (globals start) ->
  w2n ch+608 <= dimword 64 ->
  forall ops, forallb (field_fits 608) ops = true ->
  forall tail (s u:state 64 F),
  Ya s (strlit "ch") ch ->
  reached YwW start (emit_field_prefix ops tail) s ->
  reached (emit_field_prefix ops tail) s Y9u u ->
  exists b,
    reached YwW start tail b /\
    reached tail b Y9u u /\
    locals b = locals s /\
    forall a, w2n a+8 <= w2n ch -> memory b a = memory s a.
Proof.
  intros M Floor Fit ops.
  induction ops as [|op rest IH];
    intros Good tail s u Ch At Path.
  - exists s.
    split; [exact At|].
    split; [exact Path|].
    split; [reflexivity|intros; reflexivity].
  - apply Bool.andb_true_iff in Good as (G & More).
    assert (Here:reached YwW start (YbqU op) s)
      by (eapply reached_child; [exact At|apply seq_left_run]).
    pose proof (path_mapped _ _ _ _ M Here) as Ms.
    assert (X:no_hash (YbqU op) = true)
      by (destruct op; reflexivity).
    destruct (Qbx7.down_seq_at Ybsl outside_hash hash_exclusions
      (YbqU op) (emit_field_prefix rest tail) s Y9u u
      Path (proj1 Ms) eq_refl tx_loop_body_marked X)
      as (t & Call & Next & Step).
    destruct (Yc1u start _ M Floor _ _ Here
      ltac:(unfold Ycvm; rewrite field_observed; reflexivity))
      as (hp & H & Low & Hi).
    assert (L:locals t = locals s)
      by (destruct op; exact (proj1 (QaY.YxW _ _ _ _ Call))).
    destruct (IH More tail t u
      ltac:(unfold Ya; rewrite L; exact Ch)
      (Qaa.Yn _ _ _ _ _ _ At Step) Next)
      as (b & Site & Way & Lb & W).
    exists b.
    split; [exact Site|].
    split; [exact Way|].
    split; [exact (eq_trans Lb L)|].
    intros a Old.
    rewrite (W a Old).
    exact (QaBS.field_frame s t hp ch a 608 op
      Ms H Hi ltac:(lia) Ch Fit Old G Call).
Qed.

Definition chunks (n:N) : exp 64 :=
  Panop panLang.Mul
    [panLang.Const (n2w n);panLang.Const (n2w 32)].

Lemma payload_prefix {F} (s u:state 64 F) hp pl scratch n :
  mapped s ->
  Yo s hp ->
  w2n hp <= w2n Yy ->
  Ya s (strlit "pl") pl ->
  FLOOKUP (globals s) (strlit "ssz_len_chunk") =
    Some (ValWord scratch) ->
  w2n scratch+32 <= dimword 64 ->
  w2n pl+136 <= w2n hp ->
  memory s (pl+n2w 24)%w = panSem.Word (n2w n) ->
  n <= 2^32 ->
  reached YwW s Y9u u ->
  exists b,
    reached YwW s YaJg b /\
    reached YaJg b Y9u u /\
    Ya b (strlit "pl") pl /\
    Qfr.YaQs s b hp scratch.
Proof.
  intros M H Hi P Sc Safe Gap Len Bound Path.
  destruct (Qa4W.down_dec Ybsl (strlit "raw") One
    (YaJf 0) QbFz.Yj66 s Y9u u
    eq_refl tx_loop_body_marked Path)
    as (v & _ & R1 & _ & P1).
  set (b := set_var (strlit "raw") v s) in *.
  destruct (reserve_path (strlit "mark") (strlit "ch")
    (chunks 19) YbLQ b u hp 608 (proj1 M) H Hi
    ltac:(apply N.ltb_lt; vm_cast_no_check (eq_refl true))
    ltac:(intros; reflexivity) R1)
    as (c & P2 & R2 & Lc & Mem & _ & Room & _).
  assert (Fit:w2n hp+608 <= dimword 64)
    by (pose proof (w2n_lt (Yaa hp (n2w 608))); lia).
  assert (Floor:YaG (w2n hp) (globals s))
    by (exists hp; split; [exact H|lia]).
  assert (Pb:Ya b (strlit "pl") pl)
    by (apply Qbd.Yav; [discriminate|exact P]).
  assert (Pc:Ya c (strlit "pl") pl)
    by (unfold Ya; rewrite Lc,!FLOOKUP_UPDATE; exact Pb).
  assert (Ch:Ya c (strlit "ch") hp)
    by (unfold Ya; rewrite Lc,FLOOKUP_UPDATE; reflexivity).
  assert (At:reached YwW s YbLQ c)
    by exact (Qaa.Yn _ _ _ _ _ _ P1 P2).

  destruct payload_static_checked as (Shape & Fits & _).
  rewrite Shape in At,R2.
  destruct (field_path s hp M Floor Fit YdLz Fits YbvS
    c u Ch At R2)
    as (x & X & Rx & Lx & Prefix).
  assert (LenX:memory x (pl+n2w 24)%w =
    panSem.Word (n2w n)).
  { rewrite (Prefix (pl+n2w 24)%w
      ltac:(rewrite QZ.Yq; pose proof (w2n_lt hp); lia)),Mem.
    exact Len. }

  destruct payload_extra_checked as (Shape2 & Good & _).
  rewrite Shape2 in X,Rx.
  assert (Here:reached YwW s YduL x)
    by (eapply reached_child; [exact X|apply seq_left_run]).
  pose proof (path_mapped _ _ _ _ M Here) as Mx.
  destruct (Qbx7.down_seq_at Ybsl outside_hash hash_exclusions
    YduL (emit_field_prefix YdLr YaJg) x Y9u u
    Rx (proj1 Mx) eq_refl tx_loop_body_marked eq_refl)
    as (z & Call & Rz & Step).
  destruct (Yc1u s _ M Floor _ _ Here eq_refl)
    as (h & Hh & Low & Top).
  destruct Qav2.length_path_checks as (_ & Keys & _).
  pose proof
    (proj2 (Qah.Yam _ _ Keys YwW s _ _
      (proj1 M) eq_refl Here)) as K.
  assert (Px:Ya x (strlit "pl") pl)
    by (unfold Ya; rewrite Lx; exact Pc).
  assert (Cx:Ya x (strlit "ch") hp)
    by (unfold Ya; rewrite Lx; exact Ch).
  pose proof (YiH8 x z h hp pl n scratch
    Mx Hh Top Px Cx LenX Bound (eq_trans K Sc) Safe Fit Call)
    as W.
  pose proof (proj1 (QaY.YxW _ _ _ _ Call)) as Lz.

  destruct (field_path s hp M Floor Fit YdLr Good YaJg z u
    ltac:(unfold Ya; rewrite Lz; exact Cx)
    (Qaa.Yn _ _ _ _ _ _ X Step) Rz)
    as (y & Site & Way & Ly & Last).
  exists y.
  split; [exact Site|].
  split; [exact Way|].
  split.
  - unfold Ya.
    rewrite Ly,Lz.
    exact Px.
  - intros a Old Sep.
    rewrite (Last a Old).
    rewrite (W a ltac:(lia) Sep
      ltac:(left; rewrite QZ.Yq; lia)),(Prefix a Old),Mem.
    reflexivity.
Qed.

Lemma payload_funded {F} (origin s u:state 64 F) hp pl scratch :
  reached QG.entry_call origin YwW s ->
  mapped s ->
  2701131776 <= w2n hp ->
  Yo s hp ->
  w2n hp <= w2n Yy ->
  Ya s (strlit "pl") pl ->
  FLOOKUP (globals s) (strlit "ssz_len_chunk") =
    Some (ValWord scratch) ->
  YaJd (memory s) pl hp scratch ->
  reached YwW s Y9u u ->
  QbRi.funded origin.
Proof.
  intros Whole M Lo H Hi P Sc
    (Low & Gap & (extra & Bound & Len) &
     _ & _ & txs & n & _ & Count & Cap & _) Path.
  assert (Safe:w2n scratch+32 <= dimword 64)
    by (pose proof (w2n_lt pl); lia).
  destruct (payload_prefix s u hp pl scratch extra
    M H Hi P Sc Safe Gap Len Bound Path)
    as (b & At & Rest & Pb & Frame).
  assert (Nb:memory b (pl+n2w 40)%w = panSem.Word (n2w n)).
  { rewrite (Yds1 s b hp scratch pl 40 Low Gap ltac:(lia) Frame).
    exact Count. }

  assert (Floor:YaG (w2n hp) (globals s))
    by (exists hp; split; [exact H|lia]).
  assert (Heap:YaG (w2n hp) (globals b)).
  { refine (Qlb.Ym0 YwW s _ (proj1 M) _
      QbvQ.YffW QbvQ.tx_binding_writers
      eq_refl eq_refl Floor _ _ At eq_refl).
    intros q y args Visit Here.
    pose proof (Qax.YaT _ _ (proj1 Qf1.permanent_sponge_checks)
      YwW s q y (proj1 M) eq_refl Visit) as Q.
    destruct q; cbn [Qao.YJ] in Here; try contradiction;
      destruct Here as [-> _]; discriminate Q. }
  destruct Heap as (p & Hp & Above & Top).
  pose proof (path_mapped _ _ _ _ M At) as Mb.

  rewrite installed_tx_stage in At,Rest.
  destruct (Qa4W.down_dec Ybsl (strlit "txs") One (YaJf 32)
    (Dec (strlit "ntx") One (YaJf 40) Ycc6)
    b Y9u u eq_refl tx_loop_body_marked Rest)
    as (v & _ & R1 & _ & P1).
  set (d := set_var (strlit "txs") v b) in *.
  assert (Pd:Ya d (strlit "pl") pl)
    by (apply Qbd.Yav; [discriminate|exact Pb]).
  destruct (Qa4W.down_dec Ybsl (strlit "ntx") One
    (YaJf 40) Ycc6 d Y9u u eq_refl tx_loop_body_marked R1)
    as (x & Read & R2 & _ & P2).
  rewrite (YdLu d pl 40 (n2w n) x Pd Nb Read) in R2,P2.
  set (e := set_var (strlit "ntx") (ValWord (n2w n)) d) in *.
  assert (Ne:Ya e (strlit "ntx") (n2w n))
    by apply Qbd.YaS.

  assert (Small:n*32+32 < dimword 64).
  { change (dimword 64) with 18446744073709551616.
    change (2^32) with 4294967296 in Cap.
    lia. }
  destruct (reserve_path (strlit "m2") (strlit "roots")
    (Yb9K "ntx") Yff6 e u p (n*32+32)
    (proj1 Mb) Hp Top Small
    ltac:(intros a L; apply Ye21; unfold Ya;
          rewrite L,FLOOKUP_UPDATE; exact Ne) R2)
    as (c & Alloc & R3 & Lc & _ & _ & Room & Limit).
  destruct (Qa4W.down_dec Ybsl (strlit "i") One
    (panLang.Const (n2w 0)) Yddx
    c Y9u u eq_refl tx_loop_body_marked R3)
    as (i & Zero & _ & _ & Head).
  injection Zero as <-.

  exists (set_var (strlit "i") (ValWord (n2w 0)) c),n.
  split.
  - eapply Qaa.Yn; [exact Whole|].
    eapply Qaa.Yn; [exact At|].
    eapply Qaa.Yn; [exact P1|].
    eapply Qaa.Yn; [exact P2|].
    exact (Qaa.Yn _ _ _ _ _ _ Alloc Head).
  - split.
    + split.
      * apply Qbd.Yav; [discriminate|].
        unfold Ya.
        rewrite Lc,!FLOOKUP_UPDATE.
        exact Ne.
      * exists 0.
        split; [apply N.le_0_l|apply Qbd.YaS].
    + change (w2n Yy) with 2952790016 in Limit.
      lia.
Qed.

Lemma request_funded {F} (origin s u:state 64 F) hp si scratch :
  reached QG.entry_call origin Y5B s ->
  mapped s ->
  2701131776 <= w2n hp ->
  Yo s hp ->
  w2n hp <= w2n Yy ->
  Ya s (strlit "si") si ->
  FLOOKUP (globals s) (strlit "ssz_len_chunk") =
    Some (ValWord scratch) ->
  YaP5 (memory s) si hp scratch ->
  reached Y5B s Y9u u ->
  QbRi.funded origin.
Proof.
  intros Whole M Lo H Hi Si Sc
    (_ & _ & pl & rq & n & Ptr &
     _ & _ & _ & _ & _ & _ & Inputs) Path.
  destruct (reserve_path (strlit "mark") (strlit "ch")
    (chunks 4) (Seq YbvT YbTz)
    s u hp 128 (proj1 M) H Hi
    ltac:(apply N.ltb_lt; vm_cast_no_check (eq_refl true))
    ltac:(intros; reflexivity) Path)
    as (c & At & Rest & Lc & Mem & Next & Room & Top).
  change (reached Y5B s (Seq YbvT YbTz) c) in At.
  pose proof (path_mapped _ _ _ _ M At) as Mc.
  assert (Sic:Ya c (strlit "si") si)
    by (unfold Ya; rewrite Lc,!FLOOKUP_UPDATE; exact Si).
  assert (Ptrc:memory c (si+n2w 0)%w = panSem.Word pl)
    by (rewrite Mem; exact Ptr).
  destruct Qav2.length_path_checks as (_ & Keys & _).
  pose proof (proj2 (Qah.Yam _ _ Keys Y5B s _ _
    (proj1 M) eq_refl At)) as K.

  destruct (first_call (strlit "htr_payload")
    (YaOJ 0) [Qc2.loc "ch"]
    (strlit "pl") [(strlit "out",One)]
    YwW YbTz c u pl (proj1 Mc) eq_refl
    QcAL.Yj7d (fun v => YdSL c si 0 v pl Sic Ptrc) Rest)
    as (b & Site & Way & Pb & Mb & Gb).

  refine (payload_funded origin b u (Yaa hp (n2w 128)) pl scratch
    (Qaa.Yn _ _ _ _ _ _ Whole
      (Qaa.Yn _ _ _ _ _ _ At Site))
    (path_mapped _ _ _ _ Mc Site)
    ltac:(lia) _ Top Pb _ _ Way).
  - unfold Yo.
    rewrite Gb.
    exact Next.
  - rewrite Gb.
    exact (eq_trans K Sc).
  - rewrite Mb,Mem.
    apply (YeQA _ _ hp); [lia|exact Inputs].
Qed.

Theorem reached_funded input ctxt s0 k u :
  evaluate_decls
    (set_structs ctxt (sourceInitialState input)) guestAst = Some s0 ->
  reached QG.entry_call (set_clock k s0) Y9u u ->
  QbRi.funded (set_clock k s0).
Proof.
  intros D Path.
  set (start := set_clock k s0) in *.
  assert (M:mapped start)
    by (split;
        [exact (evaluate_decls_functions _ _ _ D)
        |exact (YQ _ _ _ D)]).
  destruct (decoder_prefix start u (proj1 M) Path)
    as (d & c & At & Dec & After & Suffix).
  pose proof (path_mapped _ _ _ _ M After) as Mc.
  destruct (QbbR.YaWh input ctxt s0 k d c D At Dec)
    as (base & scratch & fin &
        _ & _ & Sc & Hfin & Cap & Si & Layout).
  set (si := Yaa base (n2w (list.LENGTH input)+n2w 8)%w) in *.

  assert (Lo:2701131776 <= w2n fin).
  { pose proof (QcC0.YeBy start d M
      (Qau.Yad _ _ _ D) At) as Ad.
    destruct (Qau.YdqR d c
      (path_mapped _ _ _ _ M At) Ad Dec)
      as (p & fp & sp & (Hp & _) & Lower & _).
    unfold Yo in Hfin.
    rewrite Hfin in Hp.
    injection Hp as <-.
    exact Lower. }

  destruct (alloc_path (strlit "root")
    (panLang.Const (n2w 32))
    (Seq QdYC.payload_hash_call Yazi)
    c u fin 32 (proj1 Mc) Hfin Cap
    ltac:(apply N.ltb_lt; vm_cast_no_check (eq_refl true))
    eq_refl Suffix)
    as (h & Here & Rest & Lh & Mem & Next & Room & Top).
  change (reached Yns c (Seq QdYC.payload_hash_call Yazi) h)
    in Here.
  pose proof (path_mapped _ _ _ _ Mc Here) as Mh.
  assert (Sih:Ya h (strlit "si") si)
    by (unfold Ya; rewrite Lh,FLOOKUP_UPDATE; exact Si).
  change (eval h (Qc2.loc "si") = Some (ValWord si)) in Sih.
  destruct Qav2.length_path_checks as (_ & Keys & _).
  pose proof (proj2 (Qah.Yam _ _ Keys Yns c _ _
    (proj1 Mc) eq_refl Here)) as K.

  destruct (first_call (strlit "htr_new_payload_request")
    (Qc2.loc "si") [Qc2.loc "root"]
    (strlit "si") [(strlit "out",One)]
    Y5B Yazi h u si (proj1 Mh) eq_refl
    QcAL.YkIW
    ltac:(intros v E; rewrite Sih in E;
          injection E as <-; reflexivity)
    Rest)
    as (b & Site & Way & Sb & Mb & Gb).

  refine (request_funded start b u
    (Yaa fin (n2w 32)) si scratch
    (Qaa.Yn _ _ _ _ _ _ After
      (Qaa.Yn _ _ _ _ _ _ Here Site))
    (path_mapped _ _ _ _ Mh Site)
    ltac:(lia) _ Top Sb _ _ Way).
  - unfold Yo.
    rewrite Gb.
    exact Next.
  - rewrite Gb.
    exact (eq_trans K Sc).
  - rewrite Mb,Mem.
    apply (QbaH.YaZb _ _ fin); [lia|exact Layout].
Qed.

End LoopEntry.

Section Phase.
Context {F:Type} (start:state 64 F).

Hypothesis LoopPay :
  Ycj QG.entry_call start QcAL.Y9u QbRi.fee.

Lemma payload_reached :
  Ycj QG.entry_call start payload payload_total.
Proof.
  refine (Yabo bitmap QdYx.thin_loop_fee (YaZ fast_leaves)
    (reached QG.entry_call start) (fun _=>true) _
    (QdYx.leaves_reached QG.entry_call start)
    payload payload_total _ _ _).
  - intros p s q u _ _ At Step.
    exact (reached_child _ _ _ _ _ _ At Step).
  - apply Qbvz.marked_regions_hold.
    intros p n.
    unfold bitmap.
    destruct (is_container p); [|discriminate].
    intros Q.
    apply Yfu.
    exact (literal_ok p n Q).
  - apply Qbvz.loops_checks.
    repeat split; intros fee P.
    + lazymatch type of P with
      | ?x = Some _ =>
          assert (Val:x = Some QbRi.fee)
            by (vm_cast_no_check (eq_refl (Some QbRi.fee)))
      end.
      rewrite Val in P.
      injection P as <-.
      intros s r t k R M Run Nt W.
      exact (N.le_trans _ _ _
        (LoopPay s r t k R M Run Nt W)
        (N.le_add_l _ _)).
    + apply Yfu.
      change (leaf_loop_fee (YaCi YcdI)
        (loop_part YcdI) = Some fee) in P.
      exact (root_loop
        (YaCi (site YbmA payload)) _
        (Yb28 (site YbmA payload)) _
        fee Yfju (proj2 (proj2 (proj2 YdLt))) P).
  - vm_cast_no_check (eq_refl (Some payload_total)).
Qed.

Definition prices :=
  fast_leaves
    |+ (strlit "htr_requests",request_total)
    |+ (strlit "htr_payload",payload_total).

Lemma thin_env :
  Ykr QG.entry_call start (YaZ prices).
Proof.
  intros f ps p sh n D Q.
  unfold YaZ,prices in Q.
  rewrite FLOOKUP_UPDATE in Q.
  destruct (decide _) as [E|Ne].
  { subst f.
    injection Q as <-.
    destruct YeQw as (ps' & rt & D').
    rewrite D in D'.
    injection D' as _ -> _.
    exact payload_reached. }
  rewrite FLOOKUP_UPDATE in Q.
  destruct (decide _) as [E|N2].
  { subst f.
    injection Q as <-.
    destruct requests_decl as (ps' & rt & D').
    rewrite D in D'.
    injection D' as _ -> _.
    apply Yfu,requests_paid. }
  apply Yfu.
  exact (fast_sound _ _ _ _ _ D Q).
Qed.

End Phase.

Definition quote :=
  normal_quote_using (fun _ _=>None)
    (YaZ prices) (Yh guestFn_htr_new_payload_request).

Definition actual := Eval vm_compute in match quote with Some n=>n | None=>0 end.

Definition thin_merkle:N := 232000000000000000000.

Local Opaque prices YdL normal_quote_using.

Lemma checked :
  quote = Some actual /\ actual <= thin_merkle.
Proof.
  split.
  - vm_cast_no_check (eq_refl (Some actual)).
  - apply N.leb_le.
    vm_cast_no_check (eq_refl true).
Qed.

Theorem thin_merkle_phase :
  forall input ctxt s0 k,
  evaluate_decls
    (set_structs ctxt (sourceInitialState input)) guestAst = Some s0 ->
  Ycj QG.entry_call (set_clock k s0)
    (Yh guestFn_htr_new_payload_request) thin_merkle.
Proof.
  intros input ctxt s0 k D.
  assert (Ms:mapped (set_clock k s0))
    by (split;
        [exact (evaluate_decls_functions _ _ _ D)
        |exact (YQ _ _ _ D)]).

  assert (LoopPay:
    Ycj QG.entry_call (set_clock k s0)
      QcAL.Y9u QbRi.fee).
  { intros b x z l R.
    exact (QbRi.YlEl (set_clock k s0)
      Ms (Qau.Yad _ _ _ D)
      (LoopEntry.reached_funded input ctxt s0 k b D R)
      b x z l R). }

  intros s r t j At M E Nt W.
  refine (N.le_trans _ _ _ _ (proj2 checked)).
  refine (YSo _ _ (fun _ _=>None) _
    (thin_env (set_clock k s0) LoopPay)
    _ _ _ (proj1 checked) s r t j At M E Nt W).
  repeat split.
Qed.

Lemma saving_checked :
  QdYx.thin_merkle =
    thin_merkle+995491371794800980837.
Proof.
  vm_cast_no_check
    (eq_refl (thin_merkle+995491371794800980837)).
Qed.

End ThinMerkleFix.

Module HeaderFix.

Module HashCount.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.
Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.
Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 QfC Qcu QkR Qk0 QbO.
Import QawF QahC Qaon.
Import QaGQ Qf9 Qct Qdy QaAb.
Import QayH.
Import QaHQ Qaqf.
Import QaJC QaGP Qav2.
Import QnH QaDG QaEU QaD1.
Import QaMF Qavp QawG QaHk QaKu.
Import QaBS QaMG.
Import QaNM.
Import QaOw.
Import QaEs Qg1 Qjl.
Import QaEt QaId QtJ Qd3.
Import QaRE QaRF QaDH Qat5.
Import QaSi.
Import QaSV QVk.
Import QaBP Q8l QaRB QaRC.
Import QaUj Qh2 Qav.
Import QaJD QaIF.
Import Qkk QaF QaQW.
Import QaHl QaWB.
Import QaXF.
Import QaYw.
Import QaNN QaZH QaSh.
Import QaZI QaTA.
Import Qa1K.
Import Qa2K Qat5 Qa2L.
Import Qa3Q.
Import Qa47 Qa48.
Import Qa6u.
Import Qa6v QaDH.
Import Qa7W.
Import QaBS.
Import QbbM QbbN.
Import QbcZ.
Import QbcY QaEt Qb3 Qay QaH.
Import Qabq QaEs.
Import Qfr.
Import QbkV QbkW.
Import Qbjj.
Import QbRi.
(* The successful allocation pays for the descriptor count read at pl+40.
   The upper bound on the decoder's word precedes the multiplication. *)
Lemma YhD1 {F} (start s t:state 64 F)hp n ret:
mapped start ->reached YwW start Ycc6 s ->Yo s hp ->2701131776<=w2n hp ->w2n hp<=w2n Yy ->Ya s(strlit "ntx")(n2w n) ->n<=2^32 ->evaluate(Ycc6,s)=(Some(panSem.Return ret),t)->n<=7864320.
Proof. intros M Site H Lo Hi Nw Cap E.
destruct(YdO8 YwW start s t(strlit "m2")YffU hp ret(path_mapped _ _ _ _ M Site)H Site E)
as(b & z & At & Mb & Lb & Db & Alloc & End).
assert(Hb:Yo b hp)by(unfold Yo;rewrite(f_equal snd Db:globals b=globals s);exact H).
assert(Nb:Ya b(strlit "ntx")(n2w n))by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;exact Nw).
destruct(YdO7 YwW start b z(strlit "roots")(Yb9K "ntx")Yff6(n*32+32)hp ret Mb Hb Hi
ltac:(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Cap;lia) (Ye21 b "ntx" n Nb)At Alloc)
as(c & z2 & AtC & Mc & Lc & Mem & Next & Room & Limit & Index & End2).
change(w2n Yy)with 2952790016 in Limit;lia.
Qed.
Import QbqI Qbth Qbyz QbB1 QbFy QbFz QawY QbvQ.
Lemma Yli5 {F}(start s t:state 64 F) (ch:word 64)pl txs n ret:
2701131776<=w2n ch ->
mapped start ->YaG(w2n ch)(globals start) ->reached YwW start YaJg s ->Ya s(strlit "pl")pl ->
memory s(pl+n2w 32)%w=panSem.Word txs ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->n<=2^32 ->
evaluate(YaJg,s)=(Some(panSem.Return ret),t) -> n<=7864320.
Proof.
intros Lo M Floor At P Tx Count Cap E.
assert(Heap:YaG(w2n ch)(globals s)).
{ refine(Ym0 YwW start _(proj1 M)_ YffW tx_binding_writers eq_refl eq_refl Floor _ _ At eq_refl).
intros q y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)YwW start q y(proj1 M)eq_refl Visit)as Q.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Q. }
destruct Heap as(hp & H & Gap & Hi).
destruct(YhkO YwW start s t pl txs n ret At P Tx Count E)as(b & z & Inside & Run & End & Data & Btx & Bn & Kb).
assert(Hb:Yo b hp)by(unfold Yo;rewrite(f_equal snd Data:globals b=globals s);exact H).
exact(YhD1 start b z hp n ret M Inside Hb ltac:(lia)Hi Bn Cap Run).
Qed.
Theorem Yj64 {F}(s t:state 64 F)hp pl out scratch ret:
2701131776<=w2n hp ->mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "pl")pl ->Ya s(strlit "out")out ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->
YaJd(memory s)pl hp scratch ->evaluate(YwW,s)=(Some(panSem.Return ret),t) ->exists nt,memory s(pl+n2w 40)%w=panSem.Word(n2w nt) /\ nt<=7864320.
Proof.
intros Lo M H Hi P O Sc Room(Low & Gap & (extra & ExtraBound & Extra) & (nwd & WCap & WCount) & (bal & BCap & BCount) &
txs & ntx & Tx & TxCount & TCap & TLow & TFit & Sizes)E.
assert(Safe:w2n scratch+32<=dimword 64)by(pose proof(w2n_lt pl);lia).
assert(Floor:YaG(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(YgB4 s t hp pl out scratch extra ret M H Hi P O Sc Safe Gap Extra ExtraBound E)
as(b & t1 & At & Body & End & Pb & Ch & Ob & ChFit & W1).
pose proof(Yds1 s b hp scratch pl)as Cell1.
exists ntx;split;[exact TxCount|].
exact(Yli5 s b t1 hp pl txs ntx ret Lo M Floor At Pb
ltac:(rewrite(Cell1 32 Low Gap ltac:(lia)W1);exact Tx)ltac:(rewrite(Cell1 40 Low Gap ltac:(lia)W1);exact TxCount)
TCap Body).
Qed.
Import QbMU QaJF QbaH.
Lemma YiJF {F}(s t:state 64 F)hp si pl ch scratch:
2701131776<=w2n hp ->mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "si")si ->Ya s(strlit "ch")ch ->
memory s(si+n2w 0)%w=panSem.Word pl ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n ch+32<=dimword 64 ->
YaJd(memory s)pl hp scratch ->evaluate(YbvT,s)=(None,t) ->exists nt,memory s(pl+n2w 40)%w=panSem.Word(n2w nt) /\ nt<=7864320.
Proof.
intros Lo M H Hi Si Ch Ptr Sc Safe Inputs E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & rv & z & Args & L & Run & _ & ->).

cbn[extra.OPT_MMAP]in Args;change(eval s(loc "ch")=Some(ValWord ch))in Ch;rewrite Ch in Args;destruct(eval s(YaOJ 0))as[v|]eqn:Read;[|discriminate Args].
rewrite(YdSL s si 0 v pl Si Ptr Read)in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htr_payload")=Some([(strlit "pl",One);(strlit "out",One)],(YwW,One)))by(lazymatch goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Yj64 en z hp pl ch scratch rv Lo M H Hi _ _ Sc Safe Inputs Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.

Qed.
Theorem YkIO {F}(s t:state 64 F)ch si out scratch ret:
2701131776<=w2n ch ->mapped s ->Yo s ch ->w2n ch<=w2n Yy ->Ya s(strlit "si")si ->Ya s(strlit "out")out ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->
YaP5(memory s)si ch scratch ->evaluate(Y5B,s)=(Some(panSem.Return ret),t) ->exists pl,memory s(si+n2w 0)%w=panSem.Word pl /\ exists nt,memory s(pl+n2w 40)%w=panSem.Word(n2w nt) /\ nt<=7864320.
Proof.
intros Lo M H Hi Si O Sc Room(Ss & Gs & pl & rq & n & Ptr & Cnt & Cap & Rq & Sr & Gr & Table & Inputs)E.
rewrite full_request_hash_shape in E;set(seqbody:=Seq YbvT YbTz).
set(alloc:=DecCall(strlit "ch")One(strlit "alloc")[Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)]]seqbody).
destruct(YdO8 Y5B s s t(strlit "mark")alloc ch ret M H(reached_root _ _)E)
as(b & z & Site & Mb & Lb & Db & Alloc & End).
assert(Hb:Yo b ch)by(unfold Yo;rewrite(f_equal snd Db:globals b=globals s);exact H).
destruct(YdO7 Y5B s b z(strlit "ch") (Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)])seqbody 128 ch ret Mb Hb Hi ltac:(apply N.ltb_lt;vm_cast_no_check(eq_refl true))
ltac:(change(eval b(Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)])=Some(ValWord(n2w 128)));reflexivity)Site Alloc)
as(c & fin & At & Mc & Lc & Mem & Next & Gap & High & Body & End2).
set(next:=Yaa ch(n2w 128))in *;assert(Fit:w2n ch+128<=dimword 64)by(pose proof(w2n_lt next);lia).
assert(Mc0:memory c=memory s)by(exact(eq_trans Mem(f_equal fst Db))).
assert(Sic:Ya c(strlit "si")si)by(unfold Ya;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact Si).
assert(Oc:Ya c(strlit "out")out)by(unfold Ya;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact O).
assert(Ch:Ya c(strlit "ch")ch)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
destruct(YaB YbvT _ _ _ _ eq_refl Body)as(u & Hash & Tail).
assert(Here:reached Y5B s YbTz u)by(eapply reached_child;[exact At|apply seq_right_run;exact Hash]).
destruct length_path_checks as(_ & Keys & _);pose proof(proj2(Yam _ _ Keys Y5B s _ _(proj1 M)eq_refl At))as K.
exists pl;split;[exact Ptr|].
assert(Input:YaJd(memory c)pl next scratch).
{ rewrite Mc0;apply(YeQA _ _ ch);[lia|exact Inputs]. }
pose proof(YiJF c u next si pl ch scratch ltac:(lia) Mc Next High Sic Ch
 ltac:(rewrite Mc0;exact Ptr)(eq_trans K Sc)ltac:(lia)Input Hash)as Size.
rewrite Mc0 in Size;exact Size.
Qed.
Theorem YjBi {F}(s t:state 64 F)si out hp scratch:
2701131776<=w2n hp ->mapped s ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "si")si ->Ya s(strlit "root")out ->
FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->
YaP5(memory s)si hp scratch ->evaluate(payload_hash_call,s)=(None,t) ->exists pl,memory s(si+n2w 0)%w=panSem.Word pl /\ exists nt,memory s(pl+n2w 40)%w=panSem.Word(n2w nt) /\ nt<=7864320.
Proof.
intros Lo M H Hi Si O Sc Fit I E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & val & z & Args & Look & Body & _ & ->).

change(extra.OPT_MMAP(eval s)[loc "si";loc "root"]=Some vs)in Args;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si,O in Args;injection Args as <-.
rewrite(proj1 M)in Look;destruct(YgTo _ _ _ _ _ Look)as[-> ->].
lazymatch type of Body with evaluate(_,?en)=_=>exact(YkIO en z hp si out scratch val Lo M H Hi eq_refl eq_refl Sc Fit I Body)end.
Qed.
End HashCount.

Module Preserve.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qa2N Qa0P QaME QaRG Qa2O QaJF.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qa5c QakM Qai9 Qi1 QaeY QajB QEE QrR.
Import QaIg Qal1 Qak3 Qak2 Qai7 QakL QkY QhZ Qmq QpH.
Import QbaG Qapx QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi Qav2 QawF Qah Qa2 QaY.
Import QbbR QbaH QayH QFQ QaJF QawY Qat5 QaAb QbP QaS.
Local Opaque guestAst evaluate_decls.
Import Qbc2 Qaq4 Qark QaqH.
Import Qbc3 QbY Qan Qaw.
Import QboR QiO Qah QaB.
Import QboS Qa6E Qa31 QboT Qbk Qdj QaPJ QbI6 QbCj QiM.
Theorem attempt_count input ctxt s0 k d c p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ygc d ->evaluate(Ygc,d)=(None,c) ->reached Yns c p u ->Yd6 p=true ->
exists si pl fin key b,reached attempt_body b p u /\mapped b /\YaG(w2n fin)(globals b) /\
Ya b(strlit "si")si /\memory b si=Word pl /\w2n si+96<=w2n pl /\
FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n YF<=w2n key /\w2n key+16<=w2n si /\Y7B b pl fin /\ (exists nt,memory b(pl+n2w 40)%w=panSem.Word(n2w nt) /\ nt<=7864320) /\Y7 b /\YbY b Yc3 Yc2 YF /\
(exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals(YcA start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\
(exists n m,Yj b si 48=Word(n2w n) /\n<1073741824 /\Yj b si 64=Word(n2w m) /\m<1073741824) /\
w2n si+96<=w2n fin .
Proof.
intros D start At Dec Path Mark.

assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YP _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(Ybtb input ctxt s0 k d c D At Dec)as(base & key & endp & Hp & Key & Front & KBase & HpD & Dc & Hsi & Obj & Desc).
set(si:=Yaa base(n2w(LENGTH input)+n2w 8)%w)in *;set(pl:=Yaa si(n2w 96))in *.
destruct(YaWh input ctxt s0 k d c D At Dec)as(other & scratch & fin & Hb & Low & Sc & Hfin & Cap & Si & Layout).
unfold Yo in Hp,Hb;rewrite Hp in Hb;injection Hb as <-;fold si in Si,Layout.
unfold Yo in HpD,Hfin;rewrite Hfin in HpD;injection HpD as <-.
assert(Floor:YaG(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(Yby1 c u p si(w2n fin)Mc Si Floor Path Mark)
as(h & t & root & Sih & Rth & Mem & Above & Heap & Room & Hi & Rh & Hash & Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_ & Post & _);pose proof(proj2(Yam _ _ Post Yns c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(Ya6a h t si root(Yaa root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)
ltac:(pose proof(w2n_lt(Yaa root(n2w 32)));lia)ltac:(rewrite Mem;apply(YaZb _ _ fin);[lia|exact Layout])Hash)as Keep.
pose proof Layout as Layout0;destruct Layout as(Ss & SiRoom & pl' & rq & n & P & _ & _ & _ & _ & _ & _ & Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as <-.
destruct Input as(Sp & PlRoom & _).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite <-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(YaOP input ctxt s0 k d c D At Dec)as(base' & Hb' & hp' & G' & Span & _).
unfold Yo in Hb';rewrite Hp in Hb';injection Hb' as <-.
change(Yo c hp')in G';unfold Yo in G';rewrite Hfin in G';injection G' as <-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaG(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(Yaf8 h t _ Mh);[exists(Yaa root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qau.Yad _ _ _ D).
destruct(Ya3A start d c h t base M Base At Dec Rh Hash Hp)as(AtArena & Sponge & FrontSi & BaseCap).
destruct(YaOO input ctxt s0 k d c D At Dec)as(bb & PtrB & _ & _ & _ & Gap).
unfold Yo in PtrB;rewrite Hp in PtrB;injection PtrB as <-;fold si in Gap.
rewrite Yq in Gap by(change(w2n Yy)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yy)by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(YaOp si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yy-w2n si);lia|apply WORD_LS;lia]))as Space;
change(w2n si+96<=w2n(Yaa si(n2w 96)))in Space;lia. }
assert(HsiT:Ya t(strlit "si")si)by(unfold Ya;rewrite(proj1(YxW _ _ _ _ Hash));exact Sih).
pose proof(YP _ _ _ _ Hash Mh)as Mt.
destruct(YbyY _ t u p si(proj1 Mt)HsiT Rt Mark)as(b & Reach & Sb & MemB & Gb & Cb & Db).
exists si,pl,fin,key,b;split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(Yaf8 h t _ Mh);[exists(Yaa root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split;[apply(Yay5 c b pl fin fin Desc(N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split.
{ assert(Lo:2701131776<=w2n(Yaa root(n2w 32))).
  { change (2701132496<=w2n key) in Front;lia. }
  destruct(HashCount.YjBi h t si root(Yaa root(n2w 32))scratch Lo Mh Heap Hi Sih Rth(eq_trans Sh Sc)
    ltac:(pose proof(w2n_lt(Yaa root(n2w 32)));lia)
    ltac:(rewrite Mem;apply(YaZb _ _ fin);[lia|exact Layout0])Hash)as(p0 & Po & nt & Cnt & Bnd).
  rewrite Mem,(proj1 WORD_ADD_0),Obj in Po;injection Po as <-.
  exists nt;split;[|exact Bnd].
  rewrite Mem in Cnt;rewrite MemB,Saved;[exact Cnt|rewrite Yq by(pose proof(w2n_lt fin);lia);lia|rewrite Yq by(pose proof(w2n_lt fin);lia);lia]. }
split;[unfold Y7,YaL in *;rewrite Gb;exact AtArena|split;[unfold YbY in *;rewrite Gb;exact Sponge|split]].
+ destruct(Ya5o start d Ygc M Base eq_refl At)as(out & Init & DOut & hp0 & H0 & R0).
rewrite Hp in H0;injection H0 as <-.
pose proof(Yao _ _(proj1 mpt_scratch_checks)(Ygc,d)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Dec)as DcOut.
pose proof(proj2(Yam _ _(proj1 mpt_scratch_checks)Yns c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(Yao _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|].
split;[exact Init|lia].
+ split.
* destruct(YajX input ctxt s0 k d c base(strlit "st0")40(or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns & N & Bn).
destruct(YajX input ctxt s0 k d c base(strlit "cd")56(or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m & MM & Bm).
exists ns,m;unfold Yj in *;fold si in N,MM;rewrite MemB,!Saved by(rewrite Yq;pose proof(w2n_lt fin);lia);auto.
* lia.
Qed.
Import QbNg Qbv0 QbtC QbyO QboU Qbv1 Qfj Qba Qa6A QbI6 Qb8B QaML QboW Qay1 Qnk QaDh QatJ.
Theorem scan_count input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Yec u ->
exists si pl fin key,Ya u(strlit "si")si /\Ya u(strlit "pl")pl /\memory u si=Word pl /\
w2n si+96<=w2n pl /\FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n YF<=w2n key /\w2n key+16<=w2n si /\YaG(w2n fin)(globals u) /\Y7B u pl fin  /\ (exists nt,memory u(pl+n2w 40)%w=panSem.Word(n2w nt) /\ nt<=7864320).
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Mk:Yd6 Yec=true)by reflexivity.
destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
destruct(YaIp HostMemory _ start _ u _ M Site Tail Mk)as(d & c & At & Run & Suffix).
destruct(attempt_count input ctxt s0 k d c _ u D At Run Suffix Mk)
as(si & pl & fin & key & b & Reach & Mb & F & Si & Obj & Gap & Key & Front & Room & Desc & (nt & Cnt & Bnd) & Arena & (St & Pad & As & Ap & SL & PL) & (out & Out & OutStart & OutRoom) & (n & m & N0 & BoundN & M0 & BoundM) & SiSpan).
destruct(YaRJ b u _ si pl Reach Mk Si Obj)as(R & Pv & Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in *.
assert(W:YtY v(w2n fin)Yc3 Yc2 out)by(unfold YtY;change(YtY b(w2n fin)Yc3 Yc2 out);unfold YtY;auto 8).
pose proof(proj1 Desc)as Size.
destruct(Ya9v v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)
as(h & Rh & Mh & Wh & Sh & Ph & Kh).
destruct(YaRI h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)
as(db & Rdb & Mdb & Wdb & Sdb & Pdb & Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yj db si 48=Word(n2w n))by(unfold Yj;rewrite Slots;[exact N0| |];rewrite Yq by lia;lia).
assert(Cdb:Yj db si 64=Word(n2w m))by(unfold Yj;rewrite Slots;[exact M0| |];rewrite Yq by lia;lia).
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YF)by(apply N.leb_le;vm_cast_no_check(eq_refl true));lia).
destruct(YbkV db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)
as(z & Rz & Mz & (Az & Fz & _) & Kz & Lz).
destruct(YaZ8 z u _ _ Mz Az Fz Rz Mk)as(last & Rest & Ml & Ll & Al & Fl & Kl).
pose proof(Yaln last u(proj1 Ml)Rest)as ->.
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,fin,key;split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Sdb|].
split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|].
split;[rewrite Keep by lia;exact Obj|].
split;[exact Gap|split;[exact Key|split;[exact Front|split;[exact Room|split;[exact Fl|]]]]].
split.
- apply(Yay5 b u pl fin fin Desc(N.le_refl _));intros;apply Keep;lia.
- exists nt;split;[|exact Bnd].
  rewrite Keep;[exact Cnt|rewrite Yq by lia;lia|rewrite Yq by lia;lia].
Qed.
End Preserve.

Module Tx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeY QaYA QaAc QgX Qbk Qba Qfz Qaa QJ Qaf Qao Qax QaU QG Qfl QaP Qcv Qag QT QN QU QcJ Qbi Qol QY QcN Qc8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaZ QaVV.
Import SourceSemantics.
Import Qa1N Qdo QcF Qan Qad Qae QeF Qf6 Qgc QbCl Qaj QgI.
Import Qa2T.
Theorem header_fields input ctxt s0 k h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yyk h ->
exists hdr si pl arr n,
Yo h hdr /\w2n hdr<=w2n Yy /\Ycw h hdr /\Ya h(strlit "si")si /\
memory h si=Word pl /\w2n YF<=w2n pl /\w2n pl+48<=w2n hdr /\
memory h(pl+n2w 32)%w=Word arr /\memory h(pl+n2w 40)%w=Word(n2w n) /\n<=7864320 /\
(0<n ->w2n YF<=w2n arr /\Yw9 start hdr arr) /\w2n arr+16*n<=w2n hdr /\Yod h arr hdr n.
Proof.
intros D start Root;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Ye9 _ _ _ _ _ _(proj1 header_scan_checked)C Root)as(st & Reach & Route).
destruct(YaBQ input ctxt s0 k st D Reach)as(hdr & H & Hi & Layout).
destruct(Preserve.scan_count input ctxt s0 k st D Reach)
as(si & pl & fin & key & Si & Pl & Obj & Gap & Key & Front & Room & (hp & Hp & Floor & _) & (Size & arr & n & Arr & Num & Bound & Order & Fits & [Raw Bounds]) & nt & Cnt & Bnd).
rewrite Num in Cnt;injection Cnt as Cnt.
rewrite !N.mod_small in Cnt by(change(dimword 64)with 18446744073709551616;lia).
unfold Yo in H;rewrite H in Hp;injection Hp as <-.
destruct(YaBw st h pl arr n(YN _ _ C _ _ Reach)Pl Arr Num ltac:(lia)Route)
as(Pos & Mem & Gl & Dom & Byte & Loc).
exists hdr,si,pl,arr,n;split;[unfold Yo;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(Yqm st h hdr hdr Layout(N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold Ya;rewrite Loc;exact Si|];rewrite Mem;split;[exact Obj|split;[lia|split;[lia|split;[exact Arr|split;[exact Num|split;[lia|]]]]]].
split.
- intro Nonempty;specialize(Order Nonempty);split;[lia|right;intros k' K';unfold start in K';rewrite Key in K';injection K' as <-;lia].
- split;[lia|apply(Ycdr st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto]].
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbNt QbNu QbJh QfM QbmR QbqO QdB QbY QPi Qan QaP QQ QT QN QU QJ Qao Qa3 Qaa Qad Qae QfQ QcF QaS Qah Qc8 Qba.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import QbWR QgH QbWS QbI0 QbFM Qam QbCy Qd9 QcJ Qgv Qab.
Import Qb8R QfV QdP QNm QeF Qf6 Qgc QZ Qfr QY.
Import extra.
Import QcgO.
Theorem tx_args {F}(start en caller:state 64 F)site hdr si pl st pad arr n ls:
mapped en ->Ya en(strlit "si")si ->memory en si=panSem.Word pl ->Yo en hdr ->
w2n hdr<=w2n Yy ->Ycw en hdr ->YbY en st pad YF ->
w2n YF<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=panSem.Word arr ->memory en(pl+n2w 40)%w=panSem.Word(n2w n) ->n<=7864320 ->
(0<n ->w2n YF<=w2n arr /\Yw9 start hdr arr) ->w2n arr+16*n<=w2n hdr ->Yod en arr hdr n ->
lreach YfU en site caller ->YJ site(strlit "build_mpt_indexed")Yac0 ->
QJ.entry_call caller(strlit "build_mpt_indexed")Yac0(Yh guestFn_build_mpt_indexed)ls One ->
exists out,extra.OPT_MMAP(eval caller)Yac0=Some[ValWord arr;ValWord(n2w n);out].
Proof.
intros M Si Obj Ptr Cap Table Layout Low Room Arr Count Bound Ord Size Values Lex Site(vs & Args & Look & Tick).
destruct(Yf6D en caller site Yac0 hdr si pl st pad M Si Obj Ptr ltac:(lia)Cap Table Layout Lex Site)
as(pre & To & Sub & Mp & Pl & (mark & Hp & Grow & Limit) & T & Keep).
pose proof(YiNv pre caller site Sub Site)as ->.
assert(A:memory pre(pl+n2w 32)%w=panSem.Word arr)by(rewrite Keep;[exact Arr|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]).
assert(N:memory pre(pl+n2w 40)%w=panSem.Word(n2w n))by(rewrite Keep;[exact Count|rewrite Yq;pose proof(w2n_lt hdr);lia|rewrite Yq;pose proof(w2n_lt hdr);lia]).
change(extra.OPT_MMAP(eval pre)[YkL(strlit "pl")32;YkL(strlit "pl")40;Var Local(strlit "txr")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval pre(YkL(strlit "pl")32))as[x|]eqn:X;[|discriminate].
destruct(eval pre(YkL(strlit "pl")40))as[y|]eqn:Y;[|discriminate].
destruct(Yhm _ _ _ X)as(wx & ->);destruct(Yhm _ _ _ Y)as(wy & ->).
destruct(YJV _ _ _ _ X)as(px & Px & Ax);destruct(YJV _ _ _ _ Y)as(py & Py & Ay).
unfold Ya in Px,Py,Pl;rewrite Pl in Px,Py;injection Px as <-;injection Py as <-;unfold Yj in Ax,Ay;rewrite A in Ax;rewrite N in Ay;injection Ax as <-;injection Ay as <-.
destruct(eval pre(Var Local(strlit "txr")))as[out|]eqn:O;[|discriminate].
exists out;unfold Yac0;cbn[extra.OPT_MMAP];rewrite X,Y,O;reflexivity.
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbNt QbNu QbJh QfM QbmR QbqO QdB QbY QPi Qan QaP QQ QT QN QU QJ Qao Qa3 Qaa Qad Qae QfQ QcF QaS Qah Qc8 Qba.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Ast.
Import QbWR QgH QbWS QbI0 QbFM Qam QbCy Qd9 QcJ Qgv Qab.
Import Qb8R QfV QdP QNm QeF Qf6 Qgc QZ Qfr QY.
Import extra.
Import SourceSemantics.
Import QcgO Qa2T Qgy Qch Qax Qfl QaU Qaf QG Qaj Qau Qac.
Import Qbv6.
Theorem tx_count input ctxt s0 k en caller site ls:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YfU en ->
lreach YfU en site caller ->YJ site(strlit "build_mpt_indexed")Yac0 ->
QJ.entry_call caller(strlit "build_mpt_indexed")Yac0(Yh guestFn_build_mpt_indexed)ls One ->
exists arr n out,extra.OPT_MMAP(eval caller)Yac0=Some[ValWord arr;ValWord(n2w n);out] /\ n<=7864320.
Proof.
intros D start At Lex Site Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yb56 start en M(Yad _ _ _ D)At)as Layout.
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YaJe start en(proj1 M)At)as(h & bindings & rt & To & Act & Eq).
destruct(header_fields input ctxt s0 k h D To)
as(hdr & si & pl & arr & n & Ptr & Cap & Table & Si & Obj & Low & Room & Arr & Count & Bound & Ord & Size & Values).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YfU,One)))by(lazymatch goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct(YpR h _ _ _ _ _ _ _ _[ValWord si] (YN _ _(proj1 M)_ _ To)Fn Act A)as(_ & B);subst en;subst bindings.
destruct(tx_args start _ caller site hdr si pl Yc3 Yc2 arr n ls
 Me eq_refl Obj Ptr Cap Table Layout Low Room Arr Count Bound Ord Size Values Lex Site Enter)as(out & Args).
exists arr,n,out;exact(conj Args Bound).
Qed.
End Tx.

Module Indexed.

Import Base Classical words alignment lemmas finite_map alist extra list string mlstring asm panLang panSem panProps Ast SourceSemantics QT QU QQ QN Qay Qaj Qaa QJ.
Import QG Qae Qat QaC Qax Qao Qa3 QdP QbFY QNm QcB QdC Qgl Qgi QhM Qdx Qdt QdG Qa5 Qb8Z Qai Qaf QaH Qau.
Import Qdz QaRr Qdhb Qcfh QbFf Qb8Z QdW8 Qbv8 Qtr Ql7 QaD3 Qo4 Q2j QA4 Qb0.
Open Scope N_scope.
Local Opaque evaluate guestAst source_work.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation builder:=(Yh guestFn_build_mpt_indexed).

Import QbyX QfV QaNP QaZ QbB QcR Qd9 Qb8S QmQ QdB Qab Qad.
Definition build:=strlit "build_mpt_indexed".
Definition invoke xs:prog 64:=panLang.Call(Some(None,None))build xs.
Definition tx:=invoke Yac0.
Definition wd:=invoke Y61.
Definition wd_mark(p:prog 64):=match p with
|panLang.Call _ f [_;Var Local n;_]=>bool_decide(f=build /\ n=strlit "nwd")
|_=>false end.
Lemma wd_route:unique_route[seq_first]wd_mark YKl wd.
Proof.
change(Ypz(path_mark [] wd_mark)YKl /\ wd=wd /\ wd_mark wd=true).
unfold Ypz,YAm;repeat match goal with |- _ /\ _=>split end;
 lazymatch goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end.
Qed.
Lemma header_origin(start caller:S)xs0:~In xs0 YZl ->code start=Yi ->
 reached QG.entry_call start(panLang.Call(Some(None,None))build xs0)caller ->
 exists block,reached QG.entry_call start YfU block /\
 lreach YfU block(panLang.Call(Some(None,None))build xs0)caller.
Proof.
intros NotBlock C Path.
assert(Here:YJ(panLang.Call(Some(None,None))build xs0)build xs0)by(split;reflexivity).
destruct(YNI _ _ _ _ Path)as[Local|(p & s & name & xs & body & bindings & rt & Earlier & Call & Act & Local)].
{ exact(False_rect _(Yfo _ _ _ _ _ _ Local Here)). }
pose proof Act as(av & _ & Look & _);unfold lookup_code in Look;rewrite(YN _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP Yi name)as[[params[pc r]]|]eqn:Decl;[|discriminate].
destruct(_ && _)%bool in Look;[injection Look as <- _ <-|discriminate].
assert(Visited:reached QG.entry_call start pc(set_locals bindings(dec_clock s))).
{ refine(reached_child _ _ _ _ _ _ Earlier _);destruct p;cbn[YJ]in Call;try contradiction;
destruct Call as[-> ->];first[eapply called_run;exact Act|eapply bound_run;exact Act]. }
pose proof(Yfo _ _ _ _ _ _ Local Here)as A.
pose proof Decl as DF;unfold Yi in DF.
pose proof(YbVq(functions guestAst)name params pc r(strlit "build_mpt_indexed")xs0 DF A)as Owners.
assert(Table:YaBu build=[strlit "payload_header";strlit "execute_block"])by
(vm_cast_no_check(eq_refl [strlit "payload_header";strlit "execute_block"])).
change(In name(YaBu build))in Owners;rewrite Table in Owners.
destruct Owners as[<-|[<-|[]]].
- assert(B:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(Yh guestFn_payload_header,One)))by
 (vm_cast_no_check(eq_refl(Some([(strlit "si",One)],(Yh guestFn_payload_header,One))))).
 assert(T:pc=Yh guestFn_payload_header)by congruence;subst pc.
 eexists;split;[exact Visited|exact Local].
- assert(B:FLOOKUP Yi(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(Yh guestFn_execute_block,One)))by
 (vm_cast_no_check(eq_refl(Some([(strlit "si",One);(strlit "hdr",One)],(Yh guestFn_execute_block,One))))).
 assert(T:pc=Yh guestFn_execute_block)by congruence;subst pc.
 assert(A0:allcalls build(Yh guestFn_execute_block)=YZl)by(vm_cast_no_check(eq_refl YZl)).
 exfalso;apply NotBlock;rewrite <-A0;exact A.
Qed.
Local Opaque Yi EndDigest.price.
(* Reuse the shorter node serialization quote at both header roots. *)
Definition digest_cap:N:=38000000000000000000.
Lemma digest_ok:covered_starts(fun _ _ s0 k=>
 Ycj QG.entry_call(set_clock k s0)(Yh guestFn_mpt_root)digest_cap).
Proof.
refine(Yb9 _ _ _ EndDigest.covered).
intros input ctxt s0 k Pay s r t j At M E Nt W.
refine(N.le_trans _ _ _(Pay s r t j At M E Nt W)_).
apply N.leb_le;vm_cast_no_check(eq_refl true).
Qed.
Section Prices.
Variable start:S.
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w 2701131776.
Hypothesis U:YC QG.entry_call start 0.
Hypothesis P:YB QG.entry_call start 0.
Lemma fund (Live:forall s,reached QG.entry_call start ridge s->Ybt6 start s)
 (SetFee:Ycj QG.entry_call start(Yh guestFn_mpt_set)Qb7E.set_price)
 (RootFee:Ycj QG.entry_call start(Yh guestFn_mpt_root)digest_cap)
 (entry:S)n limit(Me:mapped entry)(Ae:reached QG.entry_call start builder entry)
 (NumE:Ya entry(strlit "n")(n2w n))(Limit:n<=limit):
 limit<=7864320 ->
 Qdx.YbV entry builder(CountedTrie.ridge_work limit Qb7E.set_price digest_cap).
Proof. intro Small.
  assert(Fee:Ycj builder entry builder (CountedTrie.ridge_work limit Qb7E.set_price digest_cap)).
  { 
    apply(CountedTrie.ridge_trie_budget limit start).
    - intros st Visit;pose proof(Yn _ _ _ _ _ _ Ae Visit)as SiteG.
      split;[exact(YgXA _ _ 0 M B U P(N.le_0_l _)SiteG)|split;[exact(Live st SiteG)|]].
      unfold QdW9.left;rewrite(EndIndexed.local_n _ _ Me Visit),(Ya47 _ _ _ NumE),w2n_n2w.
      change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;lia.
    - intros st r t i R;exact(SetFee st r t i(Yn _ _ _ _ _ _ Ae R)).
    - intros st r t i R;exact(RootFee st r t i(Yn _ _ _ _ _ _ Ae R)). }
  intros r t i;exact(Fee entry r t i(reached_root _ _)Me).
Qed.
End Prices.
Definition price n:=CountedTrie.ridge_work n Qb7E.set_price digest_cap.
Definition tx_price:=Eval vm_compute in YI tx+price 7864320.
Definition wd_price:=Eval vm_compute in YI wd+price 3932160.
Lemma tx_eq:tx_price=YI tx+price 7864320.
Proof. vm_cast_no_check(eq_refl tx_price). Qed.
Lemma wd_eq:wd_price=YI wd+price 3932160.
Proof. vm_cast_no_check(eq_refl wd_price). Qed.

Theorem calls:covered_starts(fun _ _ s0 k=>
 Ycj QG.entry_call(set_clock k s0)tx tx_price /\ Ycj QG.entry_call(set_clock k s0)wd wd_price).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _ Ydh(YaI _ _ Yjvn(YaI _ _ Qb7E.sharp_set digest_ok))))).
intros input ctxt s0 k(D & Facts & Live & SetFee & RootFee).
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
set(start:=set_clock k s0)in *.
pose proof(Yad _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
destruct(YhG start M B(YhK _(proj1 M)Sites))as(U & P).
rewrite tx_eq,wd_eq;split;intros caller r t j R Mc.
- destruct(header_origin _ _ Yac0 ltac:(intros[Bad|[Bad|[Bad|[]]]];discriminate)(proj1 M)R)as(en & At & Path).
  assert(Here:YJ tx build Yac0)by(split;reflexivity).
  refine(QcSp.Yiu9 build Yac0 (price 7864320) caller Mc _ r t j).
  intros body ls rt Enter.
  pose proof Enter as(vs & A & Look & Tick).
  change(lookup_code(code caller)(strlit "build_mpt_indexed")vs=Some(body,(ls,rt)))in Look.
  rewrite(proj1 Mc)in Look;pose proof Look as Decl;unfold lookup_code in Look;rewrite QNm.builder_decl in Look.
  destruct(_ && _)%bool in Look;[injection Look as <- Ls <-|discriminate Look].
  destruct(Tx.tx_count input ctxt s0 k en caller tx ls D At Path Here Enter)as(arr & n & out & Args & Size).
  change(extra.OPT_MMAP(eval caller)Yac0=Some vs)in A;rewrite Args in A;injection A as <-.
  destruct(Qa3D.YcW6 _ _ _ _ _ _ _ _ 1%nat(strlit "n")One (n2w n)
    QNm.builder_decl Decl eq_refl eq_refl)as(_ & LocalN).
  refine(fund start M B U P Live SetFee RootFee (set_locals ls(dec_clock caller)) n 7864320 Mc _ _ Size(N.le_refl _)).
  + unfold tx,invoke in R;eapply reached_child;[exact R|eapply called_run;exact Enter].
  + exact LocalN.
- destruct(header_origin _ _ Y61 ltac:(intros[Bad|[Bad|[Bad|[]]]];discriminate)(proj1 M)R)as(en & At & Path).
  assert(Here:YJ wd build Y61)by(split;reflexivity).
  refine(QcSp.Yiu9 build Y61 (price 3932160) caller Mc _ r t j).
  intros body ls rt Enter.
  pose proof Enter as(vs & A & Look & Tick).
  change(lookup_code(code caller)(strlit "build_mpt_indexed")vs=Some(body,(ls,rt)))in Look.
  rewrite(proj1 Mc)in Look;pose proof Look as Decl;unfold lookup_code in Look;rewrite QNm.builder_decl in Look.
  destruct(_ && _)%bool in Look;[injection Look as <- Ls <-|discriminate Look].
  destruct(YgaM input ctxt s0 k en caller wd ls D Sites At Path Here Enter)
    as((si & pl & count & hdr & _ & _ & _ & Num & Cap & _) & _).
  destruct(Ye9 _ _ _ _ _ _ wd_route(proj1 M)R)as(e & Hit & q & u & [= <-] & Step & _ & ->).
  assert(Same:caller=e)by(inversion Step;subst;reflexivity).
  rewrite <-Same in Hit.
  assert(Nw:Ya caller(strlit "nwd")(n2w(w2n count)))by(rewrite n2w_w2n;exact Num).
  pose proof(EndWD.limit start caller(w2n count)M B U P Hit Nw Cap)as Size.
  assert(K:List.nth_error vs 1%nat=Some(ValWord count)).
  { exact(Qa3D.YcZh caller Y61 _ 1%nat(Var Local(strlit "nwd"))_ A eq_refl Num). }
  destruct(Qa3D.YcW6 _ _ _ _ _ _ _ _ 1%nat(strlit "n")One count QNm.builder_decl
   Decl eq_refl K)as(_ & LocalN).
  refine(fund start M B U P Live SetFee RootFee (set_locals ls(dec_clock caller)) (w2n count) 3932160 Mc _ _ Size ltac:(lia)).
  + unfold wd,invoke in R;eapply reached_child;[exact R|eapply called_run;exact Enter].
  + rewrite n2w_w2n;exact LocalN.
Qed.
End Indexed.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp QaBN Qo9 Qut Qaq2 Qb6 Qaxk Qdn QaNb.
Import Qb0 Qxn Qu1 QJ QUn QBx Qpc QtV Qfb QhZ QjV Qgi Qgl QmQ QrN Qqf.
Import QaUU QJ9 QLz Qb7E Qbmq QaUV QqD Qa7G QLa QLl Qml.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import Qau QdC QcB QhM QbvA QcAY QcRV QbFf.
Import QcRW QdgJ QdgK QaNP.
Import QdW4 QcoZ Qco0 QdW7 QdgL Qab QTt Qkg Qaa.
Import QdW8 QdXb.
Import Qco1 QzL QfV QbyX.

Definition mark(p:prog 64):option N:=match p with
|panLang.Call _ f (_::arg::_)=>if bool_decide(f=strlit "build_mpt_indexed")then
 Some(match arg with Var Local _=>Indexed.wd_price|_=>Indexed.tx_price end)else None
|_=>None end.
Definition payload_price:N:=809285358078336547274.
Local Opaque region_quote Qco1.header_layers Qco1.YghQ marked_regions.
Lemma reflected:region_quote mark Yd4Z Ydyy(Yh guestFn_payload_header)=Some payload_price.
Proof. vm_cast_no_check(eq_refl(Some payload_price)). Qed.
Lemma sites:marked_regions mark(Yh guestFn_payload_header)=
 [(Indexed.tx,Indexed.tx_price);(Indexed.wd,Indexed.wd_price)].
Proof. vm_cast_no_check(eq_refl [(Indexed.tx,Indexed.tx_price);(Indexed.wd,Indexed.wd_price)]). Qed.
Theorem header_phase:phase_ok Header payload_price.
Proof.
refine(Yb9 _ _ _(YaI _ _(YaI _ _ Yh1 Ydh)(YaI _ _ Qco1.payload_env Indexed.calls))).
intros input ctxt s0 k((D&Facts)&Env&TxCall&WdCall).
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock k s0)M B(YhK _(proj1 M)Sites))as(Un & P).
set(body0:=Yh guestFn_payload_header).
intros start out fin cost AtH Mh.
assert(Prices:Ykr body0 start Ydyy).
{ intros f ps p sh n Decl;unfold Ydyy;destruct(bool_decide(f=strlit "block_rlp_length"))eqn:Len.
{ intros Fee;apply Yfu;exact(Yjsl _ _ _ _ _ _ Decl Fee). }
destruct(bool_decide(f=strlit "compute_requests_hash"))eqn:Test.
- apply bool_decide_spec in Test;rewrite Test in Decl;intros[= <-].
rewrite QaUU.requests_decl in Decl;injection Decl as _ <- _.
intros en r t j Path Me.
destruct(Y5q _ _ _ no_hash _ _ YkIj start en _(proj1 Mh)Path hash_marked)as(v & V & Tail).
pose proof(cut_path_reaches _ _ _ _ _ V)as Rv.
pose proof(Yn _ _ _ _ _ _ AtH Rv)as Full.
destruct(YkIi _ v 0 M B Un P(N.le_0_l _)Full)as(hp & fp & sp & (H & _) & Low & Cap & _).
exact(YiNE en Me(YlcO v en hp(path_mapped _ _ _ _ M Full)H Cap Tail)r t j).
- intros Fee st r t j At;exact(Env _ _ _ _ _ Decl Fee st r t j(Yn _ _ _ _ _ _ AtH At)). }
assert(Regions:region_checks(reached body0 start)mark body0).
{ apply Y3M;intros p n In;unfold body0 in In;rewrite sites in In.
  destruct In as[X|[X|[]]];injection X as <- <-;intros s r t j R.
  - exact(TxCall s r t j(Yn _ _ _ _ _ _ AtH R)).
  - exact(WdCall s r t j(Yn _ _ _ _ _ _ AtH R)). }
refine(Yabo mark Yd4Z Ydyy(reached body0 start)(fun _=>true)
 (fun _ _ _ _ _ _ R Edge=>reached_child _ _ _ _ _ _ R Edge)
 Prices _ _ Regions _ reflected start out fin cost(reached_root _ _)Mh).
apply Qbvz.loops_checks.
unfold Yh;cbn[guestFn_payload_header body reached_loops].
repeat split;intros extra Q;injection Q as <-.
intros st r t j At Map E Nt W.
destruct(YhoN _ st 0 M B Un P(N.le_0_l _) (Yn _ _ _ _ _ _ AtH At))as(hp & fp & sp & (H & _) & Low & Cap & _).
exact(wd_loop_price st t hp r j Map H Low Cap E Nt W).
Qed.

Lemma saving_checked:Qco1.payload_price=payload_price+742068497220643453482.
Proof. vm_cast_no_check(eq_refl(payload_price+742068497220643453482)). Qed.
Theorem install p:YHQ p ->YHQ(replaced p Header payload_price).
Proof. intros H;exact(YBZ _ _ _ H header_phase). Qed.
(* The attempt prefix also contains a direct reference to the Header price. *)
Import Qb7F QcSo.
Definition head_env(init:N) f:=
 if bool_decide(f=strlit "payload_header")then Some payload_price else
 if bool_decide(f=strlit "state_init")then Some init else fast_static f.
Local Opaque fast_static.
Lemma prefix_env {F}(start:state 64 F)init
 (Db:Ycj QG.entry_call start(Yh guestFn_nodedb_build)returning_price)
 (Si:Ycj QG.entry_call start(Yh guestFn_state_init)init)
 (Ph:Ycj QG.entry_call start(Yh guestFn_payload_header)payload_price):
 Ykr QG.entry_call start(head_env init).
Proof.
intros f ps p sh n D;unfold head_env;destruct attempt_decls as(S & P & E & V).
destruct(bool_decide(f=strlit "payload_header"))eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros[= <-];rewrite P in D;injection D as _ <- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init"))eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros[= <-];rewrite S in D;injection D as _ <- _;exact Si. }
exact(fast_static_sound _ _ _ Db _ _ _ _ _ D).
Qed.
End HeaderFix.

Module WithdrawalsHeapFix.

Module Tables.
Import Qbd.
Import Qaz.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby.
Import Parameters.
Import Qba Qbk QG Qav QQ Qa0.
Import Qaa QaU Qc0.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan.
Import QaB.
Import QdT.
Import Qck.
Import Qb4.
Import alignment.
Import Qgh.
Import extra.
Import option.
Import Qb7 Qas.
Import Qrk.
Import asm.
Import list.
Import alist.
Import Qcs QhV.
Import ffi.
Import QKt.
Import QeH.
Import QF3.
Import QhA.
Import QQf.
Import QY1.
Import Qdf.
Import QZT.
Import QZM.
Import QqA.
Import QTb.
Import Q0C.
Import QWJ Qew.
Import QMv Q0D Qa3 Qa0A.
Import Qsf Q0e.
Import QZk.
Import QQH.
Import Q09.
Import QOJ QZN QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV QfG Q1Q.
Import QW0 QeC Qwp QrZ Qb0 Qam Qcw Qab QaN QaW Qey QdT Qd2 Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh Qej Qdm.
Import Qly QgA Qbm Qmu QhW QaL.
Import QtO QT Qah QU Qb7 Qan QmI QQ Qaf Qc1 QJ QN QdD QjX Qav.
Import QfS QCp Qar Qaq QcV Qcb QbX QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 QXe QeW Qn7 Qa4 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx QcH Qos Qb5 Qbn QiO Qae Qmd QsX QvC QqG QaS Qcu QAS Qrg Qt6 Q1R Q2f Qlj Qbk.
Import HostMemory.
Import QPu Q0V QP9.
Import Qem Qrk QdU QOJ.
Import Q1J QYL Q0W Qg6 QeE Qjc Qbf.
Import QVy QasG.
Open Scope N_scope.
Local Opaque Yi guestAst.
Import QaTs Qbmk Qk1 QaKs QcPT Qayc QJS QaRu Qaa QKm Qec QbJ Qcg QiW QbX QrZ QaSa Qao QhO QDf QKU Qaud QLU.
Local Opaque evaluate.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Theorem at_merge input ctxt s0 k high u inc:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start high ->YB QG.entry_call start high ->
Yb3 start high ->Ygd start(high+1) ->
reached QG.entry_call start wb u ->reached wb u Ybk inc ->
high+1<=clock inc -> exists bo arr idx w,QCp.withdrawal_tables inc bo arr idx w.
Proof.
intros D start U0 P0 Seeds Txs At Path Cut.
pose proof(YaH _ _ _ _ Path)as T4.
destruct withdraw_once as(Once & Lex & Mark & Shape).
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yi)as C.
destruct(Ya2r start u _ _ _ Once Lex Mark C At)as(bb & caller & args & ls & rt & Rb & R & Site & Enter & ->).
rewrite Shape in R,Site.
change(clock inc<=clock caller-1)in T4.
destruct(YcoW bb(strlit "process_withdrawals")YiW caller args eq_refl R Site)as(z1 & v1 & h & t0 & E1 & V & E2 & E3 & Lh & Lt & R1).
pose proof(YaH _ _ _ _(Yac _ _ _ _ R1))as T5.
destruct(YcTi input ctxt s0 k high bb z1 v1 h t0 D U0 P0 Seeds Rb E1 E2 E3 Lh Lt ltac:(lia))
as(bo & arr & pl & rows & n & bs & cell & nib & Pl & Bs & Cat & Ch & Done).
destruct(YbgA input ctxt s0 k high bb t0 bo arr pl rows n bs cell nib D U0 P0 Txs Done(strlit "process_withdrawals")YiW caller args
(proj1(proj2 block_walks))R1 Site ltac:(lia))as(Rs & Ms & Pls & Nu & Cs).
pose proof(proj1(proj1(proj1 Cs)))as Cu.
pose proof Done as[((b1 & _ & _ & _ & _ & Sw & Low & Sp & _) & _)_ _ _ KeyLo _ _ _ NibC NibPl _ _].
assert(Ent:reached YiW caller wb(set_locals ls(dec_clock caller))).
{ unfold YJ in Site;cbn in Site;destruct Site as(_ & <-);eapply reached_child;[apply reached_root|econstructor;exact Enter]. }
destruct(YgMq input ctxt s0 k caller high bo arr pl rows n bs cell nib inc D U0 P0 Rs
(Yn _ _ _ _ _ _ Ent Path)ltac:(lia)Pls Sw Low Nu NibC Sp NibPl KeyLo Cu)
as(s & idx & w & buf & pins & directory & floor & Root & To & Eq & W & [KB _ _ Arr Al Hi _] & Group & Pin & Off & Catalog & Nib & NibFloor & SpongeFloor).
exists bo,arr,idx,w;exact W.
Qed.
End Tables.

Module Accounts.
Import Base Classical words lemmas finite_map extra string mlstring panLang panSem panProps Ast Qi5 Qjb.
Import Qc2 QN QT QJ Qaf Qax QDf QU Qaa QY Qbi.
Open Scope N_scope.
Import asm QbhO QUh QaI Qak Qbz Qbpa QKU Qfo QdF Qbe Qc0 QWS QaXN.
Import QaO QaT QCp Qaq QZ QaB Qav Qah QhO QJS QagJ QaX QaM Qg1.
Import QpJ QiW QDf Qac QasG QQ QbX Qav0 Qew Qar Qbm QbW QaG Qa9.
Import Qa4 Qc9.
Local Opaque Yi evaluate.
Import Qag5 Qav0 QQ.
Import Qbx Qad QiJ Qh4 Qae.
(* At the merge site ts is the heap pointer saved by the fresh-tx call.
   The account table is allocated above it, with 128 bytes per entry. *)
Lemma bounded_aw {F}(sys z:state 64 F)outer bo arr idx w d:
mapped z ->QCp.withdrawal_tables z bo arr idx w ->Yo sys(w_ts w) ->
room sys<=room z+d ->eval z YceG=Some outer ->
Y9R(set_var(strlit "aw")outer z)(strlit "aw")(d/128).
Proof.
intros M(hp & a & rd & wr & Hp & _ & High & _ & _ & _ & _ & Ts &
 _ & _ & _ & _ & _ & _ & _ & _ & Lr & Lw & Ls & End & _ & _ & _ & Slot &
 _ & _ & _ & Items & _) H Delta V.
set(r:=YlX(w_wr w)wr).
assert(Rdy:Yay z hp r)by exact(proj1(Items r(or_intror(or_intror(or_introl eq_refl))))).
assert(Cell:Yj z(w_ts w)16=Word(Yv r))by exact(proj2 Slot).
assert(Str:table_stride r=24)by reflexivity.
assert(Out:outer=ValWord(Yv r)).
{ unfold YceG in V;cbn[eval extra.OPT_MMAP]in V;rewrite Ts in V.
cbn in V;destruct(classical_dec _)in V;[|discriminate V];unfold Yj in Cell;change(n2w 16+n2w 0)%w with(n2w 16:word 64)in V;rewrite Cell in V;injection V as <-;reflexivity. }
subst outer;apply(YfHT _ _(Yv r)).
- change (YWW z (Yv r) (d/128)).
  pose proof (Qcb.YaO z hp r Rdy) as Ready.
  destruct (QaGn.YcaY z hp r Ready) as (c & Read & Dom & _).
  pose proof (QcAE.outer_space z hp r c Str Ready Read) as Bound.
  change(w2n(w_wr w)+88+128*w2n c<=w2n hp)in Bound.
  rewrite(YD9 sys(w_ts w)H ltac:(lia)),(YD9 z hp Hp High)in Delta.
  exists c;split;[exact(conj Dom Read)|apply N.div_le_lower_bound;lia].
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Import Base Classical string mlstring panLang panSem panProps Basic Ast HostMemory SourceSemantics QN QT Qdt.
Import QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod.
Import Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO QjV Qgi Qgl QmQ QrN.
Import Qqf QKW QJP QLF QD0 QGn QMc QKm QJV Q7g Qaca Q91.
Open Scope N_scope.
Import Qec Qk1 Qai Qcx Qcg QbJ QaIb.
Local Opaque inner_limit YgD evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YE8 YsH YhC.
Import QaUb QaUc QaRu QaUd Qayc QasG QaKs QaU Qax QcR Qch Qbk QJS QagJ.
Import Qau9 Qaf Qcg QbJ.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QdRN QdRO QdRP Qddd QcnT QaWu QpJ QhO Qag5 Qat4 Qac QKU QbX Qdx.
Import QQ.
Import QjX QiJ Qah Qab.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Theorem bounded_accounts:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)wb sys ->
forall d,(forall inc,reached wb(YhN 2 sys)Ybk inc ->room sys<=room inc+d) ->
YaGi wb sys Y2A(strlit "aw")(d/128)).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _(YqP 2 _ Ydh)(YqP 2 _ Yf7)))).
intros input ctxt s0 k(D & Facts & Meter & Runs & _)sys Root d Delta.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock(k+2)s0)M B(YhK _(proj1 M)Sites))as(U & P).
destruct(YcH _ _ _ U P)as(U1 & P1).
assert(Seeds:Yb3(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_ & Facts) & _);destruct(Facts(N.le_0_l _))as((Seeds & _) & _).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs & _).
pose proof(You 2 _ _ _ _ Root)as R.
pose proof(YN _ _(proj1 M)_ _ R)as C.
intros st At Ms A;pose proof(You 2 _ _ _ _ At)as Path.
destruct wd_aw_cut as(Closed & Base & Bad & _).
destruct(Yft _ _ _ Closed _ _ _ _ C Base Bad Path)as(p & inc & Mark & Seen & After).
pose proof(Yc9 _ _ _ _ _ C Seen Mark)as E;destruct wd_prep_cut as(_ & _ & _ & Only);rewrite Only in E.
assert(p=withdrawal_merge)as -> by(destruct E as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
destruct(YlLq inc _(YN _ _ C _ _ Seen)After)as(z & v & Frame & V & Eq).
assert(Ti:0+1+1<=clock inc)by(pose proof(YaH _ _ _ _ After);unfold YhN in *;cbn[clock set_clock]in *;lia).
destruct(Tables.at_merge input ctxt s0(k+2) (0+1)_ _ D U1 P1 Seeds Txs R Seen Ti)
as(bo & arr & idx & w & Group).
assert(Hsys:Yo sys(w_ts w)).
{ pose proof Seen as Way;rewrite wb_shape in Way.
  destruct(seq_head _ _ _ _ _ Way)as[(E0 & _)|[In|(mid & New & Rest)]];
   [discriminate E0|exfalso;exact(no_inc _ _ _ C(proj1 inc_free)In)|].
  assert(Fresh:reached QG.entry_call(set_clock(k+2)s0)Qc1.fresh_tx_call(YhN 2 sys))
   by(eapply reached_child;[exact R|rewrite wb_shape;apply seq_left_run]).
  destruct(YtK _ _ mid (0+1) M B Fresh U1 P1 ltac:(pose proof(YaH _ _ _ _ Seen);lia) New)
   as(base & H & T & _).
  pose proof(proj1(YP _ _ _ _ New(path_mapped _ _ _ _ M R)))as Cmid.
  pose proof(proj2(Yam _ _(proj1 Qth.message_transaction_pointer)wrest mid _ _ Cmid
    ltac:(vm_cast_no_check(eq_refl true))Rest))as Same.
  pose proof Group as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
  rewrite Same,T in Ts;injection Ts as EqT;rewrite <-EqT;exact H. }
change(Y9R(YhN 2 st)(strlit "aw")(d/128));rewrite Eq.
refine(bounded_aw sys z v bo arr idx w d _ _ Hsys _ V).
- change(mapped(YhN 2 st))in Ms;rewrite Eq in Ms;exact Ms.
- change(QCp.withdrawal_tables(Yl z)bo arr idx w);rewrite Frame;exact Group.
- change(room sys<=room(Yl z)+d);rewrite Frame;exact(Delta inc Seen).
Qed.
End Facts.
End Accounts.

Module Builder.
Import Base words finite_map list string mlstring panLang panSem panProps Ast Qb3 Qay QN QT.
Import QU QQ Qb6 Qdn Qi2 Qnj QQE QTk Qtx QDG Qqg QCR QDC QBd.
Import QwZ QCU Qbqo Qdt.
Open Scope N_scope.
Import QagJ QCR QaH QdG Qay Qdt QT QN QQ Qb3 Qoy Qaw Qdx Qb6.
Import QGy QAi QbP QpK Qdn QEW Qaix Qrp Qa3J QDr Qa2G QG1 QvA Qag5.
Import QaGU Qasr QbqB QaK3 Qml Qd3 QaM QU Qc2 Qc9 QaI QaF QaX QpJ.
Import QzL QJ QaJz QbcR QhO QM9 QJS QW6.
Open Scope N_scope.
Import QdfT QLF QKm Qaca.
Section Cost.
Variable limit:N.
Definition account_region_price tail:N:=YI Y2A+(YI YazB+(1+(YbLh account_row_price limit Ydw+tail))).
Theorem account_region_at {F} root(start:state 64 F)tail:YaGi root start Y2A(strlit "aw") limit ->YCE(YPH root start)YbX tail ->
YCE(YPH root start)Y2A(account_region_price tail).
Proof.
intros Tables Tail;
intros s r t k[R A]M;destruct(Tables _ R M A)as(tab & pos & Aw & Slot & Count).
unfold account_region_price;rewrite account_scan_shape in R|-*.
eapply(Y8H _ _ _ _ _ _ _ _ _ _ _ R);intros v V AfterCap u res j.
pose proof(YYq _ _ _ _ _ Aw Slot V)as ->.
eapply(Y8H _ _ _ _ _ _ _ _ _ _ _ AfterCap);intros z Z BeforeLoop finish exit_ h.
cbn[eval]in Z;injection Z as <-.
apply(@YdVp F root start _ Ydw YbX pos account_row_price tail limit).
- exact(f_equal fst builder_outer_controls).
- intros s0 r0 t0 k0 _ M0;exact(account_row_work F s0 r0 t0 k0 M0).
- exact Tail.
- exact BeforeLoop.
- exact M.
- exact A.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Count.
Qed.
Definition builder_price tail:N:=YI Yro+(YI Yamd+account_region_price tail).
Theorem builder_at {F} root(start:state 64 F)tail:YaGi root start Y2A(strlit "aw") limit ->YCE(YPH root start)YbX tail ->
YCE(YPH root start)Yro(builder_price tail).
Proof.
intros Tables Tail s r t k[R A]M;unfold builder_price;rewrite builder_entry_shape in R|-*.
eapply(Y8H _ _ _ _ _ _ _ _ _ _ _ R);intros v V AfterIdx u res j.
eapply(Y8H _ _ _ _ _ _ _ _ _ _ _ AfterIdx);intros z Z AtAccount finish exit_ h.
exact(account_region_at _ _ tail Tables Tail _ exit_ finish h(conj AtAccount A)M).
Qed.
Definition wd_tail_cost:=YI YbX+YcjI 0.
Theorem wd_builder {F} root(start:state 64 F):
YaGi root start Y2A(strlit "aw") limit ->
YaXz root start 0 ->Ybs1 root start 0 ->
YCE(YPH root start)Yro(builder_price wd_tail_cost).
Proof. intros Acc Out Inn;apply builder_at.
- exact Acc.
- intros s r t k[R A]M;unfold wd_tail_cost;rewrite storage_tail_shape in R|-*.
eapply(Y8H _ _ _ _ _ _ _ _ _ _ _ R);intros v V Rc u res j.
exact(Yekh root start 0 Out _ res u j(conj Rc A)M).
Qed.
End Cost.
End Builder.

Module Merge.
Import Base Classical words lemmas finite_map extra string mlstring panLang panSem panProps Ast Qi5 Qjb.
Import Qc2 QN QT QJ Qaf Qax QDf QU Qaa QY Qbi.
Open Scope N_scope.
Import asm QbhO QUh QaI Qak Qbz Qbpa QKU Qfo QdF Qbe Qc0 QWS QaXN.
Import QaO QaT QCp Qaq QZ QaB Qav Qah QhO QJS QagJ QaX QaM Qg1.
Import QpJ QiW QDf Qac QasG QQ QbX Qav0 Qew Qar Qbm QbW QaG Qa9.
Import Qa4 Qc9.
Local Opaque Yi evaluate.
Import QtA Qaz QgA Qbn Qb5 QaG Qck Qfy QYX QdcU QdcV Qat4 QbVe QG.
Import Qdx Qab Qao QoG Qa3.
Local Abbreviation YLN:=(Yh guestFn_htab_union_into).
Import Qb6R Q5k.
Local Opaque Qb6R.union_allowance inner_limit.
Definition merge_fee:N:=259324028395015.
(* The empty outer loop rules out its nested union. Use the existing
   bounded union theorem on the remaining five sites. *)
Theorem YfP7 {F}(initial x:state 64 F)hp owns bs ts arr old others:
mapped initial ->reached QG.entry_call initial merge_program x ->Yhn x hp owns bs ts arr old others ->
outer_entries x 0 ->Ycj merge_program x YLN(union_allowance inner_limit).
Proof. intros M At T Empty u res t k Ru Mu.
pose proof(Yn _ _ _ _ _ _ At Ru)as Root;revert res t k.
pose proof(YN _ _(proj1 M)_ _ At)as Cx.
destruct(YcXW x YLN u Cx(proj2(proj2 union_shape))Ru)as[L|(site & c & args & ls & rt & L & Here & En & -> & _)].
{ exfalso;exact(Yfgy x u L). }
assert(Ns:YbKG site=true)by(destruct site;try reflexivity;contradiction).
destruct(QcQl.YfPX initial x hp owns bs ts arr old others site c M At T Ns L)as[(off & _ & _ & H)|(y & Ry & _ & Ly)];[exact(H args ls rt Here En Root)|exfalso].
destruct(YaSe y site c Ns(or_intror(ex_intro _ args Here))Ly)as(o & b & _ & _ & _ & Re & [(-> & _)|(v & Ev & Lw)]);[rewrite merge_stage_shape in Here;contradiction|].
destruct(Empty _ _(Yn _ _ _ _ _ _ Ry Re)Ev)as(n & -> & Le).
destruct(Qd9.lreach_first _ _ _ _ Lw)as[(-> & _)|(p6 & u6 & E6 & _)];[contradiction|].
assert(Z:n=n2w 0)by(rewrite <-(n2w_w2n n);f_equal;lia);subst n.
inversion E6;subst;match goal with H:eval _(Cmp _ _ _)=Some(ValWord ?w),W:?w<>_|-_=>apply W;cbn[eval set_var set_locals locals]in H;rewrite !FLOOKUP_UPDATE in H;cbn in H;injection H as <-;reflexivity end.
Qed.
Theorem wd_merge_bound {F}(initial x:state 64 F)bs pl rows n bo arr tx log builder:
mapped initial ->reached QG.entry_call initial merge_program x ->
YaV x bs pl rows n bo arr tx log builder ->Yo5 x ->
YbV x merge_program merge_fee.
Proof. intros M A Tables Empty.
destruct(Yhqe x bs pl rows n bo arr tx log builder Tables)as(hp & old & fresh & Top & _).
pose proof(YhoS initial x hp _ bs tx _ old fresh M A Top Empty)as Zero.
pose proof(YfP7 initial x hp _ bs tx _ old fresh M A Top Zero)as Sites.
assert(Eq:merge_fee=QdTu.priced_merge(Qb6R.union_allowance inner_limit)0)
 by(vm_cast_no_check(eq_refl merge_fee)).
rewrite Eq;exact(QdTu.priced_merge_work x _ 0(path_mapped _ _ _ _ M A)Sites Zero).
Qed.
End Merge.
Module Merged.
Import Base Classical string mlstring panLang panSem panProps Basic Ast HostMemory SourceSemantics QN QT Qdt.
Import QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod.
Import Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO QjV Qgi Qgl QmQ QrN.
Import Qqf QKW QJP QLF QD0 QGn QMc QKm QJV Q7g Qaca Q91.
Open Scope N_scope.
Import Qec Qk1 Qai Qcx Qcg QbJ QaIb.
Local Opaque inner_limit YgD evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YE8 YsH YhC.
Import QaUb QaUc QaRu QaUd Qayc QasG QaKs QaU Qax QcR Qch Qbk QJS QagJ.
Import Qau9 Qaf Qcg QbJ.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QaVL QcRq QAO Qat4 Qac QKU QbX Qdx QQ Merge.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Theorem withdrawal_merge_price:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)wb sys ->
forall st,reached wb sys merge_program st ->YbV st merge_program Merge.merge_fee).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _(YqP 2 _ Ydh)(YqP 2 _ Yf7)))).
intros input ctxt s0 k(D & Facts & Meter & Runs & _)sys Root.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock(k+2)s0)M B(YhK _(proj1 M)Sites))as(U & P).
destruct(YcH _ _ _ U P)as(U1 & P1).
assert(Seeds:Yb3(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_ & Facts) & _);destruct(Facts(N.le_0_l _))as((Seeds & _) & _).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs & _).
pose proof(You 2 _ _ _ _ Root)as R.
pose proof(YN _ _(proj1 M)_ _ R)as C.
intros st At;pose proof(You 2 _ _ _ _ At)as Path.
destruct wd_merge_cut as(Closed & Base & Bad & _).
destruct(Yft _ _ _ Closed _ _ _ _ C Base Bad Path)as(p & inc & Mark & Seen & After).
pose proof(Yc9 _ _ _ _ _ C Seen Mark)as E;destruct wd_prep_cut as(_ & _ & _ & Only);rewrite Only in E.
assert(p=withdrawal_merge)as -> by(destruct E as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
destruct(YhoQ inc _(YN _ _ C _ _ Seen)After)as(b & t & Build & Frame & Run & Same & Cl).
destruct(YauK b t(YN _ _(YN _ _ C _ _ Seen)_ _ Build)Run)
as(first & z & Visit & Entry & Loop & Tail & Keep & last & ret & T & F & Time).
assert(Tz:0+1+1<=clock z)by(pose proof(evaluate_clock _ _ _ _ T);unfold YhN in Cl;cbn[clock set_clock]in Cl;lia).
destruct(Yd4Y input ctxt s0(k+2) (0+1)_ _ _ _ _ D U1 P1 Seeds Txs R Seen Build Frame Visit Entry Loop Tz)
as(Empty & bs & pl & rows & n & bo & arr & tx & log & builder & Group).
assert(Sf:Yl st=Yl z)by exact(eq_trans Same(Keep Empty)).
apply(wd_merge_bound(set_clock k s0)st bs pl rows n bo arr tx log builder M(Yn _ _ _ _ _ _ Root At)).
- change(YaV(Yl st)bs pl rows n bo arr tx log builder);rewrite Sf;exact Group.
- change(Yo5(Yl st));rewrite Sf;exact Empty.
Qed.
End Facts.
End Merged.

Module Inc.
Import Base Classical words finite_map extra string mlstring panLang panSem panProps Ast Qdt QT QN.
Import QQ Qay QaH QdG Qb6 Qb3 Qoy QbP Qdn Qml QEW QaK3 Qaw Qb1t.
Import QbIK Qasr Q5z QbqB QLY QW6 Q4z QXA QkM QaM QU QaX QaI QaJz.
Import QbcR QpJ QzL QhO QM9 QJS QJ Qaa QvA QKW.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QLF Qaca QdfT QdVF Qdx Qag5 Qat4 QcoL Builder.
Section Cost.
Variable limit:N.
Definition bill:=Builder.builder_price limit Builder.wd_tail_cost.
Definition wd_inc_price:N:=6+bill+Merge.merge_fee.
Lemma wd_inc_checked:Yl0(Yagb bill Merge.merge_fee)0 YhC=Some wd_inc_price.
Proof.
change(Some(1+((1+bill)+(1+((1+Merge.merge_fee)+2))))=Some wd_inc_price).
f_equal;unfold wd_inc_price;lia.
Qed.
Theorem wd_inc_work {F} root(start:state 64 F):
YaGi root start Y2A(strlit "aw") limit ->
YaXz root start 0 ->Ybs1 root start 0 ->
(forall st,reached root start merge_program st ->YbV st merge_program Merge.merge_fee) ->
YCE(YPH root start)YhC wd_inc_price.
Proof.
intros Ac Out Inn Price.
pose proof(Builder.wd_builder limit root start Ac Out Inn)as B.
assert(C:YCE(YPH root start)merge_program Merge.merge_fee).
{ intros s r t k[At _]_;exact(Price s At r t k). }
refine(@QJ.YbcU F(YPH root start) (arena_check YR2)_(counted_loop_extra(Yagb bill Merge.merge_fee)0)_(wd_env _ _ _ B C)YhC _ _ wd_inc_checked).
- intros a st b u S Ms[R A]Step;split;[eapply reached_child;eassumption|exact(@Ybo0 F YR2 _ _ _ _ YaBI S Ms A Step)].
- apply YbK0;[|exact(f_equal snd incorporation_arena_checks)].
intros g b Safe extra L st res u j _ Ms Run Ok Work;exact(YbVS _ _ _ _ st j L(proj1 Ms)Work).
Qed.
End Cost.
End Inc.

Module Parts.
Import Base Classical words lemmas finite_map string mlstring asm panLang panSem panProps.
Import Ast Qi2 Qnj QQE QTk Qtx QDG Qqg QCR QDC QBd QwZ QCU QPT.
Import QuR Q5k Qlk QJ QQ QN QT Qaa Qdx.
Import QceQ QaKs QcoL QaGZ Qc1 Inc Qb6.
Import Qh4 QiJ Qts Qade Qay ListNotations.
Open Scope N_scope.
Local Opaque Yi evaluate guestAst wd_cost QIB.grow CopyPaid.walk CopyPaid.YkZ.
Local Opaque op_rows op_loops SignerFix.ws_fee.
Local Abbreviation credit_body := (Yh guestFn_create_ether).

Definition walk_rate : N := 10000000000000.
Definition loop_rate : N := 12000000000000.
Definition ws_row : YeT :=
  (strlit "ws_get_account_optional",([Qnj.top],SignerFix.ws_fee)).

Lemma ws_ok :
  QIB.grow walk_rate (op_rows wd_clear) op_loops 100%nat []
    (Yh guestFn_ws_get_account_optional) = Some SignerFix.ws_fee.
Proof. vm_cast_no_check (eq_refl (Some SignerFix.ws_fee)). Qed.

Lemma ws_paid {F} root (start:state 64 F) :
  List.Forall (Ycg root start) wd_clear ->
  Yfc walk_rate root start ws_row.
Proof.
  intros G ps p sh D s vs R M H _ _ _.
  change (FLOOKUP Yi (strlit "ws_get_account_optional")=Some(ps,(p,sh))) in D.
  rewrite Qb0O.ws_decl in D. injection D as _ <- _.
  exact (QIB.grow_ok walk_rate _ op_loops root start
    (op_rows_hold _ _ _ G) (op_loops_hold _ _) 100%nat _ [] _ s
    ws_ok R M H (Qnj.knows_none F s)).
Qed.

Lemma set_paid {F} root (start:state 64 F) :
  Yfc walk_rate root start SignerFix.htab_set_row.
Proof.
  intros ps p sh D s vs R M H _ _ _.
  change (FLOOKUP Yi (strlit "htab_set")=Some(ps,(p,sh))) in D.
  assert (B:option_map (fun d=>fst(snd d)) (FLOOKUP Yi (strlit "htab_set"))
            =Some(Yh guestFn_htab_set))
    by (vm_cast_no_check (eq_refl (Some(Yh guestFn_htab_set)))).
  rewrite D in B. injection B as ->.
  refine (Qts.YMS walk_rate s _ _ _ M H _).
  - vm_cast_no_check (eq_refl true).
  - intros r t k. exact (Qbyc.YbyW F s r t k M).
Qed.

Definition read_plan := List.map (fun f=>(strlit f,Qyk.tops f))
  ["record_pre_state_read";"get_pre_state_account_optional";
   "get_account_optional";"get_account"].

Definition read_rows := CopyPaid.YkZ walk_rate (op_rows wd_clear)
  op_loops 200%nat read_plan [ws_row;SignerFix.htab_set_row].

Lemma read_rows_ok {F} root (start:state 64 F) :
  List.Forall (Ycg root start) wd_clear ->
  List.Forall (Yfc walk_rate root start) read_rows.
Proof.
  intro G. unfold read_rows. apply CopyPaid.Yup.
  - exact (op_rows_hold _ _ _ G).
  - apply op_loops_hold.
  - constructor.
    + exact (ws_paid _ _ G).
    + constructor. apply set_paid. constructor.
Qed.
Local Opaque read_rows.

Local Abbreviation credit_quote :=
  (CopyPaid.walk walk_rate (op_rows wd_clear) op_loops read_rows
     200%nat [] credit_body).

Definition wd_credit_paid := Eval vm_compute in HeapPairing.value credit_quote.

Lemma credit_ok : credit_quote = Some wd_credit_paid.
Proof. vm_cast_no_check (eq_refl (Some wd_credit_paid)). Qed.
Local Opaque wd_credit_paid.

Lemma credit_paid {F} (s:state 64 F) :
  mapped s -> has_heap s -> QcAF.YbSq credit_body s ->
  Yga walk_rate s credit_body wd_credit_paid.
Proof.
  intros M H Clear.
  assert (G:List.Forall (Ycg credit_body s) wd_clear).
  { constructor.
    - refine (Qt9.YhB credit_body s "destroy_storage"
                (Yh guestFn_destroy_storage) 8000000000000 _ _).
      + vm_cast_no_check (eq_refl (Some(Yh guestFn_destroy_storage))).
      + intros u r t k At _. exact (Clear u At r t k).
    - exact (ReadFix.seed_ok credit_body s). }
  exact (CopyPaid.walk_ok walk_rate _ op_loops _ credit_body s
    (op_rows_hold _ _ _ G) (op_loops_hold _ _) (read_rows_ok _ _ G)
    200%nat _ [] _ s credit_ok (reached_root _ _) M H (Qnj.knows_none F s)).
Qed.

Definition iter_rows : list YeT :=
  [(strlit "create_ether",([Qnj.top;Qnj.top],wd_credit_paid))].

Local Abbreviation iter_quote :=
  (CopyPaid.walk walk_rate (op_rows ReadFix.seed) op_loops iter_rows
    200%nat [] withdrawal_iteration).

Definition wd_iter_rate := Eval vm_compute in HeapPairing.value iter_quote.

Lemma iter_ok : iter_quote = Some wd_iter_rate.
Proof. vm_cast_no_check (eq_refl (Some wd_iter_rate)). Qed.
Local Opaque wd_iter_rate.

Lemma iteration_paid {F} root (start:state 64 F) :
  Ych walk_rate root start credit_body wd_credit_paid ->
  Ych walk_rate root start withdrawal_iteration wd_iter_rate.
Proof.
  intro Credit.
  assert (G:List.Forall (Yfc walk_rate root start) iter_rows).
  { constructor; [|constructor].
    intros ps p sh D s vs R M H _ _ _.
    change (FLOOKUP Yi (strlit "create_ether")=Some(ps,(p,sh))) in D.
    assert (B:option_map (fun d=>fst(snd d)) (FLOOKUP Yi (strlit "create_ether"))
              =Some credit_body) by (vm_cast_no_check (eq_refl (Some credit_body))).
    rewrite D in B. injection B as ->. exact (Credit s R M H). }
  intros s R M H.
  exact (CopyPaid.walk_ok walk_rate _ op_loops _ root start
    (op_rows_hold _ _ _ (ReadFix.seed_ok root start)) (op_loops_hold _ _) G
    200%nat _ [] _ s iter_ok R M H (Qnj.knows_none F s)).
Qed.

Lemma fresh_ok : wd_cost [] Qc1.fresh_tx_call = Some 3706.
Proof. vm_cast_no_check (eq_refl (Some 3706)). Qed.

Definition inc_rate (n:N) f :=
  if decide (f=strlit "incorporate_tx_into_block") then Some n else None.

Definition wd_end_rate limit : N := Inc.wd_inc_price limit+4.

Lemma end_work {F} root (start:state 64 F) limit :
  Ycj root start (Yh guestFn_incorporate_tx_into_block) (Inc.wd_inc_price limit) ->
  Ycj root start wtail (wd_end_rate limit).
Proof.
  intro Pay.
  assert (C:Ykr root start (inc_rate (Inc.wd_inc_price limit))).
  { intros f ps p sh n D Q. unfold inc_rate in Q.
    destruct (decide _) as [->|]; [injection Q as <-|discriminate].
    rewrite Yezz in D. injection D as _ <- _. exact Pay. }
  refine (YSo _ _ (fun _ _=>None) _ C wtail _ _ _); [repeat split|].
  change (Some(1+((1+Inc.wd_inc_price limit)+2))=Some(wd_end_rate limit)).
  f_equal. unfold wd_end_rate. lia.
Qed.
End Parts.

Module LocalWork.
Import Base Classical words lemmas finite_map string mlstring asm panLang panSem panProps.
Import Ast SourceSemantics QN QT QQ QJ Qaa Qay Qh4 QiJ QaKs QaGZ QceQ Qb6G Parts.
Import ListNotations.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate QaH.source_work wd_credit_paid wd_iter_rate.
Local Abbreviation wb := (Yh guestFn_process_withdrawals).
Local Abbreviation lp := (While withdrawal_guard withdrawal_iteration).

Section Progress.
Variable F : Type.

Definition drops56 (p:prog 64) : Prop :=
  forall (s t:state 64 F) r, mapped s -> has_heap s ->
    evaluate(p,s)=(r,t) -> YdMg r -> room t+56<=room s.

Lemma normal_resume r : YdMg r -> resumes r=true.
Proof. destruct r as [[]|]; cbn; intros; try contradiction; reflexivity. Qed.

Lemma drops56_dec key sh e q : drops56 q -> drops56 (Dec key sh e q).
Proof.
  intros T s t r M H E G.
  destruct (Qa4S.YfMh _ _ _ _ _ _ _ E (normal_resume r G))
    as (v & u & B & Eq).
  unfold room. rewrite Eq. exact (T (set_var key v s) u r M H B G).
Qed.

Lemma drops56_bind key sh f args q (b:prog 64) :
  option_map (fun d=>fst(snd d)) (FLOOKUP Yi f)=Some b ->
  floor_ok b=true -> drops56 q -> drops56 (DecCall key sh f args q).
Proof.
  intros D Fl T s t r M H E G.
  destruct (bind_inv _ _ _ _ _ _ _ _ E G)
    as (p & ls & rt & v & z & y & En & B & Q & Eq & _).
  pose proof (Ydkj s _ _ p ls rt b M En D) as ->.
  assert (Me:mapped (set_locals ls (dec_clock s))) by exact M.
  destruct (Yip b (set_locals ls (dec_clock s)) z _ Fl Me H B eq_refl)
    as [Le Hz].
  rewrite (Yc61 y t Eq).
  exact (N.le_trans _ _ _
    (T (set_var key v (set_locals (locals s) z)) y r (YP _ _ _ _ B Me) Hz Q G)
    Le).
Qed.

Lemma drops56_seq p q :
  Qdf.ordinary_with_bytes p=true -> floor_ok p=true -> floor_ok q=true ->
  (forall s t:state 64 F, mapped s -> has_heap s ->
     evaluate(p,s)=(None,t) -> room t+56<=room s) ->
  drops56 (Seq p q).
Proof.
  intros Ord Fp Fq Spend s t r M H E G.
  destruct (YdWr _ _ _ _ _ E) as [(u & P & Q)|(P & Ne)].
  - pose proof (Spend s u M H P) as A.
    pose proof (proj2 (Yip p s u _ Fp M H P eq_refl)) as Hu.
    pose proof (proj1 (Yip q u t r Fq (YP _ _ _ _ P M) Hu Q
                         (normal_resume r G))) as L. lia.
  - pose proof (Qdf.YfQ p Ord s t r P) as Bad.
    destruct r as [z|]; [|exfalso; exact (Ne eq_refl)].
    destruct z; cbn [YdMg Qf2.Yaw8] in G,Bad; contradiction.
Qed.

Lemma credit_drop : drops56 (Yh guestFn_create_ether).
Proof.
  refine (drops56_bind _ _ _ _ _ (Yh guestFn_get_account) _ _ _).
  - vm_cast_no_check (eq_refl (Some(Yh guestFn_get_account))).
  - vm_cast_no_check (eq_refl true).
  - apply drops56_seq.
    + vm_cast_no_check (eq_refl true).
    + vm_cast_no_check (eq_refl true).
    + vm_cast_no_check (eq_refl true).
    + intros s t M H E. refine (CopyPaid.copy_room s t _ _ M H E).
      vm_cast_no_check (eq_refl true).
Qed.

Lemma iteration_drop : drops56 withdrawal_iteration.
Proof.
  apply drops56_dec. apply drops56_dec.
  refine (drops56_bind _ _ _ _ _ (Yh guestFn_u256_mul) _ _ _).
  - vm_cast_no_check (eq_refl (Some(Yh guestFn_u256_mul))).
  - vm_cast_no_check (eq_refl true).
  - apply drops56_seq.
    + vm_cast_no_check (eq_refl true).
    + vm_cast_no_check (eq_refl true).
    + vm_cast_no_check (eq_refl true).
    + intros s t M H E.
      destruct (Yefy _ _ _ _ _ E Logic.I)
        as (_ & p & ls & rt & v & z & En & B & Eq).
      pose proof (Ydkj s _ _ p ls rt (Yh guestFn_create_ether) M En
        ltac:(vm_cast_no_check (eq_refl (Some(Yh guestFn_create_ether))))) as ->.
      rewrite (Yc61 z t Eq).
      exact (credit_drop (set_locals ls (dec_clock s)) z _ M H B Logic.I).
Qed.
End Progress.

Lemma balance (a b c x y j f base:N) :
  a+b<=c -> y<=x -> j+a*y<=f+a*x -> f<=base+b*(x-y) ->
  j+c*y<=base+c*x.
Proof.
  intros Cheap Le Paid Extra.
  pose proof (N.mul_le_mono_r _ _ (x-y) Cheap) as L.
  rewrite N.mul_add_distr_r in L.
  replace (a*x) with (a*y+a*(x-y)) in Paid
    by (rewrite <-N.mul_add_distr_l; f_equal; lia).
  replace (c*x) with (c*y+c*(x-y))
    by (rewrite <-N.mul_add_distr_l; f_equal; lia).
  lia.
Qed.

Lemma fund_round (a c g p k x y:N) :
  a<=c -> g+p<=(c-a)*56 -> y+56<=x -> k+a*y<=p+a*x ->
  g+k+c*y+0<=0+c*x.
Proof.
  intros Low Fits Drop Pay. rewrite N.add_0_r.
  refine (balance a (c-a) c x y (g+k) (g+p) 0 _ _ _ _).
  - lia.
  - lia.
  - lia.
  - rewrite N.add_0_l. eapply N.le_trans; [exact Fits|].
    apply N.mul_le_mono_l. lia.
Qed.

Definition loop_price := wd_iter_rate+YI lp+0.

Lemma loop_paid {F} root (start:state 64 F) :
  Ych walk_rate root start withdrawal_iteration wd_iter_rate ->
  Ych loop_rate root start lp loop_price.
Proof.
  intro Pay.
  assert (Low:walk_rate<=loop_rate)
    by (apply N.leb_le; vm_cast_no_check (eq_refl true)).
  assert (Fits:YI lp+wd_iter_rate<=(loop_rate-walk_rate)*56)
    by (apply N.leb_le; vm_cast_no_check (eq_refl true)).
  assert (High:Ych loop_rate root start withdrawal_iteration wd_iter_rate).
  { intros x At M H.
    refine (Q5l.YPG walk_rate loop_rate x _ _ Low _ M H (Pay x At M H)).
    vm_cast_no_check (eq_refl true). }
  intros s At M H.
  refine (Qcoy.paid_potential loop_rate root start withdrawal_guard
    withdrawal_iteration (fun _ v=>v=0) wd_iter_rate _ High _
    (0+loop_rate*room s) s 0 (N.le_refl _) At M H eq_refl).
  - apply N.ltb_lt. vm_cast_no_check (eq_refl true).
  - intros x V v r u k Site Mx Hx E0 G Nz Tick E Again W.
    change (V=0) in E0. subst V. exists 0. split; [reflexivity|].
    assert (Here:reached root start withdrawal_iteration (dec_clock x)).
    { exact (reached_child _ _ _ _ _ _ Site
               (while_body_run _ _ _ _ G Nz ltac:(lia))). }
    pose proof (iteration_drop F (dec_clock x) u r Mx Hx E
      ltac:(destruct Again as [->| ->]; exact Logic.I)) as Drop.
    change (room u+56<=room x) in Drop.
    pose proof (proj1 (Pay (dec_clock x) Here Mx Hx r u k E
      ltac:(destruct Again as [->| ->]; discriminate) W)) as Bound.
    assert (Good:resumes r=true) by (destruct Again as [->| ->]; reflexivity).
    unfold owed in Bound. rewrite Good in Bound.
    change (room (dec_clock x)) with (room x) in Bound.
    exact (fund_round _ _ _ _ _ _ _ Low Fits Drop Bound).
Qed.

Definition withdrawal_cost (limit:N) (_:bool) : N :=
  1+(3706+(5+(5+(2+(1+(loop_price+Parts.wd_end_rate limit)))))).

Lemma wd_local_work {F} root (start:state 64 F) limit wide :
  Ych walk_rate root start (Yh guestFn_create_ether) wd_credit_paid ->
  Ycj root start (Yh guestFn_incorporate_tx_into_block) (Inc.wd_inc_price limit) ->
  Ych loop_rate root start wb (withdrawal_cost limit wide).
Proof.
  intros Credit Tail. rewrite wb_shape. unfold withdrawal_cost.
  apply paid_seq.
  - apply YFS.
    + vm_cast_no_check (eq_refl true).
    + exact (wd_cost_sound root start [] _ _ (List.Forall_nil _) fresh_ok).
  - destruct wrest_shape as (e1 & e2 & Sh & -> & ->). rewrite Sh.
    apply paid_dec. apply paid_dec. apply paid_dec. apply paid_seq.
    + exact (loop_paid _ _ (iteration_paid _ _ Credit)).
    + apply YFS.
      * vm_cast_no_check (eq_refl true).
      * exact (end_work root start limit Tail).
Qed.
End LocalWork.

Module Debit.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdt QT QN QQ QaH QJ Qaa Qaf Qax Qao Qch Qbk QG Qam QbJ Qcg QkM QiW QpJ QhO QJS QagJ QAc QU QcR QaU Qac.
Import QasG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaUa QiJ Qh4.
Import Lia.
Import Qab QeS QnC QaS Qae QbBx QbkB QD0.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Theorem room_after {F} p0 (s z t:state 64 F)r:
floor_ok p0=true ->absent p0=false ->mapped s ->reached wb s p0 z ->evaluate(wb,s)=(r,t) ->
resumes r=true ->room t<=room z.
Proof.
intros Floor NotAbsent M R E Good.
assert(Hz:has_heap z \/ room t<=room z).
{ pose proof(room_cap t)as L;unfold room,YwO;change(w2n Yy)with 2952790016.
destruct(FLOOKUP(globals z)(strlit "heap_ptr"))as[[[hp]| |]|]eqn:X;try(right;exact L).
destruct(w2n hp<=?2952790016)eqn:U;[|right;exact L].
left;exists 0,hp;split;[exact X|split;[apply N.le_0_l|apply N.leb_le in U;exact U]]. }
destruct Hz as[Hz|Hz];[|exact Hz].
assert(P:forall p u,reached wb s p u ->absent p=false ->follows_scan p=true /\finishes(room t)p u).
{ intros p u At;induction At as[|a x b y Seen IH Run];intro Bad.
- split;[vm_cast_no_check(eq_refl true)|exists r,t;split;[exact E|split;[exact Good|intros _;apply N.le_refl]]].
- assert(N:absent a=false).
{ destruct(absent a)eqn:X;[|reflexivity].
pose proof(YDk tail_mark YwL(proj1 tail_scope)a x b y(YN _ _(proj1 M)_ _ Seen)Run X)as Y.
unfold absent in Bad;congruence. }
destruct(IH N)as[H J];exact(Yhet _ _ _ _ _(path_mapped _ _ _ _ M Seen)Run Bad H J). }
destruct(P _ _ R NotAbsent)as[_(a & w & Ev & G & K)].

destruct(Yip _ _ _ _ Floor (path_mapped _ _ _ _ M R)Hz Ev G)as[L Hw].
exact(N.le_trans _ _ _(K Hw)L).
Qed.
End Debit.
Import words finite_map Base Classical string mlstring panLang panSem panProps Basic Ast HostMemory SourceSemantics QN.
Import QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ.
Import QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO QjV Qgi Qgl.
Import QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV Q7g Qaca Q91.
Open Scope N_scope.
Import Qec Qk1 Qai Qcx Qcg QbJ QaIb.
Local Opaque inner_limit YgD evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YE8 YsH YhC.
Import QaUb QaUc QaRu QaUd Qayc QasG QaKs QaU Qax QcR Qch Qbk QJS QagJ.
Import Qau9 Qaf Qcg QbJ.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QaVL QcRq QAO Qat4 Qac QKU QbX Qdx QQ QaYl QaXo QceQ QaXq QaTs.
Import QaSa Qaud QVy Qb7 Qg6 Qab Qa3 QrZ QaGZ Qba Qao.
Import QdfX Qczl QdfY QcnT QcoL Qco7 QaTs Qb7 Qbmk Qba Qah Qc8 QbVS Qdm.
Import Qb2 QDf Qaud QaKs Qh4 QiJ QnC Qae QeS QaS QhM QkJ.
Definition builder_rate : N := 2400000000000.
Definition byte_rate : N := Parts.loop_rate+builder_rate.

Definition wd_heap_cost (wide:bool) : N := Eval vm_compute in
  LocalWork.withdrawal_cost 0 wide.

Definition step_cost :=
  Qay.YI (While QhO.outer_guard QhO.Ydw)+QdfT.account_row_price.

Local Opaque QdfT.account_row_price Builder.wd_tail_cost LocalWork.loop_price Merge.merge_fee.
Local Opaque Parts.loop_rate wd_heap_cost.

Local Example wd_bounds :
  Parts.wd_credit_paid<=40000000000000 /\
  wd_heap_cost true<=300000000000000 /\
  wd_heap_cost false<=300000000000000 /\
  byte_rate<=RateFix.C_new.
Proof. repeat apply conj; apply N.leb_le; vm_cast_no_check (eq_refl true). Qed.

Lemma zero_bound wide : LocalWork.withdrawal_cost 0 wide<=wd_heap_cost wide.
Proof. destruct wide; apply N.leb_le; vm_cast_no_check (eq_refl true). Qed.

Lemma scaled wide n : LocalWork.withdrawal_cost n wide =
  LocalWork.withdrawal_cost 0 wide+step_cost*n.
Proof.
  unfold LocalWork.withdrawal_cost,Parts.wd_end_rate,Inc.wd_inc_price,Inc.bill,
    Builder.builder_price,Builder.account_region_price,QJS.YbLh,step_cost.
  rewrite N.mul_0_r. lia.
Qed.

Lemma fits wide d :
  LocalWork.withdrawal_cost (d/128) wide<=wd_heap_cost wide+builder_rate*d.
Proof.
  rewrite scaled. apply N.add_le_mono; [exact (zero_bound wide)|].
  assert (Unit:step_cost<=builder_rate*128)
    by (apply N.leb_le; vm_cast_no_check (eq_refl true)).
  refine (N.le_trans _ _ _ (N.mul_le_mono_r _ _ (d/128) Unit) _).
  rewrite <-N.mul_assoc. apply N.mul_le_mono_l. apply N.mul_div_le. lia.
Qed.
Local Opaque LocalWork.withdrawal_cost.

Lemma settle_wd {F} (sys:state 64 F) wide C :
  byte_rate<=C -> mapped sys -> has_heap sys ->
  (forall d, (forall inc, reached wb (YhN 2 sys) Ybk inc ->
                  room sys<=room inc+d) ->
    Yga Parts.loop_rate sys wb (LocalWork.withdrawal_cost (d/128) wide)) ->
  Yga C sys wb (wd_heap_cost wide).
Proof.
  intros Cheap Ms H Bill r t j E Nt W.
  set (y:=if resumes r then room t else 0).
  assert (Le:y<=room sys).
  { unfold y. destruct (resumes r) eqn:Good; [|apply N.le_0_l].
    exact (proj1 (Yip wb sys t r ltac:(vm_cast_no_check (eq_refl true))
                    Ms H E Good)). }
  assert (D:forall inc, reached wb (YhN 2 sys) Ybk inc ->
                 room sys<=room inc+(room sys-y)).
  { intros inc R. unfold y. destruct (resumes r) eqn:Good; [|lia].
    pose proof (Debit.room_after Ybk (YhN 2 sys) inc (YhN 2 t) r
      ltac:(vm_cast_no_check (eq_refl true)) eq_refl Ms R
      (YaXf 2 _ _ _ _ E Nt) Good) as L.
    change (room t<=room inc) in L. lia. }
  destruct (Bill _ D r t j E Nt W) as [B T]. split; [|exact T].
  assert (O:forall c, owed c r t=c*y).
  { intro c. unfold owed,y. destruct (resumes r); [reflexivity|].
    rewrite N.mul_0_r. reflexivity. }
  rewrite O in B |- *.
  exact (LocalWork.balance Parts.loop_rate builder_rate C (room sys) y j
    _ (wd_heap_cost wide) Cheap Le B (fits wide (room sys-y))).
Qed.

Theorem wd_heap_phase C (wide:bool) : byte_rate<=C ->
  covered_starts (fun _ _ s0 k=>(wide=false -> Ycbd (set_clock k s0)) ->
    Ych C QG.entry_call (set_clock k s0) wb (wd_heap_cost wide)).
Proof.
  intro Cheap.
  refine (Yb9 _ _ _ (YaI _ _
    (YaI _ _ (YaI _ _ Yh1 Ydh) (YaI _ _ (YqP 2 _ Ydh) (YqP 2 _ Yf7)))
    (YaI _ _ (YaI _ _ (Yd5u Ydh Yf7) (Accounts.bounded_accounts Ydh Yf7))
      (Merged.withdrawal_merge_price Ydh Yf7)))).
  intros input ctxt s0 k
    (((D & Un) & Facts & Meter & Runs & _) & (Counts & Accounts) & Merge)
    _ sys Root Ms Hsys.
  unfold start_setup in D. unfold Ygu in Facts. cbv zeta in Facts.
  destruct Facts as (M & Sites & _).
  pose proof (Yad _ _ _ D) as B.
  destruct (YhG (set_clock (k+2) s0) M B (YhK _ (proj1 M) Sites))
    as (U & P).
  destruct (YcH _ _ _ U P) as (U1 & P1).
  assert (Seeds:Yb3 (set_clock (k+2) s0) (0+1)).
  { destruct (proj2 Meter 0 U1 P1) as ((_ & Facts) & _).
    destruct (Facts (N.le_0_l _)) as ((Seeds & _) & _).
    intros h G. exact (Seeds h ltac:(lia)). }
  destruct (Runs 0 (N.le_0_l _) U1 P1) as (Txs & _).
  pose proof (You 2 _ _ _ _ Root) as R.
  pose proof (YN _ _ (proj1 M) _ _ R) as Code.
  destruct (YcdJ input ctxt s0 (k+2) (0+1) _ D U1 P1 Seeds Txs R
    (N.le_add_l _ _)) as (bo & arr & pl & rows & n & bs & cell & Pl & Prior & Link).
  unfold Ygu in Un. cbv zeta in Un. destruct Un as (M0 & Sites0 & _).
  destruct (YhG (set_clock k s0) M0 B (YhK _ (proj1 M0) Sites0)) as (U0 & P0).

  assert (Credit:Ych Parts.walk_rate wb sys (Yh guestFn_create_ether)
                   Parts.wd_credit_paid).
  { destruct withdraw_once as (Once & Lex & Mark & Shape).
    destruct (Ya2r _ sys _ _ _ Once Lex Mark (proj1 M0) Root)
      as (bb & caller & args & ls & rt & Rb & At & Site & Enter & Eq).
    rewrite Shape in At,Site.
    assert (Rs:reached QG.entry_call (set_clock k s0) YiW caller)
      by exact (Yn _ _ _ _ _ _ Rb (Yac _ _ _ _ At)).
    assert (Body:reached YiW caller wb sys).
    { rewrite Eq. unfold YJ in Site. cbn in Site. destruct Site as (_ & <-).
      eapply reached_child; [apply reached_root|econstructor; exact Enter]. }
    assert (Frame:Yl sys=Yl caller) by (rewrite Eq; reflexivity).
    assert (Ms2:mapped (YhN 2 sys)) by exact (path_mapped _ _ _ _ M R).
    assert (Back:Yl caller=Yl (YhN 2 sys)) by exact (eq_sym Frame).
    intros st Path Mt Ht.
    destruct (Yfiu sys st Code Path) as (en & locals & ret & L & Ent & ->).
    pose proof (QdVH.wd_local_credit input ctxt s0 k caller bo arr pl rows
      n bs cell en sys D U0 P0 Rs Body Frame Pl
      (YyQ _ _ _ _ _ _ _ _ _ Ms2 Back Prior)
      (YmT _ _ _ Back Link) L locals ret Ent) as Storage.
    exact (Parts.credit_paid _ Mt Ht Storage). }

  refine (settle_wd sys wide C Cheap Ms Hsys _). intros d Delta.
  destruct (Counts sys Root) as (Out & Inn).
  pose proof (Inc.wd_inc_work (d/128) wb sys (Accounts sys Root d Delta)
                Out Inn (Merge sys Root)) as Inc.
  assert (Budget:Ycj wb sys (Yh guestFn_incorporate_tx_into_block)
                  (Inc.wd_inc_price (d/128))).
  { intros x rr tt jj At H.
    exact (Inc x rr tt jj (conj At (Yb3F (set_clock k s0) x 0 M0 B U0 P0
             (Yn _ _ _ _ _ _ Root At) (N.le_0_l _))) H). }
  exact (LocalWork.wd_local_work wb sys (d/128) wide Credit Budget
           sys (reached_root _ _) Ms Hsys).
Qed.
Theorem wd_paid C:byte_rate<=C ->YGj C wb(wd_heap_cost true).
Proof.
intros B;refine(Yb9 _ _ _(wd_heap_phase C true B)).
intros input ctxt s0 k Pay;apply Pay;discriminate.
Qed.

(* Withdrawals have a paid arm beside the system and request calls.
   The ordinary environment and the original two room bounds stay intact. *)
Module PoolWave3.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp QaBN Qo9 Qut Qaq2 Qb6 Qaxk Qdn QaNb.
Import Qb0 Qxn Qu1 QJ QUn QBx Qpc QtV Qfb QhZ QjV Qgi Qgl QmQ QrN Qqf.
Import QaUU QJ9 QLz Qbmq QaUV QqD Qa7G QLa QLl Qml.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
Import Qaj Qbon QzL QG QaU QaD3 QaUe Qa84 Qa7O QbFe.
 
Import Qbvz Qh4 Qb0 Qb2 Qdm QmQ Qb7H QbkB.

Definition request_name:=strlit "process_general_purpose_requests".
Definition request_program:=Yh guestFn_process_general_purpose_requests.
Definition system_name:=strlit "process_unchecked_system_transaction".
Definition ordinary c:=region_quote bloom_marks silent(known_env c).
Definition wd_name:=strlit "process_withdrawals".
Section Fees.
Variable wd_fee:N.
Definition item c a d(p:prog 64):=match p with
| panLang.Call(Some(None,None))f _=>if bool_decide(f=system_name)then Some(YI p+(a+0))else if bool_decide(f=request_name)then Some(YI p+(d+0))else if bool_decide(f=wd_name)then Some(YI p+(wd_fee+0))else ordinary c p
| _=>ordinary c p end.

Section Tail.
Variable last_price:N.
Fixpoint pool(c:mlstring->N)(a b d:N)(fuel:nat)(p:prog 64):option N:=
match fuel,p with
| O,_=>Some last_price
| Datatypes.S j,Seq(While _ _)q=>Ylp 1(Yto(Some b)(pool c a b d j q))
| Datatypes.S j,Seq l q=>Ylp 1(Yto(item c a d l)(pool c a b d j q))
| Datatypes.S j,Dec _ _ _ q=>Ylp(YI p)(pool c a b d j q)
| _,_=>None end.
Section Block.
Variable start:state 64 HostMemory.HostMemory.
Variables(c:mlstring->N)(C a b d:N).
Hypothesis M:mapped start.
Hypothesis Bloom:Ycj QG.entry_call start YyD bloom_call_price.
Hypothesis Calls:Yafd QG.entry_call start c.
Hypothesis Sys:Ych C QG.entry_call start Ysy a.
Hypothesis Req:Ych C QG.entry_call start request_program d.
Hypothesis Wd:Ych C QG.entry_call start(Yh guestFn_process_withdrawals)wd_fee.
Hypothesis Tx:Ych C QG.entry_call start YeU b.
Definition enough p v:=forall n,v=Some n ->Ych C QG.entry_call start p n.
Lemma ordinary_ok p:floor_ok p=true ->enough p(ordinary c p).
Proof.
intros Fl n Q;apply YFS;[exact Fl|exact(YgGA start c M Bloom Calls p n Q)].
Qed.
Lemma item_ok p:floor_ok p=true ->enough p(item c a d p).
Proof.
intros Fl;destruct p;try exact(ordinary_ok _ Fl).
destruct o as[[dst h]|];try exact(ordinary_ok _ Fl).
destruct dst;try exact(ordinary_ok _ Fl);destruct h;try exact(ordinary_ok _ Fl).
cbn[item];destruct(bool_decide(m=system_name))eqn:D.
2:{ destruct(bool_decide(m=request_name))eqn:R.
2:{ destruct(bool_decide(m=wd_name))eqn:W;[|exact(ordinary_ok _ Fl)].
apply bool_decide_spec in W;subst;intros n[= <-].
apply paid_call.
- intros ps p sh Decl.
assert(E:FLOOKUP Yi wd_name=Some([(strlit "pl",One)],(Yh guestFn_process_withdrawals,One)))by(lazymatch goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end).
rewrite E in Decl;injection Decl as _ <- _;exact Wd.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate. }
apply bool_decide_spec in R;subst;intros n[= <-].
apply paid_call.
- intros ps p sh Decl.
assert(E:FLOOKUP Yi request_name=Some([], (request_program,One)))by(lazymatch goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end).
rewrite E in Decl;injection Decl as _ <- _;exact Req.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate. }
apply bool_decide_spec in D;subst;intros n[= <-].
apply paid_call.
- intros ps p sh Decl.
assert(E:FLOOKUP Yi system_name=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(Ysy,One)))by(lazymatch goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end).
rewrite E in Decl;injection Decl as _ <- _;exact Sys.
- unfold floor_ok in Fl;apply Bool.andb_true_iff in Fl as[F _];apply Bool.andb_true_iff in F;exact(proj2 F).
- intros;discriminate.
Qed.
Definition terminal p v:=forall n,v=Some n ->Qco6.finish_paid C QG.entry_call start p n.
Hypothesis Done:Qco6.finish_paid C QG.entry_call start QbVO.YO8 last_price.
Lemma seq_ok l q x y:enough l x ->terminal q y ->terminal(Seq l q)(Ylp 1(Yto x y)).
Proof.
intros L R n;destruct x as[i|],y as[j|];try discriminate;intros[= <-];exact(Qco6.paid_seq C QG.entry_call start l q i j(L i eq_refl)(R j eq_refl)).
Qed.
Lemma pool_seq l q j:(match l with While _ _=>false|_=>true end)=true ->floor_ok l=true ->terminal q(pool c a b d j q)->terminal(Seq l q)(pool c a b d(Datatypes.S j) (Seq l q)).
Proof. intros K F Q;pose proof(seq_ok _ _ _ _(item_ok _ F)Q)as B;destruct l;try discriminate;exact B. Qed.
Lemma pool_dec k sh e q j:terminal q(pool c a b d j q)->terminal(Dec k sh e q)(pool c a b d(Datatypes.S j) (Dec k sh e q)).
Proof.
intros Q n;cbn[pool];destruct(pool c a b d j q)as[x|]eqn:E;try discriminate;intros[= <-];exact(Qco6.paid_dec C QG.entry_call start k sh e q x(Q x eq_refl)).
Qed.
Lemma pool_loop q j:terminal q(pool c a b d j q) ->terminal(Seq YeU q)(pool c a b d(Datatypes.S j) (Seq YeU q)).
Proof. intro Q;refine(seq_ok YeU q(Some b)_ _ Q);intros n[= <-];exact Tx. Qed.
Lemma YiBt:terminal QbVO.YO8(pool c a b d O QbVO.YO8).
Proof. intros n E;change(Some last_price=Some n)in E;injection E as <-;exact Done. Qed.
Local Opaque pool terminal.
Theorem pool_ok:terminal YaW(pool c a b d 15%nat YaW).
Proof.
apply pool_seq;[reflexivity|lazymatch goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end|].
apply pool_dec.
apply pool_seq;[reflexivity|lazymatch goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end|].
apply pool_seq;[reflexivity|lazymatch goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end|].
apply pool_seq;[reflexivity|lazymatch goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end|].
apply pool_seq;[reflexivity|lazymatch goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end|].
apply pool_seq;[reflexivity|lazymatch goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end|].
apply pool_dec.
apply pool_dec.
apply pool_loop.
apply pool_seq;[reflexivity|lazymatch goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end|].
apply pool_seq;[reflexivity|lazymatch goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end|].
apply pool_seq;[reflexivity|lazymatch goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end|].
apply pool_seq;[reflexivity|lazymatch goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end|].
apply pool_seq;[reflexivity|lazymatch goal with |- _ = ?rhs=>vm_cast_no_check(eq_refl rhs)end|].
exact YiBt.
Qed.
End Block.
End Tail.
End Fees.
Import Q6j QI5 QUG Qn2 QqZ Qr6 QsT QuY Qnw QQa Q9u QT6 QSx Qig.
Import Qaq0 QapP QTP Qaq1 QarA Qaqb QVe QamB QalA QMR Lia QagS QG8 Q1A.
Import Qafb QtG Qaiu QaoH QNC QRA QXx Qvq QfG Q1y Qzn QDN Qat2 QSa.
Import Qago Qaiv QabD Qari Q6J QabR Qahy QKB QCn Qtb Qt8 QxB QxS Qako.
Import QLL QKP QRw QaKV QaIx QaKW Qasp Qafo Qab9 QaMv QaL8 QaOl Qad9 Qajl.
Import Qawf QaL7 Qahz QaBL QaOm QaL9 QaOo QavF QaM9 Qaz9 Q7Y QjQ QGn panLang.
Import ffi string mlstring Base extra GasLimit Submission Relations panSem lemmas asm finite_map alist panProps.
Import words alignment option ZArith Classical SourceAllocation Ast Challenge NatE Observations SourceSemantics SubmissionModel pan_commonProps HostMemory.
Import Classical_Prop list rich_list FunctionalExtensionality PropExtensionality List QCA Qbo QaL Qc4 QG QN QJ Qaf.
Import Qcq QaO Qar Qas Qac QU Qae Qtm Qa2 ProtectedGlobal Qau Q3U QT QQL.
Import Q3L QaM Qat QA9 Q3K Quu Ql7 QcR Qbu QVq QMX Qbe Qa3 Qei.
Import QbD Qc2 QgF Qa8 Qah Qb2 Qiu QbK Qdv Qd5 QaLb QdR Qa4 QfT.
Import Qd8 Qct QeZ QcG Qde Qa0 Qfa Qbz QbO Qef QcN Qgy QeB Qcw.
Import Q49 QbN Q0w QaPq QnV Qbw QaH Qay Qa5 QaRZ Qax QaZ Qxb Qbk.
Import QZZ QEY Qgi Qgl QhM QkJ Qazw QayF QdC QcB QaBs QbkA QaU QvI.
Import QzC QaP Qh4 QnC QaT8 QmQ Qa83 Qam Qb0 Qb6 QbES QbL2 QRM QbQS.
Import QbBx QiJ Qb6X Qbvl QKE Qcfc Qcfd QbVP Qcfg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QzL Qbvz Qb6F Qa7O QbFe Qb2 QbkB QiJ QmQ Qgl QhM QkJ Qxn.
Import QcSg Qh4 Classical_Prop QBx Qb1c QbVS Qdg8 Qgi QnC.
Local Opaque pool TightEnd.end_allowance.

Section Budget.
Variable R:N.
Definition carry p n:=covered_starts(fun _ _ s0 k=>
Yafd QG.entry_call(set_clock k s0)(Y0L p) ->
Qco6.finish_paid R QG.entry_call(set_clock k s0)YaW n).
Lemma settle rate cap b n x j:
R<=rate -> b+(rate-R)*cap<=n -> x<=cap ->j<=b+rate*x ->j<=n+R*x.
Proof.
intros L B X J;pose proof(N.mul_le_mono_l _ _ (rate-R) X).
replace rate with ((rate-R)+R) in J by lia.
rewrite N.mul_add_distr_r in J;lia.
Qed.
Theorem pooled(p:prices)rate a b short_b d k large spent:
byte_rate<=rate -> TightEnd.end_rate_floor<=rate -> YGj rate Ysy a -> YGj rate YeU b ->
covered_starts(fun _ _ s0 k=> ~QbVS.Ycbd(set_clock k s0) ->Ych rate QG.entry_call(set_clock k s0)YeU short_b) -> YGj rate request_program d ->
pool(wd_heap_cost true)(TightEnd.end_allowance(Y0L p)) (Y0L p)a short_b d 15%nat YaW=Some large ->
pool(wd_heap_cost false)(TightEnd.end_allowance(Y0L p)) (Y0L p)a b d 15%nat YaW=Some k ->
R<=rate -> k+(rate-R)*234880305<=spent ->
large+(rate-R)*203641025<=spent ->
1000<=spent ->
carry p spent.
Proof.
intros Cheap Big S T T2 Req Full Price Shared SmallCap Lower Gap.
refine(Yb9 _ _ _(YaI _ _(YaI _ _ Yh1(YaI _ _ Ydh(YaI _ _(wd_heap_phase rate false Cheap)(wd_paid rate Cheap))))
(YaI _ _(QdX8.covered_bloom_call_late 17 ltac:(lia)(Qb6F.YcMI Ydh Yf7))
(YaI _ _(TightEnd.covered_finish rate Big)(YaI _ _ S(YaI _ _ T(YaI _ _ T2 Req))))))).
intros input ctxt s0 r((D & Facts & Wd & FullWd) & CheapBloom & Finish & System & Rows & Few & Request)Calls.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
assert(Bloom:Ycj QG.entry_call(set_clock r s0)YyD bloom_call_price).
{ intros a0 z v j At Map E Nt W;refine(N.le_trans _ _ _(CheapBloom a0 z v j At Map E Nt W)_);apply N.leb_le;vm_cast_no_check(eq_refl true). }
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock r s0)M B(YhK _(proj1 M)Sites))as(U & P).
intros u At Mu H z v j E Nt W.
rename Rows into Loop.
pose proof(Finish (Y0L p) Calls)as Done.
destruct(classic(exists sys,reached QG.entry_call(set_clock r s0)Ysy sys))as[(sys & Reach)|Absent].
2:{ rewrite YiNn in At,E,W.
pose proof(QdYa.Ylla _ _ _ _ _ _ _ _ QaDZ.YcEB Absent u z v j At Mu E Nt W)as X.
refine(N.le_trans _ _ _ X(N.le_trans _ _ _ _ (N.le_trans _ _ _ Gap (N.le_add_r _ _))));apply N.leb_le;vm_cast_no_check(eq_refl true). }
destruct(QbVS.journal_floor input ctxt s0 r sys 0 D Reach(N.le_0_l _)U P u At)as((hp & Ph & Low & High)&Size).
assert(Reduced:room u<=234880305).
{ rewrite(YD9 u hp Ph High);change(w2n Yy)with 2952790016;lia. }
destruct(classic(QbVS.Ycbd(set_clock r s0)))as[Small|NotSmall].
2:{ destruct Size as[Bad|(hh & Hh & Lh & Th)];[contradiction|].
assert(Red:room u<=203641025).
{ rewrite(YD9 u hh Hh Th);change(w2n Yy)with 2952790016;lia. }
pose proof(pool_ok(wd_heap_cost true)(TightEnd.end_allowance(Y0L p)) (set_clock r s0) (Y0L p)rate a short_b d M Bloom Calls System Request FullWd (Few NotSmall)Done large Full u At Mu H z v j E Nt W)as X.
exact(settle _ _ _ _ _ _ Shared Lower Red X). }
pose proof(pool_ok(wd_heap_cost false)(TightEnd.end_allowance(Y0L p)) (set_clock r s0) (Y0L p)rate a b d M Bloom Calls System Request (Wd(fun _=>Small)) Loop Done k Price)as Run.
pose proof(Run u At Mu H z v j E Nt W)as X.
exact(settle _ _ _ _ _ _ Shared SmallCap Reduced X).
Qed.
End Budget.
End PoolWave3.
End WithdrawalsHeapFix.
