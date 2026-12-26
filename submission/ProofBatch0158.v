From Candidate Require Import ProofBatch0126 ProofBatch0127 ProofBatch0125 ProofBatch0102 ProofBatch0084 ProofBatch0096 ProofBatch0099 ProofBatch0093 ProofBatch0095 ProofBatch0079 ProofBatch0103 ProofBatch0053 ProofBatch0000 ProofBatch0088 ProofBatch0120 ProofBatch0034 ProofBatch0016 ProofBatch0001 ProofBatch0062 ProofBatch0045 ProofBatch0080 ProofBatch0023 ProofBatch0042 ProofBatch0014 ProofBatch0065 ProofBatch0005 ProofBatch0124 ProofBatch0091 ProofBatch0015 ProofBatch0043 ProofBatch0047 ProofBatch0018 ProofBatch0046 ProofBatch0056 ProofBatch0044 ProofBatch0048 ProofBatch0073 ProofBatch0026 ProofBatch0060 ProofBatch0061 ProofBatch0064 ProofBatch0146 ProofBatch0155 ProofBatch0036 ProofBatch0009 ProofBatch0055 ProofBatch0054 ProofBatch0024 ProofBatch0041 ProofBatch0006 ProofBatch0022 ProofBatch0013 ProofBatch0004 ProofBatch0025 ProofBatch0101 ProofBatch0100 ProofBatch0156 ProofBatch0059 ProofBatch0157 ProofBatch0086 ProofBatch0069 ProofBatch0063 ProofBatch0077 ProofBatch0037 ProofBatch0089 ProofBatch0057 ProofBatch0081 ProofBatch0027 ProofBatch0058 ProofBatch0066 ProofBatch0082 ProofBatch0083 ProofBatch0122 ProofBatch0078 ProofBatch0092 ProofBatch0119 ProofBatch0003 ProofBatch0130 ProofBatch0123 ProofBatch0121 ProofBatch0148 ProofBatch0137 ProofBatch0076 ProofBatch0129 ProofBatch0128 ProofBatch0114 ProofBatch0035 ProofBatch0118 ProofBatch0087 ProofBatch0067 ProofBatch0007 ProofBatch0019 ProofBatch0020 ProofBatch0010 ProofBatch0138 ProofBatch0133 ProofBatch0105 ProofBatch0051 ProofBatch0052 ProofBatch0029 ProofBatch0090 ProofBatch0135 ProofBatch0144 ProofBatch0153 ProofBatch0094 ProofBatch0033 ProofBatch0108 ProofBatch0071 ProofBatch0109 ProofBatch0150 ProofBatch0072 ProofBatch0008 ProofBatch0012 ProofBatch0011 ProofBatch0097 ProofBatch0110 ProofBatch0039 ProofBatch0038 ProofBatch0049 ProofBatch0028 ProofBatch0030 ProofBatch0031 ProofBatch0075 ProofBatch0040 ProofBatch0050 ProofBatch0074 ProofBatch0098 ProofBatch0085 ProofBatch0106.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit Basic.
From InitE.InitE Require SourceSemantics SubmissionModel NatE Challenge Observations SourceAllocation Parameters.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.Baseline Require Submission.
From Stdlib Require Relations ZArith List.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.

Module Qz4180.
Import Qz31df Qz3279 Qz31d4 Qz3169 Qz2587.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qz1cd0 Qz22cc Qz241c Qz2593 Qz241f Qz2585 Qz243b Qz240d Qz2118 Qz2276 Qz2448 Qz223d Qz1a70 Qz2623 Qz2172 Qzd6e Qzd77 Qzd Qz1ed1 Qzb Qz2efe Qz45e Qz200 Qz26 Qz118c Qz1e Qz95b Qz1abf Qz1abb Qz2ef Qz7ca Qz1d0 Qz130e Qza0 Qza1 Qz30b2 Qz31d8 Qz31cf Qz30e6 Qz31d6 Qz205c Qz1e3 Qzf Qz819 Qz1197 Qz15 Qza01.
Import Qz31d9 Qz1cd1 Qz257 Qz9af Qzeba Qz8a6 Qz9f8 Qz8a5 Qzaff Qz1719 Qz9b0 Qz342 Qz1dd.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Import Qz1d0 Qz10f9 Qz1149 Qz95a Qz12dc Qz3bd1 Qz3bd6 Qz403e Qz403f.
Open Scope N_scope.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz4c0 Qz247c Qz12c Qzd Qzb Qz9c5 Qz203d Qz136 Qze0d Qzd9f Qz314 Qz1e Qz2ef Qz1a84 Qz1d0 Qz754 Qza1 Qzf Qzc7.
Import extra.
Import words.
Import Qz2c0 Qz12c Qzd Qz13b Qzb Qz1b8 Qz96 Qz136 Qz1e Qz1a84 Qz33b Qz1dd Qz1d0 Qz754 Qza0 Qz822 Qzf Qz1a0 Qzdfe Qzc7 Qz9b.
Import lemmas.
Import alignment.
Import asm.
Import alist.
Import Qz247c Qz251f Qz2482 Qz2520 Qzd Qze0d Qz2ef Qz1d0 Qza1 Qz1e3 Qz1a0 Qzdfe Qz9b.
Import Qz248 Qz3bd6 Qz403f Qz40c7 Qz40c6 Qz40c8 Qz40fa Qz95a.
Import Qz1029 Qz30f Qz483 Qz487 Qz1e Qzf Qz33d Qz12c Qzd9f Qzb Qza0.
Import Qz40fb Qz40fc.
Import Qz200 Qz202 Qz206 Qz203 Qz4110.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Definition scratchStart:N:=2952790016.
(** * From the entry of an opcode back to its round *)
(** ** The dispatcher: nested comparisons of the byte, each arm ends the call *)
Fixpoint ends_here(p:prog 64):bool:=match p with panLang.Return _|panLang.Raise _ _=>true|Seq a b=>ends_here a||ends_here b|If _ a b=>ends_here a&&ends_here b|_=>false end.
Fixpoint idle(p:prog 64):bool:=ends_here p||match p with panLang.Skip=>true|Seq a b|If _ a b=>idle a&&idle b|_=>false end.
Definition aims(mark:prog 64->bool)(allowed:funname->bool)(p:prog 64):bool:=negb(mark p)&&match p with
Seq(panLang.Call(Some(None,None))g args)r=>allowed g&&excludes_site mark allowed r|_=>false end.
Fixpoint gated(mark:prog 64->bool)(allowed:funname->bool)(k:N)(p:prog 64):bool:=negb(mark p)&&match p with
|If(Cmp asm.Equal(Var Local v)(panLang.Const c))a b=>if bool_decide(v=strlit "op")&&bool_decide(c=n2w k)then aims mark allowed a&&excludes_site mark allowed b
else excludes_site mark allowed p||(gated mark allowed k a&&gated mark allowed k b)
|If _ a b=>gated mark allowed k a&&gated mark allowed k b
|Seq a b=>excludes_site mark allowed p||(idle a&&gated mark allowed k a&&gated mark allowed k b)
|_=>excludes_site mark allowed p end.
Lemma seq_run {F}a b(s u:state 64 F)r:evaluate(Seq a b,s)=(r,u) ->exists o m,evaluate(a,s)=(o,m) /\((o<>None /\r=o /\u=m) \/(o=None /\evaluate(b,m)=(r,u))).
Proof.
intro E;rewrite(evaluate_eqn _ _)in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(a,s))as[o m];exists o,m;split;[reflexivity|].
destruct o;[left;injection E as <- <-;repeat split;discriminate|right;split;[reflexivity|exact E]].
Qed.
Lemma if_run {F}e a b(s u:state 64 F)r:evaluate(If e a b,s)=(r,u) ->r=Some panSem.Error \/evaluate(a,s)=(r,u) \/evaluate(b,s)=(r,u).
Proof.
intro E;rewrite(evaluate_eqn _ _)in E;cbn[evaluate_body]in E;destruct(eval s e)as[[[w]|?|?]|];try(left;injection E as <- <-;reflexivity).
destruct(negb _)in E;[right;left;exact E|right;right;exact E].
Qed.
Lemma ends_here_sound {F}p:forall(st un:state 64 F),ends_here p=true ->evaluate(p,st)=(None,un) ->False.
Proof.
induction p;intros st un Ok Ev;try discriminate Ok;cbn[ends_here]in Ok.
- destruct(seq_run _ _ _ _ _ Ev)as(oo & mm & E1 & [(N & R & _)|(-> & E2)]);[congruence|].
apply orb_true_iff in Ok as[Ok|Ok];eauto.
- apply andb_true_iff in Ok as[A B];destruct(if_run _ _ _ _ _ _ Ev)as[N|[N|N]];[discriminate N|eauto|eauto].
- exact(raise_ends _ _ _ _ Ev).
- rewrite(evaluate_eqn _ _)in Ev;cbn[evaluate_body]in Ev;repeat match type of Ev with context[match ?c with _=>_ end]=>destruct c;try discriminate Ev end.
Qed.
Lemma idle_sound {F}p:forall(st un:state 64 F),idle p=true ->evaluate(p,st)=(None,un) ->un=st.
Proof.
induction p;intros st un Ok Ev;cbn[idle ends_here orb]in Ok;try discriminate Ok;try(exfalso;refine(ends_here_sound _ st un _ Ev);reflexivity).
- rewrite(evaluate_eqn _ _)in Ev;cbn[evaluate_body]in Ev;injection Ev as <-;reflexivity.
- apply orb_true_iff in Ok as[Ok|Ok];[exfalso;refine(ends_here_sound _ st un _ Ev);exact Ok|].
apply andb_true_iff in Ok as[A B];destruct(seq_run _ _ _ _ _ Ev)as(oo & mm & E1 & [(N & R & _)|(-> & E2)]);[congruence|].
rewrite(IHp1 _ _ A E1)in E2;exact(IHp2 _ _ B E2).
- apply orb_true_iff in Ok as[Ok|Ok];[exfalso;refine(ends_here_sound _ st un _ Ev);exact Ok|].
apply andb_true_iff in Ok as[A B];destruct(if_run _ _ _ _ _ _ Ev)as[N|[N|N]];[discriminate N|eauto|eauto].
Qed.
Section Gate.
Variables(mark:prog 64->bool)(allowed:funname->bool).
Hypothesis closed:forallb(excluded_entry mark allowed)(functions guestAst)=true.
Context {F:Type}.
Lemma aims_sound a(s:state 64 F)c x:aims mark allowed a=true ->code s=guest_table ->mark c=true ->reached a s c x ->x=s.
Proof.
intros Ok C Q R;unfold aims in Ok;apply andb_true_iff in Ok as[N Ok];apply negb_true_iff in N;destruct a;try discriminate Ok.
destruct a1;try discriminate Ok;destruct o as[[[?|] [?|]]|];try discriminate Ok;apply andb_true_iff in Ok as[G Rest].
pose proof(down_left mark allowed closed _ _ s c x R C N Q Rest)as L.
destruct(reached_step _ _ _ _ L)as[[_ E]|(p1 & s1 & E & Later)];[exact E|exfalso].
inversion E;subst.
match goal with H:Qz1d0.entry_call s _ _ _ _ _ |-_=>pose proof(excluded_body mark allowed closed s _ _ _ _ _ C H G)as X end.
refine(outside_run mark allowed closed _ _ _ _ _ X Q Later);exact C.
Qed.
Lemma gated_sound k p:forall(st:state 64 F)cc xx ww,gated mark allowed k p=true ->code st=guest_table ->has_word st(strlit "op")ww ->mark cc=true ->reached p st cc xx ->ww=n2w k /\xx=st.
Proof.
induction p;intros st cc xx ww Ok C W Q R.
all:try(exfalso;match type of R with reached ?q _ _ _=>refine(outside_run mark allowed closed q st cc xx C _ Q R) end;cbn[gated]in Ok;apply andb_true_iff in Ok;exact(proj2 Ok)).
- cbn[gated]in Ok;apply andb_true_iff in Ok as[N Ok];apply negb_true_iff in N;apply orb_true_iff in Ok as[Ok|Ok];[exfalso;exact(outside_run mark allowed closed(Seq p1 p2)st cc xx C Ok Q R)|];apply andb_true_iff in Ok as[Ok B];apply andb_true_iff in Ok as[I A].
destruct(step_seq _ _ _ mark _ _ N Q R)as[In|(mm & Run & In)];[exact(IHp1 _ _ _ _ A C W Q In)|].
rewrite(idle_sound _ _ _ I Run)in In;exact(IHp2 _ _ _ _ B C W Q In).
- assert(N:mark(If e p1 p2)=false)by(cbn[gated]in Ok;apply andb_true_iff in Ok as[N _];apply negb_true_iff in N;exact N).
destruct(down_if mark _ _ _ _ _ _ N Q R)as(vv & Ev & In & _).
assert(Both:gated mark allowed k p1&&gated mark allowed k p2=true ->ww=n2w k /\xx=st).
{ intro G;apply andb_true_iff in G as[A B];destruct(negb _)in In;[exact(IHp1 _ _ _ _ A C W Q In)|exact(IHp2 _ _ _ _ B C W Q In)]. }
assert(Cases:gated mark allowed k p1&&gated mark allowed k p2=true \/excludes_site mark allowed(If e p1 p2)=true \/
(e=Cmp asm.Equal(Var Local(strlit "op"))(panLang.Const(n2w k)) /\aims mark allowed p1=true /\excludes_site mark allowed p2=true)).
{ cbn[gated]in Ok;apply andb_true_iff in Ok as[_ Ok].
repeat match type of Ok with context[match ?t with _=>_ end]=>is_var t;destruct t;try(left;exact Ok) end.
match type of Ok with context[if ?t then _ else _]=>destruct t eqn:Z end.
- right;right;apply andb_true_iff in Z as[Z1 Z2];apply bool_decide_spec in Z1,Z2;subst;apply andb_true_iff in Ok as[A B];auto.
- apply orb_true_iff in Ok as[Ok|Ok];[right;left;exact Ok|left;exact Ok]. }
destruct Cases as[G|[G|(-> & A & B)]];[exact(Both G)|exfalso;exact(outside_run mark allowed closed _ st cc xx C G Q R)|].
destruct(cmp_equal _ _ _ _ Ev)as(oo & O & V).
change(FLOOKUP(locals st)(strlit "op")=Some(ValWord oo))in O;unfold has_word in W;rewrite W in O;injection O as <-.
destruct(bool_decide(ww=n2w k))eqn:Z.
+ apply bool_decide_spec in Z;split;[exact Z|].
destruct(negb(bool_decide(vv=n2w 0)))eqn:Y;[|exfalso;exact(outside_run mark allowed closed _ st cc xx C B Q In)].
exact(aims_sound _ st cc xx A C Q In).
+ exfalso;subst vv;rewrite(proj2(bool_decide_spec _)eq_refl)in In;exact(outside_run mark allowed closed _ st cc xx C B Q In).
Qed.
End Gate.
End Qz4180.

Module Qz4181.
Import Qz31df Qz3279 Qz31d4 Qz3169 Qz2587.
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
Import SourceSemantics.
Import extra.
Import ListNotations.
Import Qz1cd0 Qz22cc Qz241c Qz2593 Qz241f Qz2585 Qz243b Qz240d Qz2118 Qz2276 Qz2448 Qz223d Qz1a70 Qz2623 Qz2172 Qzd6e Qzd77 Qzd Qz1ed1 Qzb Qz2efe Qz45e Qz200 Qz26 Qz118c Qz1e Qz95b Qz1abf Qz1abb Qz2ef Qz7ca Qz1d0 Qz130e Qza0 Qza1 Qz30b2 Qz31d8 Qz31cf Qz30e6 Qz31d6 Qz205c Qz1e3 Qzf Qz819 Qz1197 Qz15 Qza01.
Import Qz31d9 Qz1cd1 Qz257 Qz9af Qzeba Qz8a6 Qz9f8 Qz8a5 Qzaff Qz1719 Qz9b0 Qz342 Qz1dd.
Import Qz4180.
Open Scope N_scope.
Import Qz31ce Qz31cd Qza12.
Import Qz1d0 Qz10f9 Qz1149 Qz95a Qz12dc Qz3bd1 Qz3bd6 Qz403e Qz403f.
Open Scope N_scope.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz4c0 Qz247c Qz12c Qzd Qzb Qz9c5 Qz203d Qz136 Qze0d Qzd9f Qz314 Qz1e Qz2ef Qz1a84 Qz1d0 Qz754 Qza1 Qzf Qzc7.
Import extra.
Import words.
Import Qz2c0 Qz12c Qzd Qz13b Qzb Qz1b8 Qz96 Qz136 Qz1e Qz1a84 Qz33b Qz1dd Qz1d0 Qz754 Qza0 Qz822 Qzf Qz1a0 Qzdfe Qzc7 Qz9b.
Import lemmas.
Import alignment.
Import asm.
Import alist.
Import Qz247c Qz251f Qz2482 Qz2520 Qzd Qze0d Qz2ef Qz1d0 Qza1 Qz1e3 Qz1a0 Qzdfe Qz9b.
Import Qz248 Qz3bd6 Qz403f Qz40c7 Qz40c6 Qz40c8 Qz40fa Qz95a.
Import Qz1029 Qz30f Qz483 Qz487 Qz1e Qzf Qz33d Qz12c Qzd9f Qzb Qza0.
Import Qz40fb Qz40fc.
Import Qz200 Qz202 Qz206 Qz203 Qz4110.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Definition scratchStart:N:=2952790016.
Lemma byte_word {F}e(s:state 64 F)v:eval s(LoadByte e)=Some v ->exists w,v=ValWord w.
Proof.
intro E;cbn[eval]in E;repeat match type of E with context[match ?c with _=>_ end]=>destruct c;try discriminate E end;injection E as <-;eexists;reflexivity.
Qed.
(** ** From the loop to the dispatcher *)
Local Abbreviation dispatcher:=(function_body guestFn_op_dispatch).
(** The functions that reach the dispatcher *)
Definition dispatching:list funname:=[strlit "attempt_l1"; strlit "attempt_l2"; strlit "attempt_l3"; strlit "attempt_l4"; strlit "attempt_l5"; strlit "attempt_l6"; strlit "attempt_l7"; strlit "execute_block"; strlit "main"; strlit "op_dispatch"; strlit "process_checked_system_transaction"; strlit "process_create_message"; strlit "process_general_purpose_requests"; strlit "process_message"; strlit "process_message_call"; strlit "process_transaction"; strlit "process_unchecked_system_transaction"; strlit "run_attempt"; strlit "run_frames"; strlit "verify_stateless_new_payload"].
Definition no_dispatch f:=negb(in_list dispatching f).
Definition stop_test:exp 64:=match frame_step_select with If e _ _=>e|_=>panLang.Const(n2w 0) end.
Definition round_check(f:funname)k:bool:=forallb(excluded_entry(invokes f)no_dispatch)(functions guestAst)&&gated(invokes f)no_dispatch k dispatcher&&
excludes_site(invokes f)no_dispatch frame_finish_select&&excludes_site(invokes f)no_dispatch frame_error_call&&negb(bool_decide(f=strlit "op_dispatch")).
Theorem opcode_from_round {F} f k(h x:state 64 F)c args b ls rt:round_check f k=true ->code h=guest_table ->
reached frame_iteration h c x ->calls_here c f args ->Qz1d0.entry_call x f args b ls rt ->
exists pc,let s:=frame_call_state(before_selection h)pc in
reached frame_iteration h frame_dispatch_call s /\eval h stop_test=Some(ValWord(n2w 0)) /\
eval s frame_opcode_fetch=Some(ValWord(n2w k)) /\reached frame_dispatch_call s b(set_locals ls(dec_clock x)) /\
state_frame(set_locals ls(dec_clock x))=state_frame s.
Proof.
intros Check C R Here En;unfold round_check in Check;apply andb_true_iff in Check as[Check Nd];apply andb_true_iff in Check as[Check Han];apply andb_true_iff in Check as[Check Fin];apply andb_true_iff in Check as[T Gate].
pose proof(call_marked _ _ _ Here)as Q.
assert(Dead:forall p,(match p with panLang.Assign _ _ _=>true|_=>false end)=true ->excludes_site(invokes f)no_dispatch p=true)by(intros [];try discriminate;reflexivity).
destruct(down_dec(invokes f)_ _ _ _ h c x eq_refl Q R)as(v0 & V0 & R0 & _ & P0).
injection V0 as <-.
pose proof(down_left(invokes f)_ T _ _ _ c x R0 C eq_refl Q Fin)as R1.
pose proof(reached_child _ _ _ _ _ _ P0(seq_left_run _ _ _))as P1.
destruct(down_if(invokes f)_ _ _ _ c x eq_refl Q R1)as(w1 & G1 & I1 & _ & P2).
destruct(bool_decide(w1=n2w 0))eqn:Z1;cbn[negb]in I1,P2;[|exfalso;refine(outside_run(invokes f)_ T _ _ c x _ _ Q I1);[exact C|reflexivity]].
apply bool_decide_spec in Z1;subst w1.
destruct(down_if(invokes f)_ _ _ _ c x eq_refl Q I1)as(w2 & _ & I2 & _ & P3).
destruct(bool_decide(w2=n2w 0))eqn:Z2;cbn[negb]in I2,P3;[|exfalso;refine(outside_run(invokes f)_ T _ _ c x _ _ Q I2);[exact C|reflexivity]].
destruct(down_dec(invokes f)_ _ _ _ _ c x eq_refl Q I2)as(pc & Pc & I3 & _ & P4).
destruct(down_if(invokes f)_ _ _ _ c x eq_refl Q I3)as(w3 & _ & I4 & _ & P5).
destruct(bool_decide(w3=n2w 0))eqn:Z3;cbn[negb]in I4,P5;[|exfalso;refine(outside_run(invokes f)_ T _ _ c x _ _ Q I4);[exact C|reflexivity]].
destruct(down_dec(invokes f)_ _ _ _ _ c x eq_refl Q I4)as(er & Er & I5 & _ & P6).
injection Er as <-.
exists pc;cbv zeta.
change(reached frame_dispatch_call(frame_call_state(before_selection h)pc)c x)in I5.
set(s:=frame_call_state(before_selection h)pc)in *.
assert(Cs:code s=guest_table)by exact C.
pose proof(reached_trans _ _ _ _ _ _ P1(reached_trans _ _ _ _ _ _ P2(reached_trans _ _ _ _ _ _ P3(reached_trans _ _ _ _ _ _ P4(reached_trans _ _ _ _ _ _ P5 P6)))))as Site.
split;[exact Site|split;[exact G1|]].
assert(Nm:invokes f frame_dispatch_call=false).
{ change(bool_decide(strlit "op_dispatch"=f)=false);destruct(bool_decide(strlit "op_dispatch"=f))eqn:Z;[|reflexivity].
apply bool_decide_spec in Z;subst f;rewrite(proj2(bool_decide_spec _)eq_refl)in Nd;discriminate Nd. }
destruct(down_handled(invokes f)_ T _ _ _ _ _ _ s c x I5 Cs Nm Q Han)as(b0 & l0 & r0 & E0 & Hit & P7).
pose proof(Qz125c.entry_body _ _ _ _ _ _ Cs E0)as Bd.
assert(b0=dispatcher)as ->by(first[exact Bd|exact(eq_sym Bd)]).
destruct E0 as(vs & Args & Look & _).
cbn[extra.OPT_MMAP]in Args;destruct(eval s frame_opcode_fetch)as[val|]eqn:Fetch;[|discriminate Args];injection Args as <-.
destruct(byte_word _ _ _ Fetch)as(w & ->).
assert(Op:has_word(set_locals l0(dec_clock s))(strlit "op")w).
{ assert(Fn:FLOOKUP guest_table(strlit "op_dispatch")=Some([(strlit "op",One)],(dispatcher,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cs,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <-|discriminate Look];reflexivity. }
pose proof(gated_sound(invokes f)_ T k dispatcher(set_locals l0(dec_clock s))c x w Gate Cs)as G9;destruct(G9 Op Q Hit)as(Wk & Xk);clear G9;subst w x.
split;[reflexivity|split;[exact(reached_trans _ _ _ _ _ _ P7(entry_reached _ _ _ _ _ _ _ _ _ Hit Here En))|reflexivity]].
Qed.
End Qz4181.

Module Qz4182.
Import Qz3169.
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
Import Qz1e81 Qz1d87 Qz2585 Qz2452 Qz2285 Qz24d8 Qz2448 Qz1a70 Qz10bb Qz1518 Qzd6e Qzd77 Qzd Qz257 Qzb Qz45f Qz45e Qz200 Qz342 Qz26 Qz9af Qz1eda Qzd6c Qzd1b Qzd02 Qz9b0 Qz1e Qze13 Qz2ef Qz7ca Qz9fa Qz1dd Qz1dcb Qz1d0 Qz130e Qza1 Qz31e6 Qz3270 Qz327b Qz1e3 Qzf Qz1197 Qz1029 Qz15 Qza01 Qz84f.
Import Qz2587.
Import Qza0 Qz2241 Qz3269 Qz327d Qz319a Qz1248 Qza14 Qz1974 Qz785 Qz248 Qz483 Qz487 Qz95a Qz30f Qz505 Qz95b.
Import Qz403f Qz40c7 Qz40f9 Qz40fa.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
End Qz4182.

Module Qz4183.
Import Qz3269 Qz3169.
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
Import Qz1d87 Qz1cd5 Qz2585 Qz2448 Qz1f6b Qzd77 Qzf1f Qz1b30 Qz1f6e Qz200 Qz36a Qzfc5 Qz2eee Qz2efa Qz2ef Qz7ca Qz1d0 Qz130e Qz3271 Qz3273 Qz31e6 Qz327c Qz3270 Qz1ba7 Qzf Qz819 Qz1197 Qza12 Qz15 Qz1a0.
Import Qza0 Qz3269 Qz319a Qz1248 Qza14 Qz1974 Qz785 Qz248 Qz483 Qz30f Qz95b Qz1029 Qz1e3 Qz1e Qz1dd Qz45f Qz26 Qzb Qzd Qzd6c.
Import Qz505 Qz2241 Qz1d8a Qz2164 Qz37d Qz136 Qz2da Qz487 Qz1c45 Qz13b8 Qz95a Qza1.
Import Qz12dc Qz327d Qz3bd6 Qz403f Qz40c7 Qz40f9 Qz40fa Qz4182.
Open Scope N_scope.

Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

(** ** The invariant stands at the call of move_ether *)
Definition move_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _|panLang.Call _ f _=>bool_decide(f=strlit "move_ether")|_=>false end.
Example move_calls_table:forallb(excluded_entry move_mark(in_list destruct_reach))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example destruct_calls_known:forallb(excluded_entry(fun _=>false)(in_list destruct_reach))(functions guestAst)=true /\excludes_site(fun _=>false)(in_list destruct_reach)opcode=true.
Proof. vm_compute;split;reflexivity. Qed.


Lemma move_marked c args:calls_here c(strlit "move_ether")args ->move_mark c=true.
Proof. destruct c;cbn[calls_here move_mark];try contradiction;intros [E _];try subst;try(apply bool_decide_spec;congruence). Qed.
Lemma excluded_inside {F} mark allow root(h:state 64 F) c x:forallb(excluded_entry mark allow)(functions guestAst)=true ->code h=guest_table ->
excludes_site mark allow root=true ->reached root h c x ->excludes_site mark allow c=true.
Proof.
intros Table C Ok At;induction At as[|p s q u At IH Edge];[exact Ok|exact(exclusion_step mark allow Table p s q u(path_code _ _ C _ _ At)Edge IH)].
Qed.
Lemma call_allowed mark allow c f args:excludes_site mark allow c=true ->calls_here c f args ->allow f=true.
Proof.
destruct c;cbn[calls_here excludes_site];try contradiction;intros Ok [<- _];apply andb_true_iff in Ok as[_ Ok].
- destruct o as[[? [[? [? ?]]|]]|];try exact Ok;apply andb_true_iff in Ok;exact(proj1 Ok).
- apply andb_true_iff in Ok;exact(proj1 Ok).
Qed.
Lemma no_move_inside {F}(h:state 64 F) a v f xs b ls rt c x args:code h=guest_table ->reached opcode h a v ->calls_here a f xs ->Qz1d0.entry_call v f xs b ls rt ->
reached b(set_locals ls(dec_clock v))c x ->calls_here c(strlit "move_ether")args ->False.
Proof.
intros C At Here En In Call.
pose proof(call_allowed _ _ _ _ _(excluded_inside _ _ _ _ _ _(proj1 destruct_calls_known)C(proj2 destruct_calls_known)At)Here)as A.
pose proof(path_code _ _ C _ _ At)as Cv.
pose proof(excluded_body move_mark(in_list destruct_reach)move_calls_table v f xs b ls rt Cv En A)as Body.
pose proof(excluded_reach move_mark(in_list destruct_reach)move_calls_table b(set_locals ls(dec_clock v))c x Cv Body In)as No.
rewrite(move_marked c args Call)in No;discriminate No.
Qed.
Lemma leaf_alone {F} a(v:state 64 F) c x:destruct_leaf a=true ->reached a v c x ->c=a.
Proof.
intros Leaf At;induction At as[|p s q u At IH Edge];[reflexivity|subst p].
destruct a;try discriminate Leaf;inversion Edge.
Qed.
Lemma leaf_no_call a f args:destruct_leaf a=true ->calls_here a f args ->False.
Proof. destruct a;cbn[calls_here];try contradiction;intros Leaf _;discriminate Leaf. Qed.
(** ** Every entry of destroy_storage inside SELFDESTRUCT is cheap *)
End Qz4183.

Module Qz4184.
Import Qz3269 Qz3169.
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
Import Qz1d87 Qz1cd5 Qz2585 Qz2448 Qz1f6b Qzd77 Qzf1f Qz1b30 Qz1f6e Qz200 Qz36a Qzfc5 Qz26 Qzd6c Qz2eee Qz2efa Qz1e Qz13b8 Qz2ef Qz7ca Qz1d0 Qz130e Qz3271 Qz3273 Qz31e6 Qz327c Qz3270 Qz1ba7 Qzf Qz819 Qz1197 Qza12 Qz15 Qz1a0.
Open Scope N_scope.

Import SourceSemantics.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem destruction_all_late input ctxt s0 k (s:S) ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner lo:
let builder:=BuilderKeyBuffer buf in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
lower<=clock(snd(evaluate(frame_dispatch_call,s))) ->
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->
child_message_links s ev msg ->readable_target bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
destruct_fields s ev rec ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l s ->heap_ptr_at s hp ->placed_frame_buffer s ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
reserved_log s bs tx msg fence first ev ->
witness_cache_after_workspaces start ws ->
(forall c k,instance_segments item c k ->segment_apart log journal_bytes c k) ->
(forall q,List.In q inner ->apart_from(fun b len=>packet_allocations s ev b len \/cache_regions ws item b len)q) ->
(forall b len,packet_allocations s ev b len ->forall c k,instance_segments item c k ->segment_apart b len c k) ->
tracked_writers s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner frame_dispatch_call s lower.
Proof.
intros builder D start U P Site Fetch Cut (Floor & Order & Handles) Links Target Journal
(rt & sk & rest & ll & bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & lg & tag & old & f & low & a & b &
(_ & _ & (Startup & _ & Access & _) & _) &
_ & (R0 & Reads & Fields & Linked) & _) Before After Chain Nest X Hp Buf C Log Work JGap Sep SepCache.
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct R0 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
rewrite Bs in Bs0;injection Bs0 as <-.
rewrite Ts in Ts0;injection Ts0 as <-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(B:bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup(conj Tables(conj Access Links))) Handles))). }
assert(Init:indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first)by
exact(conj Tables(conj Reads(conj Fields Linked))).
assert(Gap:journal_cache_gap log inner item).
{ intros b0 len c size [(-> & ->)|(q & I & Seg)] Cell.
- exact(JGap c size Cell).
- pose proof(Sep q I c size b0 len (or_intror(or_intror Cell))Seg)as Away.
unfold segment_apart in *;tauto. }
assert(SepRows:forall q,List.In q inner ->apart_from(packet_allocations s ev)q).
{ intros q I d sz c size A;exact(Sep q I d sz c size (or_introl A)). }
refine(destruction_cases s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner
input ctxt s0 k root stack ev rec tail l a b lower D Site U P Floor Before After Work Ms B Target Order _ _ _).
- exact(destruction_transfer input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Work Gap Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal).
- exact(destruction_emit input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Log SepRows SepCache Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal).
- exact(destruction_deletion input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Log SepRows SepCache Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal).
Qed.
End Qz4184.

Module Qz4185.
Import Qz3169.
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
Import Qz1e81 Qz1d87 Qz2585 Qz2452 Qz2285 Qz24d8 Qz2448 Qz1a70 Qz10bb Qz1518 Qzd6e Qzd77 Qzd Qz257 Qzb Qz45f Qz45e Qz200 Qz342 Qz26 Qz9af Qz1eda Qzd6c Qzd1b Qzd02 Qz9b0 Qz1e Qze13 Qz2ef Qz7ca Qz9fa Qz1dd Qz1dcb Qz1d0 Qz130e Qza1 Qz31e6 Qz3270 Qz327b Qz1e3 Qzf Qz1197 Qz1029 Qz15 Qza01 Qz84f.
Import Qz2587.
Import Qza0 Qz2241 Qz3269 Qz327d Qz319a Qz1248 Qza14 Qz1974 Qz785 Qz248 Qz483 Qz487 Qz95a Qz30f Qz505 Qz95b.
Import Qz403f Qz40c7 Qz40f9 Qz40fa.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.

Import SourceSemantics.

Import extra.

Import Qz4126 Qz40c8.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Abbreviation move := (function_body guestFn_move_ether).
Theorem move_entry_destroys_any input ctxt s0 k sys ws item items address lo kb lower en bs pl rows n bo arr tx log buf msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
let Step:=@destruction_state HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
reached Qz15.entry_call start main sys ->reached main sys move en ->
witness_cache_after_workspaces start ws ->journal_cache_gap log items item ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
late_run lower move en ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
has_word en(strlit "sender")sender ->has_word en(strlit "recipient")recipient ->
readable_key bs tx msg fence first en sender ->separated_block_account_key bs recipient ->
Step en ->cheap_destroys move en.
Proof.
intros D start main builder Step Sys Site Work Gap U P Cut Live Journal Sender Recipient SR RR Old.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct ProofBatch0086.Qz1dcb.journal_entry_checks as(_ & _ & _ & Closed & Good).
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
exact(transfer_destroys_any input ctxt s0 k ws item items en lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient
D Pro Work Gap AfterKey Old Live U P Cut Sponge Sender Recipient (readable_reserved _ _ _ _ _ _ _ SR) (or_introl RR) Order Buf Before BeforeTx Log Cap0).
Qed.

Theorem destruct_call_destroys_any input ctxt initial k address lo kb ws item items s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
let Step:=@destruction_state HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
witness_cache_after_workspaces boot ws ->journal_cache_gap log items item ->
reached Qz15.entry_call boot main s ->
unpaired_releases_from Qz15.entry_call boot lower ->saved_pair_words Qz15.entry_call boot lower ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->
readable_target bs tx msg fence first s ev ->storage_key_order bs tx ->w2n sponge_frontier<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->
indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
forall h site args x body ls rt,reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
lreach opcode h site x ->calls_here site(strlit "move_ether")args ->Step x ->
Qz1d0.entry_call x(strlit "move_ether")args body ls rt ->
late_run lower body(set_locals ls(dec_clock x)) ->cheap_destroys body(set_locals ls(dec_clock x)).
Proof.
intros D boot main builder Step Work Gap Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt Hit Eq At Here Old En Late.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(indexed_transfer_tables_same_data s h bs pl rows n bo arr tx log builder msg fence first
(f_equal (@memory_globals _)Eq)(f_equal (@memaddrs 64 _)Eq)(f_equal (@be 64 _)Eq)Init)as Ih.
destruct(readable_move_input input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower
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
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as <-|discriminate Read].
assert(Fn:FLOOKUP guest_table(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(function_body guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Late with late_run _ _ ?st=>set(y:=st)in * end.
exact(move_entry_destroys_any input ctxt initial k s ws item items address lo kb lower y bs pl rows n bo arr tx log buf msg fence first key (ev+n2w 240)%w
D Sys (reached_trans _ _ _ _ _ _ Hit Into) Work Gap U P Late
(indexed_transfer_tables_same_data x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)
Jx eq_refl eq_refl (readable_key_keep x y bs tx msg fence first key (preserve_reservations_frame x y bs tx msg fence first eq_refl) SR) RR
(destruction_same bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)).
Qed.
End Qz4185.

Module Qz4186.
Import Qz3269 Qz3169.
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
Import Qz1d87 Qz1cd5 Qz2585 Qz2448 Qz1f6b Qzd77 Qzf1f Qz1b30 Qz1f6e Qz200 Qz36a Qzfc5 Qz2eee Qz2efa Qz2ef Qz7ca Qz1d0 Qz130e Qz3271 Qz3273 Qz31e6 Qz327c Qz3270 Qz1ba7 Qzf Qz819 Qz1197 Qza12 Qz15 Qz1a0.
Import Qza0 Qz3269 Qz319a Qz1248 Qza14 Qz1974 Qz785 Qz248 Qz483 Qz30f Qz95b Qz1029 Qz1e3 Qz1e Qz1dd Qz45f Qz26 Qzb Qzd Qzd6c.
Import Qz505 Qz2241 Qz1d8a Qz2164 Qz37d Qz136 Qz2da Qz487 Qz1c45 Qz13b8 Qz95a Qza1.
Import Qz12dc Qz327d Qz3bd6 Qz403f Qz40c7 Qz40f9 Qz40fa Qz4182.
Open Scope N_scope.

Import SourceSemantics.
Import Qz40c8 Qz4183 Qz4184 Qz4185.
Local Opaque evaluate guestAst guest_table.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).

(** ** Every entry of destroy_storage inside SELFDESTRUCT is cheap *)
Theorem destruct_destroys_any input ctxt s0 k (s h:S) ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner lo:
let builder:=BuilderKeyBuffer buf in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call s ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->
late_run lower frame_dispatch_call s ->
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->
child_message_links s ev msg ->readable_target bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
destruct_fields s ev rec ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
current_chain s ev rec tail ->nested_frames root stack ((ev,rec)::tail) ->
xinv ev rec tail l s ->heap_ptr_at s hp ->placed_frame_buffer s ev ->
reserved_chain s bs tx msg fence first ((ev,rec)::tail) ->
reserved_log s bs tx msg fence first ev ->
witness_cache_after_workspaces start ws ->
(forall c k,instance_segments item c k ->segment_apart log journal_bytes c k) ->
(forall q,List.In q inner ->apart_from(fun b len=>packet_allocations s ev b len \/cache_regions ws item b len)q) ->
(forall b len,packet_allocations s ev b len ->forall c k,instance_segments item c k ->segment_apart b len c k) ->
@destruction_state HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner s ->
reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->
cheap_destroys opcode h.
Proof.
intros builder D start U P Site Fetch Late0 Handler Links Target Journal Fields Before After Chain Nest X Hp Buf C Log Work JGap Sep SepCache Seed Hit Eq.
assert(Cut:lower<=clock(snd(evaluate(frame_dispatch_call,s))))by(destruct(evaluate(frame_dispatch_call,s))as[o0 z0]eqn:E0;exact(Late0 _ _ E0)).
pose proof(late_reached _ _ _ _ _ Late0 Hit)as Late.
pose proof(destruction_all_late input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner lo
D U P Site Fetch Cut Handler Links Target Journal Fields Before After Chain Nest X Hp Buf C Log Work JGap Sep SepCache)as Writers.

assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms;pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof Handler as(Floor & Order & Handles).
pose proof Fields as(rt0 & sk & rest & ll & bs0 & pl0 & rows0 & n0 & bo0 & arr0 & tx0 & lg & tag & old & f0 & low & a0 & b0 &
(_ & _ & (Startup & _ & Access & _) & _) & _ & (R0 & Reads & FieldsR & Linked) & _).
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct R0 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
rewrite Bs in Bs0;injection Bs0 as <-;rewrite Ts in Ts0;injection Ts0 as <-.
assert(B:bal_inv s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a0 b0 s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup(conj Tables(conj Access Links))) Handles))). }
assert(Init:indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first)by exact(conj Tables(conj Reads(conj FieldsR Linked))).
assert(Gap:journal_cache_gap log inner item).
{ intros b1 len c size [(-> & ->)|(q & I & Seg)] Cell.
- exact(JGap c size Cell).
- pose proof(Sep q I c size b1 len (or_intror(or_intror Cell))Seg)as Away;unfold segment_apart in *;tauto. }
assert(Fr:frame_record ev)by exact(proj1(proj1(nested_frame_geometry _ _ _ Nest))).
set(Step:=@destruction_state HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner)in *.
pose proof(@destruction_same HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner Before After)as Keep.
pose proof(@destruction_move HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner Before After)as Move.
fold Step in Keep,Move.
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 Startup)).
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(lreach_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 Mh) destruct_active L))Ev). }
assert(Same:forall x z:S,mapped x ->memory_globals z=memory_globals x ->memaddrs z=memaddrs x ->be z=be x ->Step x ->Step z).
{ intros x z Mx G Dm Be0;apply(Move x z);refine(conj(f_equal snd G)(conj Dm(conj Be0 _)));intros;now rewrite(f_equal fst G:memory z=memory x). }
assert(Atom:forall q x o z,destruct_leaf q=true ->lreach opcode h q x ->evaluate(q,x)=(o,z) ->launch_flow o ->lower<=clock z ->Step x ->Step z).
{ intros q x o z Check L Bd Fl _;exact(Move x z(destruct_leaf_heap h x z ev q o (proj1 Mh)(Active q x L)Fr Check L Bd Fl)). }
assert(Calls:forall q f xs u b1 ls rt o z,destruct_calls f=true ->lreach opcode h q u ->calls_here q f xs ->Qz1d0.entry_call u f xs b1 ls rt ->
let call:=set_locals ls(dec_clock u)in evaluate(b1,call)=(o,z) ->finish_or_error o ->lower<=clock z ->Step call ->Step z).
{ intros site f args x body ls rt o z Check L Here En call Bd Fl Lz Pc.
pose proof(lreach_reached _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
assert(Px:Step x)by(exact(Keep call x eq_refl Pc)).
unfold destruct_calls in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+ destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
pose proof(arithmetic_reader_sound 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x)) z o (proj1 Mx) Bd)as Eq1.
destruct(evaluate_invariants _ _ _ _ Bd)as(D1 & _ & B1 & _).
refine(Move x z(conj(f_equal snd Eq1)(conj D1(conj B1 _)))Px);intros;now rewrite(f_equal fst Eq1:memory z=memory x).
+ exact(Move x z(sstore_frame_call x z ev f args body ls rt o Mx Fr (Active site x L) Gas En Bd Fl)Px).
+ apply bool_decide_spec in Mask;subst f.
exact(Move x z(binding_heap x ev (strlit "to_address_masked") args 0 body ls rt o z eq_refl Mx Fr (Active site x L) En Bd Fl)Px).
+ apply member_name_in in W.
pose proof((proj1(List.forallb_forall _ _))destruct_quiet f W)as Quiet.
destruct(quiet_call_finishes_as_return _ _ _ _ _ _ _ _ (proj1 Mx) Quiet En Bd Fl)as(v & ->).
exact(proj1(Writers h site f args x body ls rt v z Hit Eq W L Here Px En Bd Lz)). }
pose proof(Keep s h Eq Seed)as Ph.
refine(destruct_through h(proj1 Mh)_);intros x args b1 ls rt c Ac Here En.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Ac Here En)as Inside.
assert(Lx:lower<=clock x).
{ destruct(evaluate(c,x))as[o z]eqn:Ex;pose proof(evaluate_clock _ _ _ _ Ex);pose proof(late_reached _ _ _ _ _ Late Ac _ _ Ex);lia. }
destruct(lexical_site opcode h Step lower destruct_leaf destruct_calls Mh Same Atom Calls c x destruct_checked Ph Ac Lx)
as[(L & _ & Px)|[(a & v & Leaf & _ & _ & _ & In)|(a & v & f & xs & b2 & ls2 & rt2 & _ & Lex & Here2 & En2 & _ & _ & In)]].
- exact(destruct_call_destroys_any input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a0 b0 lower
D Work Gap Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal h c args x b1 ls rt Hit Eq L Here Px En(late_reached _ _ _ _ _ Late Inside)).
- rewrite(leaf_alone a v c x Leaf In)in Here;destruct(leaf_no_call a _ args Leaf Here).
- destruct(no_move_inside h a v f xs b2 ls2 rt2 c x args(proj1 Mh)(lreach_reached _ _ _ _ Lex)Here2 En2 In Here).
Qed.
End Qz4186.

Module Qz4187.
Import Qz3269 Qz3169.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import Qz2faa Qz1990 Qz20d3 Qz20af Qz2448 Qz1a70 Qzd77 Qz2e78 Qz13eb Qz13e3 Qz1b30 Qz45e Qz1f6e Qz200 Qz207 Qz136 Qz36a Qzd9f Qzfc5 Qz26 Qzd6c Qzf58 Qz70 Qz1e Qz2c4 Qz13b8 Qz2ef Qz1c59 Qz2ec8 Qz7ca Qz1c4a Qz1d0 Qza0 Qza1 Qz2e75 Qz327d Qz31e6 Qz33c8 Qz33d1 Qz33ce Qz33cd Qz33d4 Qz3258 Qz3217 Qz2ea5 Qz3020 Qz2ec5 Qz31a3 Qz30e2 Qz30e6 Qz1e3 Qzf20 Qzf Qz15 Qz2f3e.
Import Qz2ec3 Qz2eee Qz3050 Qz3052 Qz304b.
Import Qzd.
Import Qzd81.
Import Qz3cae.
Import Qz3772.
Import Qz18b3.
Import Qz18b7.
Import Qz1170.
Import Qz1197.
Import Qzf38.
Import Qz40c8 Qz403f Qz417f Qz4186.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
(** * SELFDESTRUCT at a loop head, without premises about its own state *)
Theorem destruct_round input ctxt s0 k lower (x s h:S) bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
open_head start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,current_chain x ev rec tail ->receipt_readable_target bs tx msg fence first x ev) ->
reached Qz15.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
eval s frame_opcode_fetch=Some(ValWord(n2w 255)) ->late_run lower frame_dispatch_call s ->
reached frame_dispatch_call s opcode h ->state_frame h=state_frame s ->cheap_destroys opcode h.
Proof.
intros D start U Prior(Geo & Bank & Keys & (Full & Stack & Owned & Order) & Journal0 & Store)Target Site Begin Fetch Late Hit Eq.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Bf & _).
pose proof Journal0 as(Runtime0 & _ & Before & After & (e & rr & aa & ak & _ & _ & _ & L0) & Core0 & Links0 & Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0 & Runtime1 & (hq & Rows0) & Child0).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold active_child in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:current_chain x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(xinv_data x s root stack ev rec tail l Nest (f_equal(@memory_globals _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:placed_frame_buffer s ev)by(change(placed_frame_buffer(state_frame s)ev);rewrite Begin;exact Bf).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x s _ Begin (Store ev rec tail Chain))as Old.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(readable_target_frame bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(packet_owner_reserved start x bs tx msg fence first Full Stack Owned)as(AllRes & Logs).
pose proof(reserved_chain_mg x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(reserved_log_transfer x s bs tx msg fence first ev Begin(Logs ev rec tail Chain ev rec(or_introl eq_refl)))as Log.
(* the tables at the dispatch *)
assert(Runtime:runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(storage_head_tables s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:live_lookup_core s)by exact(lookup_core_frame x s Begin Core0).
assert(Links:caller_table_links s)by exact(caller_table_links_frame x s Begin Links0).
pose proof Runtime as(hp & old & fresh & warm & Ptr & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_handler_layout input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site (handles_from_core s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:current_chain s ev rec tail).
{ unfold current_chain;rewrite Eg;exact(conj Ev(conj Cur(spill_chain_memory x s ev rec _ Em Spill))). }
assert(Reads:read_indexes s bs tx).
{ destruct Core as(b1 & t1 & B1 & T1 & _ & Rd);rewrite Bs in B1;injection B1 as <-;rewrite Ts in T1;injection T1 as <-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf & Tl & _).
assert(Indexed:indexed_transfer_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:linked_frame_state s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(linked_frame_transfer x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
assert(Os:receipt_order s).
{ exact(receipt_order_frame x s Begin Order). }
assert(Fields:destruct_fields s ev rec).
{ exists root,stack,tail,l,bs,pl,rows,n,bo,arr,tx,log,(BuilderKeyBuffer buf),msg,fence,first,aa,ak.
split;[exact(conj Nest(conj(conj X(conj Res(fun _ _=>eq_refl)))(conj Ls(proj2(proj2 Layout)))))|].
exact(conj Ta(conj Indexed(conj Jn(conj Log(proj1(receipt_order_log s ev rec tail l Os Ca X)))))). }
(* the bundle at the dispatch *)
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & _ & _ & _ & Key & _).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb D Site (proj1 Old) Key)
as(_ & ws & prior & _ & Work & _ & _ & _ & Cache & _).
assert(OwnerS:exists own,runtime_tables_owning s bs tx msg fence first own /\
forall p r,List.In(p,r)(cons (ev,rec) tail) ->forall b len,packet_allocations s p b len ->own b len /\w2n msg+176<=w2n b).
{ destruct Owned as(regions & Owner & All).
exists regions;split;[exact(preserve_reservations_frame x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(packet_allocations (state_frame s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(store_bundle_entry s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia) Cache)
as(_ & item & address & inner & Place & Gaps & Loc & High & Rows & Sep).
refine(destruct_destroys_any input ctxt s0 k s h ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner(w2n tx)
D U Prior Site Fetch Late Layout (proj2(proj2(proj2 Ls))) Ta Jn Fields Before After Ca Nest X Ptr Buf Res Log Work Loc _ _ (conj Rows Place) Hit Eq).
- intros q I d size b len [Pkt|Part] Seg.
+ apply(Sep q I d size b len);[left;exists ev,rec;split;[now left|exact Pkt]|exact Seg].
+ exact(Sep q I d size b len (or_intror Part) Seg).
- intros b len Pkt;apply(High b len);exists ev,rec;split;[now left|exact Pkt].
Qed.
End Qz4187.

Module Qz4188.
Import Qz334e.
Import Qz3302 Qz32fb Qz2b8d Qz3300 Qz30e2 Qz3310.
Import BBCopy Qz30c.
Import Qz1e3 Qza0 Qz2faa.
Import Qz3349.
Import Qz3348.
Import Qz332e.
Import Qz32e3.
Import Qz265b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qzd80 Qz1f62 Qz20af Qz20b0 Qz1f71 Qzd77 Qzf1f Qz47c Qz47d Qzb Qz190f Qz474 Qz45e Qz200 Qz206 Qz207 Qzd9f Qz1923 Qz70 Qz1e Qz2c4 Qz2df Qz7ca Qz1928 Qz2008 Qz1ee8 Qz1b41 Qz1d0 Qza1 Qz3060 Qz31f3 Qz3216 Qz3043 Qz2ea6 Qz3212 Qz3217 Qz2ea5 Qz2eae Qz3040 Qz30e1 Qz31ec Qz3218 Qz31f1 Qz3050 Qz3052 Qz2db5 Qz18bb Qz1e33 Qz782 Qzf20 Qzf Qzd44 Qz15 Qz352 Qza01 Qz18b3.
Import Qz32bb Qz3020 Qz3292.
Import Qz208a Qz32da.
Import Qz32e0 Qz31a3 Qz31a2.
Import Qz334f Qz32ff Qz32e1 Qz9b Qz26 Qz20b7 Qz20b2 Qz2119 Qzf58 Qz2ef.
Import Qzd Qzd81 Qz3361 Qz3362 Qz3363 Qz3365 Qz3366 Qz3368 Qz336d Qz338a Qzd6c.
Import Qz338b Qz338c Qz13d6.
Import Qz2ea4.
Import Qz338d.




Import ffi.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qz9b Qz136.
Import Qz1b1a Qz1b20 Qz3019 Qz204d.
Import Qz2064 Qz475.


Import Qz1029.
Import Qz202 Qz13ba Qz1f62 Qz13b8 Qz36a.
Import Qz22 Qz1f Qz33d Qz47d Qz8a Qzf7a Qz7ad.
Import Qz351 Qzf63 Qz50f Qz1ebd Qzf5c.
Import Qzf61 Qzf62 Qz474 Qz18b3 Qz280 Qz2de Qz143.
Import Qz18bb Qz1011 Qz13b7 Qz13b6 Qz32e0.
Import Qz3081 Qz307d Qz3018 Qz3786 Qz3787 Qz3788 Qz1a98.
Import Qz2207 Qz1a99 Qz3017 Qz378d Qz1989 Qz3040 Qz378a.
Import Qz334f Qz3215 Qz338d Qz3541 Qz353f.
Import Qz353b Qz353c Qz378e.
Import Qz30c Qza01 Qz20e8.
Import Qz2744.
Import Qz20f6 Qz20f5 Qzd6c.
Import Qz20d7 Qz2746 Qz20cf Qz20d2 Qz20f2 Qz20ec Qz20f1.

Import Qz20bf.

Import Qzb.
Import Qzd77.

Import Qz206.
Import Qzfa.

Import Qz207.
Import Qz1c19 Qzaf Qz7cd Qz13d6.
Import Qz2083 Qz20d0 Qz1ae5 Qz120c Qzf33 Qz1b2b Qz200.
Import Qz1c25 Qz1bd9 Qz1c23 Qz1429 Qz4c7 Qz1c07 Qzf0e Qze74.
Import Qz1c2c Qz1c8c Qz1a0 Qz1ce7 Qzf30 Qzdff.
Import Qz2084 Qz1cb2 Qz45e Qz1ce8.
Import Qz20e4 Qz20b0 Qz20af Qz352 Qz121b Qz11e9 Qz199c Qz1928 Qz207e Qzf58 Qz2df Qz274 Qz70 Qz203 Qzc4 Qz1925 Qz774.
Import Qz274d Qzc46 Qz130e.
Import Qza02 Qz9b0 Qz9af Qz2c1 Qz1719 Qzcbd Qz9fb Qz342 Qz2e78 Qz846 Qz31a4.
Import Qz20b7 Qz20b2.

Import Qz2014 Qz12c Qzd Qz257 Qz4f8 Qz788 Qz125c Qz33e Qz2e6 Qz362 Qz37d Qz13c3 Qz96 Qz37c Qz13c4 Qzd9f Qzfc5 Qz1eec Qz2010 Qzede Qz1cb9 Qz2012 Qz377 Qz483 Qz95b Qz2c4 Qz1ba0 Qz3ba Qz197c Qz2ef Qzeb Qz36b Qz78f Qz200a Qz2008 Qz1b4a Qz375 Qz1c62 Qz1ee8 Qz11bf Qzda3 Qzee1 Qz1dd Qz1b41 Qz95c Qz1d0 Qza0 Qz1930 Qz312 Qz1b3c Qz782 Qz1e3 Qz6f Qz11ad Qzda0 Qz1c64 Qz1b3b Qzee5 Qz13c7 Qz95d Qz1e2 Qzc7 Qz787.
Import Qz2faa Qz2f9a Qz209e Qz2098 Qz1f71 Qz45f Qz13e3 Qz26 Qz2f9c Qz1e Qz7ca Qz3049 Qzf Qz3024 Qz15 Qz2f91 Qz2f99 Qz2fb3 Qz2fb4 Qz2fc5 Qz2fc9 Qz2f41 Qz2f43 Qz2f5c Qz2f80 Qz2f8d Qz2f8e.
Import Qz301f.
Import Qz31a5 Qz3020 Qz304a Qz2018 Qz1feb Qz780 Qz1f72 BBPc Qz201d BBJump BBSwap Qz2023 Qz2025 Qz2027 Qz2028 Qz202a BBCopy Qz2088 Qz208a Qzfc2 Qz1e33 Qz111c Qz13e8 Qz31a7 Qz31a8.
Import Qz3ba0 Qz3b99 Qz365f Qz378c Qz378b Qz378f Qz31a6 Qz3a9f Qz365d Qz20b3 Qz20eb Qz2119.
Import panSem.
Import Qz3ba1.
Import Qz87e.
Import Qz304b.
Import Qz417f Qz2e32 Qz2e33 Qz3f6c Qz3f6d Qz784 Qz87a Qz26 Qz1e.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst evaluate_decls.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
(** * The live heads together with the key of the root message *)
Definition queried_live_from (start s:T)(cut:N):Prop:=
exists bs pl rows n bo arr tx log buf msg fence first floor owns (Live:T->Prop),
creation_journal_bounds bs tx log bo arr floor /\
(forall x,Qzf58.driver_prefix s x ->enters_loop frame_guard x=true ->cut<=clock x ->live_history Live s x /\Live x) /\
(forall x,live_history Live s x ->enters_loop frame_guard x=true ->cut<=clock x ->
payment_active_head start s bs pl rows n bo arr tx log buf msg fence first Live x) /\
(forall x,live_history Live s x ->enters_loop frame_guard x=true ->cut<=clock x ->
storage_chains bs pl rows n bo arr tx log buf msg fence first x) /\
receipt_root_query s msg owns /\(forall x,Live x ->runtime_tables_owning x bs tx msg fence first owns).
Theorem open_head_query input ctxt s0 k c (s:state 64 HostMemory.HostMemory):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start c ->saved_pair_words Qz15.entry_call start c ->
payment_seeds start c ->inflight_heads start c ->
reached Qz15.entry_call start driver s ->c+1<=clock s ->~done_word s ->past_meter s c ->
queried_live_from start s(c+1).
Proof.
intros D start U P Seeds Heads At Low Open Meter.
destruct(Heads s At Low Open)as(bs & pl & rows & n & bo & arr & tx & log & buf & ws & dir & floor & msg & fence & first & packet & stop & owns & Facts).
cbv zeta in Facts.
destruct Facts as(H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & Nib & Under & SubR & Init & (sel & Cover & ClearSel & Incl & Sizes)).
assert(Balance:payment_balance_protected bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns s(c)).
{ intros a u op Here Fetch Byte Own71 Rn Tm La.
exact(payment_balance_key_frame input ctxt s0 k(c)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
driver s a u op D U P H1 Nib H2 H3 H4 H5 Under At Here H17 SubR H7 H8 Fetch Byte Own71 Rn Tm La). }
pose proof(history_meter_sites s(c)
(fun s:state 64 HostMemory.HostMemory=>(registered_heap s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links s) /\driver_stack_placed s) Meter)as Fuel.
pose proof(evaluate_decls_functions _ guestAst s0 D)as Code.
pose proof(path_mapped _ _ _ _ (conj Code(declaration_domain _ _ _ D):mapped start) At)as Mapped0.
assert(Handlers:writers_at_head bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns start s(c)).
{ refine(history_handler_sites bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns start s(c)Mapped0
(history_tstore_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns input ctxt s0 k s(c)stop D
(conj Code(declaration_domain _ _ _ D)) At eq_refl SubR H17 H8 H9
(history_log_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns input ctxt s0 k s(c)D
(conj Code(declaration_domain _ _ _ D)) At U P
(history_balance_handler bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns input ctxt s0 k s(c)stop D
Under U P Nib H2 H3 H8 eq_refl H17 SubR H11)))). }
destruct(head_step_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns sel input ctxt s0 k s(c)
D U P Seeds Code At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 (fun _=>H19)
Fuel Nib Under SubR Init Cover ClearSel Incl Sizes Handlers)as(Dispatch & Inputs & Restore).
destruct(raised_transaction_cut _ _ _ U P)as(Uz & Pz).
assert(Keep:forall x,Qzf58.driver_prefix s x ->enters_loop frame_guard x=true ->c+1<=clock x ->
live_history (fun x:state 64 HostMemory.HostMemory=>(registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links x) /\driver_stack_placed x) s x /\(fun x:state 64 HostMemory.HostMemory=>(registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links x) /\driver_stack_placed x) x).
{ intros x0 Px Ox Tx.
refine(inflight_live bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns input ctxt s0 k s(c+1)
D Uz Pz (fun h B=>Seeds h ltac:(lia)) Code At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 _ (fun _=>H19)
_ _ Nib Under SubR Init _ _ x0 Px Ox Tx).
- intros a u op Here Fetch Byte Own71 Rn Tm La;exact(Balance a u op Here Fetch Byte Own71 Rn ltac:(lia)La).
- intros z Pz0 Oz Tz;exact(Fuel z Pz0 Oz ltac:(lia)).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Tm O Live0 Writer wide W SubW steps dest fn args ret Route Here res z Rn Flow EndTime.
exact(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E ltac:(lia)(previous_payment_origin _ _ _ _ O)
Live0 Writer wide W SubW steps dest fn args ret Route Here res z Rn Flow ltac:(lia)).
- intros a b Hit Dn E Tm O La ep Epi Kind Arm Ge en r z Rn Cr Same Ev Fr Tz Gn.
destruct(Inputs a b Hit Dn E ltac:(lia)(previous_payment_origin _ _ _ _ O)La ep Epi Kind Arm Ge en r z Rn Cr Same Ev Fr ltac:(lia)Gn)as(Wr & St).
split;[|exact St].
intros site f args w body ls rt r0 z0 Al Rs Calls Ent call Evb Fr0 T0;exact(Wr site f args w body ls rt r0 z0 Al Rs Calls Ent Evb Fr0 ltac:(lia)).
- intros a b Hit Dn E Tm O La ep Epi Tep;exact(Restore a b Hit Dn E ltac:(lia)(previous_payment_origin _ _ _ _ O)La ep Epi ltac:(lia)). }
destruct(heads_from_writers bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns input ctxt s0 k s c
D U P Seeds Code At H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 Balance (fun _=>H19) Fuel Dispatch)as(Active & Every).
exists bs,pl,rows,n,bo,arr,tx,log,buf,msg,fence,first,floor,owns,
(fun x:state 64 HostMemory.HostMemory=>(registered_heap x bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\caller_table_links x) /\driver_stack_placed x).
split;[exact H8|split;[exact Keep|split;[exact Active|split;[exact Every|split;[exact H11|]]]]].
intros x((H & _) & _);exact(proj1 H).
Qed.
(** ** At every covered start *)
Theorem loop_head_queries:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
forall s,reached Qz15.entry_call start driver s ->2<=clock s ->~done_word s ->queried_live_from start s 2).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ covered_facts covered_histories))).
intros input ctxt s0 k (D & Facts & Meter & _);cbv zeta;intros head At Time Open.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock k s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
destruct(proj2 Meter 0 U1 P1)as(((_ & _ & Later) & Late) & _).
destruct(Late (N.le_0_l _))as((Seeds & _) & Replay).
destruct Replay as(_ & _ & Heads & _).
exact(open_head_query input ctxt s0 k (0+1) head D U1 P1 Seeds Heads At Time Open
(open_past_meter input ctxt s0 k (0+1) D U1 P1 Seeds Heads Later head At Time Open)).
Qed.
(** ** The target of the active frame can be read at every head *)
Lemma queried_head_at (start head x:T):queried_live_from start head 2 ->Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->2<=clock x ->
exists bs pl rows n bo arr tx log buf msg fence first floor,open_head start x bs pl rows n bo arr tx log buf msg fence first floor /\
forall ev rec tail,current_chain x ev rec tail ->receipt_readable_target bs tx msg fence first x ev.
Proof.
intros(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & owns & Live & Bounds & Past & Paid & Chains & Query & Tables)Pre On Time.
destruct(Past x Pre On Time)as(Hist & Here).
destruct(Paid x Hist On Time)as((Bank & Keys) & Packet & (Targets & _) & Journal).
exists bs,pl,rows,n,bo,arr,tx,log,buf,msg,fence,first,floor;split.
- exact(conj Bounds(conj Bank(conj Keys(conj Packet(conj(Journal Pre Here x eq_refl)(Chains x Hist On Time)))))).
- intros ev rec tail Chain;destruct(classic(saved_target x ev rec tail))as[Saved|Missing].
+ exact(saved_target_readable x bs tx msg fence first ev rec tail Chain Keys Saved).
+ exact(receipt_origin_readable head x bs tx msg fence first ev owns Query(Tables x Here)
(target_from_stack head bs msg x ev rec tail Targets Chain Missing)).
Qed.
Theorem loop_head_targets:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
forall head x,reached Qz15.entry_call start driver head ->~done_word head ->Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->2<=clock x ->
exists bs pl rows n bo arr tx log buf msg fence first floor,open_head start x bs pl rows n bo arr tx log buf msg fence first floor /\
forall ev rec tail,current_chain x ev rec tail ->receipt_readable_target bs tx msg fence first x ev).
Proof.
refine(covered_map _ _ _ loop_head_queries).
intros input ctxt s0 k Heads;cbv zeta;intros head x At Open Pre On Time.
pose proof(path_clock_bound _ _ _ _(Qz13d6.buffer_prefix_reached head x Pre))as Bs.
change(clock x<=clock head)in Bs.
exact(queried_head_at _ head x(Heads head At ltac:(lia)Open)Pre On Time).
Qed.
End Qz4188.

Module Qz4189.
Import Qz31d4 Qz3169.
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
Import extra.
Import alist.
Import Qzd80 Qz18b7 Qz80b Qz21ff Qz251e Qz1a70 Qz1a82 Qz2465 Qz2530 Qz2466 Qzd77 Qz12c Qzd Qzb Qz170b Qzd6c Qz428 Qz1e Qz2ef Qz1d0 Qza14 Qza0 Qz31cf Qz1a8b Qz32d7 Qz31d5 Qz3077 Qz30e6 Qz18d2 Qz1e3 Qzd81 Qzf Qz819 Qz1ea1 Qzdfe Qz18b3.
Import Qz31ce Qz31cd Qza12 Qz31cc Qz1cd5 Qz21cc.
Import words alignment.

Import Qz1ea0 Qz1ea2 Qz953 Qz314 Qz1ea5 Qzb1 Qz1dd Qz754 Qza0 Qz822 Qz1ea3 Qz1ea1 Qz1a0 Qz1194 Qzc7.
Import Qz307d Qz3169.
Import Qz3078 Qz1a70.
Import Qz3081 Qz22cc Qz1eda Qza01.
Import Qz3083 Qz190f Qz2ef.
Import Qzd80 Qz80b Qz12c Qzd Qzb Qz33d Qz45e Qz96 Qz136 Qzd9f Qz1e Qz1d0 Qza14 Qz1ea9 Qz3085 Qz3077 Qz1ba7 Qz1e3 Qzd81 Qzf Qz819 Qz15 Qzdfe Qz18b3 Qz9b.
Import Qz32d2 Qz32d3 Qz32d4 Qz32d6 Qz32d8 Qz31d5 Qz30e6 Qz2172 Qzd77 Qz130e Qz7ca Qzd6c Qz1518 Qze13.
Import SourceAllocation.
Import SourceSemantics.
Import Qz26 Qz257 Qz33a1 Qz3bd1 Qz9b0 Qz1149 Qz10f9 Qz342 Qz248 Qz3bd6 Qz2530 Qz9af Qz307e.
Import Qz1197.
Import Qz2448.
Import Qz12dc.
Import Qz247c.
Import Qz403f Qz40c6 Qz40d8 Qz40f9.
Import Qz31d4 Qz3169.
Import Qz1a70 Qz1d89 Qz218e Qzd77 Qz12c Qzd Qzb Qz96 Qz1b23 Qzd6c Qz1e Qz1ac2 Qz1d0 Qz1a8b Qz30e6 Qz31ca Qzf Qzdfe Qz18b3 Qz9b.
Import Qz31ce Qz31cd Qza12 Qz31cc Qz1cd5 Qz21cc.
Import Qz2521 Qz2482 Qz251e Qz95a Qza14 Qz2ea4 Qz483 Qz487 Qz1029 Qz30f Qz33d Qzd9f Qz136 Qz31d5.
Import Qz40c7 Qz40fa Qz40fb Qz40fc Qz40fd Qz40fe.
Import Qz40ff Qz4100 Qz410d Qz410e Qz410f Qz4110 Qz4111 Qz2520 Qz40c8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Definition scratchStart:N:=2952790016.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation finish_code:=(function_body guestFn_finish_child).
Local Abbreviation create_body:=(function_body guestFn_create_finish).
Local Abbreviation setter:=(function_body guestFn_set_code).
Section TrackCache.
Context (cacheTag:storage_pin).
Theorem finish_destroys_any input ctxt s0 k dd lower (en:S) child rec bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w 2701131776 ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start initialized_attempt_tail dd ->reached initialized_attempt_tail dd finish_code en ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->creation_journal_names en log ->
FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->active_child en child ->frame_record child ->caller_table_links en ->
payment_saved_key bs tx msg fence first en child rec ->
late_run lower finish_code en ->
pinned_bundle cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->
cheap_destroys finish_code en.
Proof.
intros D start Base U P Rd Rf BL LT Work Jn Rec A Fr Links Saved Late Seed.
pose proof(reached_trans _ _ _ _ _ _ Rd Rf)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(finish_through en(proj1 Me)_);intros x args b ls rt c Ac Here En.
pose proof(call_marked _ _ _ Here)as Q.
destruct(finish_route_any en rec child c x(proj1 Me)Rec A Q Ac)as(d & message & V & W & Eq & Hc & Hm & Kind & Msg & Halt).
pose proof(path_mapped _ _ _ _ Me Ac)as Mc.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Ac Here En)as Inside.

pose proof(proj1 Seed)as R.
pose proof R as(hp & os & fs & warm & H & Al & Cap & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fit).
pose proof(path_mapped _ _ _ _ Me V)as Md.
assert(Ad:active_child d child)by(change(active_child(state_frame d)child);rewrite Eq;exact A).
destruct(create_tail_reached d x c args child message Md Ad Hc Hm W Here)as(len & cc & V1 & V2 & Narg & Small & Size & Msg1 & _ & Fee0).
pose proof(path_mapped _ _ _ _ Md V1)as Mcc.
assert(Fee:child_fee_frame en cc child)by(change(child_fee_frame(state_frame d)cc child)in Fee0;rewrite Eq in Fee0;exact Fee0).
assert(Hcc:heap_ptr_at cc hp)by(unfold heap_ptr_at;rewrite(proj1 Fee);exact H).
destruct(install_target_any cc x c args b ls rt hp len Mcc Hcc Cap Narg Small V2 Here En)as(-> & Code & Len & Bound & Heap & Gl & (m0 & key & LocalMsg & Addr & Cell) & High).
unfold has_word in Msg1,LocalMsg;rewrite Msg1 in LocalMsg;injection LocalMsg as <-.
set(x0:=set_locals ls(dec_clock x))in *.
assert(At:reached finish_code en setter x0)by exact Inside.
pose proof(path_mapped _ _ _ _ Me At)as Mx.
pose proof(fee_then_install en cc x0 child _ _ Fr Fee Heap)as Step.
destruct(install_high en cc x0 child _ Fee Gl High)as(Safe & Wd).
assert(Pass:preserves_reservations en x0 bs tx msg fence first).
{ intros Q0 Tq;destruct Step as[Ptr P0 Alx Span Bs Ts D0 B W0].
exact(reserved_tables_across_fresh_region en x0 bs tx msg fence first _ _ Q0 Q0
(fun _ _ I=>or_introl I) Tq Ptr P0 Alx Span Bs Ts D0 B W0). }
destruct(Saved Kind message Msg)as(key0 & Slot & Above & Held).
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(MsgSame:gas_cell x0 message 32=gas_cell en message 32).
{ unfold gas_cell;apply Wd.
- pose proof(proj1 Fr)as L0;change(2952790016<=w2n child)in L0;change(2952790016<=w2n(message+n2w 32)%w);lia.
- intros i I Eq0;apply(f_equal w2n)in Eq0.
destruct Fr as(_ & Roof & _);change(w2n child+280<=2965299200)in Roof.
cbn in I;rewrite (frame_slot_offset child i) in Eq0 by lia;lia. }
assert(key0=key)as ->by(rewrite MsgSame,Slot in Cell;congruence).
assert(Keys:forall k0,k0<>strlit "heap_ptr" ->FLOOKUP(globals x0)k0=FLOOKUP(globals en)k0).
{ intros k0 Ne;rewrite Gl,FLOOKUP_UPDATE,(proj1 Fee).
unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
pose proof(bundle_heap_frame cacheTag en x0 bs pl rows n bo arr tx log buf msg fence first ws kb X _ _ BL LT Step Keys Seed)as Sx.
pose proof(payment_runtime_frame en x0 bs tx msg fence first X _ _ R Step Links)as Lx.
assert(Jx:creation_journal_names x0 log)by exact(creation_journal_reached finish_code en _ x0 log (proj1 Me) ltac:(split;reflexivity) At Jn).

refine(set_code_destroys_any cacheTag input ctxt s0 k dd lower x0 hp len key bs pl rows n bo arr tx log buf msg fence first ws kb X
D Base U P Rd (reached_trans _ _ _ _ _ _ Rf At) BL LT Work Jx (created_key_keep en x0 bs tx msg fence first key Pass Held) Code Len Addr Lx (late_reached _ _ _ _ _ Late At) Sx _).
intros u Ru;refine(setter_shaped x0 u(proj1 Mx)_ _ Ru).
- unfold x0;cbn[set_locals locals].
destruct En as(vs & Args & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "set_code")=Some([(strlit "addr",One);(strlit "code",One);(strlit "code_len",One)],(setter,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mc),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <-|discriminate Look].
destruct vs as[|v1[|v2[|v3 vs]]];reflexivity.
- exact(code_hash_word input ctxt s0 k _ x0 D(reached_trans _ _ _ _ _ _ Root At)).
Qed.
End TrackCache.
End Qz4189.

Module Qz418a.
Import Qz1a98.
Import Qz3169.
Import Qz30e6.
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
Import SourceSemantics.
Import asm.
Import Qz18b7 Qz208a Qz28ac Qz47c Qz2064 Qz2dc Qz274 Qz207 Qz26 Qz13d6 Qzd6c Qzf58 Qz70 Qz2c4 Qz2df Qz2ef Qz7ca Qzeb Qz31cf Qz3217 Qz2ea5 Qz32c1 Qz32c3 Qz32bc Qz31a4 Qz32bb Qz31a3 Qz1e3 Qz6f.
Import Qz31ce Qz31cd Qza12 Qz31cc Qz1cd5 Qz21cc.
Import Qzd80 Qz1ae5 Qz1b7f Qz1c6d Qz22cc Qz276c Qz2947 Qz2948 Qz1f71 Qzd77 Qz12c Qz47d Qz190f Qz1622 Qz13e7 Qz13eb Qz33d Qzf5c Qz174c Qz45e Qz202 Qz96 Qz206 Qz136 Qz1b20 Qz36a Qzd9f Qz483 Qz281 Qz351 Qz1e Qz13b8 Qz1c5b Qz1c6b Qzf0e Qz1d0 Qz130e Qza0 Qz2ea4 Qz2ec3 Qz2ec5 Qz307d Qz32ce Qz3084 Qz3098 Qz30a1 Qz308a Qz3081 Qz2ec7 Qz3095 Qz3072 Qz31d5 Qz309d Qz309f Qz32cd Qz32c4 Qz3064 Qz2ec2 Qz30e5 Qz30e6 Qz980 Qzf Qz15 Qz352 Qza01 Qz981 Qz1b1f Qz18b3 Qz9b.
Import SourceSemantics.
Import HostMemory.
Import extra.
Import list.
Import pan_commonProps.
Import Qz1cd5 Qz2118 Qz1a70 Qzd77 Qz12c Qz1935 Qz207 Qz36a Qzd6c Qzf58 Qz70 Qz1934 Qz1c4a Qza0 Qza1 Qz3060 Qz2e75 Qz2e9f Qz30e1 Qz3062 Qz1ba7 Qz1b21 Qzd8d Qzd81 Qz819 Qza12 Qz1a0.
Import Qz2ea5.
Import Qz1f6e.
Import Qz1dcb Qz9b0 Qz3b97 Qz474 Qzf5c Qz31a4 Qz32c3 Qz31cd Qz30e2 Qz3da8.
Import Qzd.
Import Qz257.
Import Qz37d.
Import Qzc4.
Import Qz342.
Import Qz40c8 Qz403f Qz4189 Qz417f.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation finish_code:=(function_body guestFn_finish_child).
(** * finish_child at a loop head, without premises about its own state *)
Example finish_initialized:
before_cut tail_marker ProofBatch0086.Qz1dcb.journal_entry_mark ProofBatch0086.Qz1dcb.before_journal_name finish_code=false.
Proof. vm_compute;reflexivity. Qed.
(** ** The record of a frame that returns to a parent *)
Lemma root_never_finishes input ctxt s0 k (head x site en:S) rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
rollback_heads_from start 1 ->reached Qz15.entry_call start driver head ->Qzf58.driver_prefix head x ->
enters_loop frame_guard x=true ->2<=clock x ->
reached Qz15.entry_call start frame_iteration(dec_clock x) ->
FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->gas_cell x rec 16=panSem.Word(n2w 0) ->w2n heap_limit<=w2n(rec+n2w 16)%w ->
follows_route finish_edges frame_iteration(dec_clock x)finish_invocation site ->
child_run finish_invocation site Qz33d.finish_body en ->False.
Proof.
intros D start Layout At Pre On Late Iter Cur Tag High Route Edge.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
destruct(cleanup_route_test (dec_clock x) site(proj1 Mx)Route)as(mid & ep & Sel & Same & Epi & Kind & Frame).
pose proof(epilogue_high_from_heads input ctxt s0 k 1 head x _ en(rec+n2w 16)%w D Layout At Pre On Late Iter Route Edge High)as Keep.
assert(Fe:state_frame en=state_frame ep)by(rewrite<-Frame;inversion Edge;subst;reflexivity).
assert(Mid:mapped mid)by(change(mapped(state_frame mid));rewrite Same;exact Mx).
assert(CurE:FLOOKUP(globals ep)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite(run_keeps_key _ _ (proj2 active_writer_table)(Qz47d.epilogue_call,mid)(proj1 Mid)eq_refl _ _ Epi).
change(FLOOKUP(globals(state_frame mid))(strlit "cur_cont")=Some(ValWord rec));rewrite Same;exact Cur. }
assert(TagE:gas_cell ep rec 16=panSem.Word(n2w 0)).
{ unfold gas_cell;change(memory(state_frame ep)(rec+n2w 16)%w=panSem.Word(n2w 0));rewrite<-Fe.
change(memory en(rec+n2w 16)%w=panSem.Word(n2w 0));rewrite Keep;exact Tag. }
unfold kind_test in Kind;cbn[eval]in Kind.
destruct(eval ep(gas_load(strlit "cur_cont")16))as[[[v]| | ]|]eqn:Read;try discriminate Kind.
pose proof(read_cell_word ep _ _ _ (gas_address_eval ep _ rec 16 CurE)Read)as Cell.
change(gas_cell ep rec 16=panSem.Word v)in Cell;rewrite TagE in Cell;injection Cell as <-.
vm_compute in Kind;discriminate Kind.
Qed.
Theorem finish_round input ctxt s0 k lower (en:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w 2701131776 ->rollback_heads_from start 1 ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
finish_from_head start en ->late_run lower finish_code en ->cheap_destroys finish_code en.
Proof.
intros D start Base Layout U P(head & x & site & bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & Hd & Pre & On & Tx & Route & Edge & Frame & Geo & Bank & Keys & Packet & Journal & Chains)LateEn.
assert(Ms:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Hd(buffer_prefix_reached head x Pre))as Site.
pose proof(path_mapped _ _ _ _ Ms Site)as M.
destruct(Qz2df.frame_loop_enter _ On)as(w & G & Pos & Cl).
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ w G Pos Cl))as Iter.
pose proof(reached_child _ _ _ _ _ _(Qz50f.route_reaches _ _ _ _ _ Route)Edge)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Iter Visit)as Root.
destruct(cleanup_route_test(dec_clock x)site(proj1 M)Route)as(mid & ep & Sel & Mid0 & Call & _ & Fs).
assert(End:state_frame en=state_frame ep)by(rewrite Frame;exact Fs).
assert(Mid:state_frame mid=state_frame x)by exact Mid0.
pose proof Geo as(B & L & Bo & Arr & _).
assert(After:w2n log+journal_bytes<=w2n tx)by lia.
pose proof Bank as(child & rec & tail & root & stack & Ex & N & Spill & _).
pose proof(proj1 Ex)as(E & R & _).
assert(Chain:current_chain x child rec tail)by exact(conj E(conj R Spill)).
pose proof(executing_stack_floor _ _ _ Ex)as RecLow;change(2952790016<=w2n rec)in RecLow.
pose proof(proj1(proj1(nested_frame_geometry _ _ _ N)))as Fc.
pose proof(proj1(proj2(proj1(nested_frame_geometry _ _ _ N))))as RecEnd.
pose proof Fc as(Fl & Roof & _);change(2952790016<=w2n child)in Fl;change(w2n child+280<=2965299200)in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
destruct tail as[|(parent,prev)rest].
{ exfalso;inversion Spill as[? ? Tag|? ? ? ? ? ? ? ? ? Bad];subst;[|inversion Bad].
refine(root_never_finishes input ctxt s0 k head x site en rec D Layout Hd Pre On Tx Iter R Tag _ Route Edge).
change(w2n heap_limit)with 2952790016;rewrite frame_slot_offset by lia;lia. }
pose proof(nested_records_above _ _ _ _ _ N)as Older.
pose proof(proj2(Older parent prev(or_introl eq_refl)))as Fr.
pose proof(proj1(Older parent prev(or_introl eq_refl)))as Above.
destruct Packet as(Full & Floor & Own & Order).
pose proof Journal as(Rt & Low & _ & _ & Warm & _ & Links & Jx).
(* the journal of the parked frames, read off the directory of the storage tables *)
assert(Ready:parked_journal x((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first).
{ destruct(packet_owner_reserved start x bs tx msg fence first Full Floor Own)as((_ & Rs) & _).
destruct(Chains child rec _ Chain)as(_ & _ & _ & address & lo & prior & LowP & State & FloorP & Gap).
pose proof(Rs child rec _ Chain)as All.
refine(registered_parked x _ bs pl rows n bo arr tx log buf address msg fence first lo prior State FloorP _ _).
- refine(reserved_chain_sub _ _ _ _ _ _ _ _ All _);intros p I;now right.
- intros hp q Hp Rq Reg b len c kk Watch Seg.
apply(Gap hp q Hp Rq Reg b len c kk);[|exact Seg].
destruct Watch as[(_ & p & r & I & Rel)|Cache];[left|now right].
split;[exact All|exists p,r;split;[now right|left;exact Rel]]. }
destruct(pop_epilogue_call start x mid ep en child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor
M Chain Full Own Fr ltac:(change(2952790016<=w2n prev);lia) (fun p r I=>proj2(Older p r(or_intror I))) Links Geo Mid Call End (fun _ _ _ _ _ _=>Ready))as(_ & LinksEn & Move & _ & High & _).
(* the bundle of the tables, carried through the epilogue *)
destruct(pop_storage_seed input ctxt s0 k x child rec _ bs pl rows n bo arr tx log buf msg fence first
D Site Chain ltac:(lia) (conj Full(conj Floor(conj Own(conj Order Chains)))))as(ws & kb & Work & _ & Old).
destruct(pin_bundle bs pl rows n bo arr tx log buf msg fence first ws kb _ x Old)as(tag & Seed).
assert(Mm:mapped mid)by(change(mapped(state_frame mid));rewrite Mid;exact M).
pose proof(Qz31ce.pinned_frame tag x mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Mid Seed)as S1.
destruct(epilogue_snapshot tag mid ep bs pl rows n bo arr tx log buf msg fence first floor ws kb _
Mm (caller_table_links_frame x mid Mid Links) Geo Call S1)as(S2 & _).
pose proof(Qz31ce.pinned_frame tag ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After End S2)as S3.
pose proof High as(Mem & Names & _).
assert(EntryKey:payment_saved_key bs tx msg fence first en child rec).
{ intros Tag pm Field.
assert(KeepR:forall i,i<=40 ->gas_cell en rec i=gas_cell x rec i).
{ intros i Small;unfold gas_cell;apply Mem;change(w2n heap_limit)with 2952790016;rewrite frame_slot_offset by lia;lia. }
rewrite KeepR in Tag,Field by lia.
destruct(Keys child rec _ Chain child rec(or_introl eq_refl)Tag pm Field)as(key & Cell & AboveKey & Held).
exists key;split;[|exact(conj AboveKey(created_key_keep x en bs tx msg fence first key Move Held))].
unfold gas_cell;rewrite Mem;[exact Cell|change(w2n heap_limit)with 2952790016;lia]. }
(* the start of the attempt *)
destruct ProofBatch0086.Qz1dcb.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 Ms) Good finish_initialized Root)as(q & dd & Q & Init & Path).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 Ms) Init Q)as In0;rewrite unique_initialized_tail in In0;destruct In0 as[<-|[]].
refine(finish_destroys_any tag input ctxt s0 k dd lower en child rec bs pl rows n bo arr tx log buf msg fence first ws kb _
D Base U P Init Path B After Work _ _ _ Fc LinksEn EntryKey LateEn S3).
- exact(creation_journal_reached frame_iteration(dec_clock x)_ en log(proj1 M)ltac:(split;reflexivity)Visit Jx).
- rewrite Names by(cbn;tauto);exact R.
- unfold active_child;rewrite Names by(cbn;tauto);exact E.
Qed.
End Qz418a.

Module Qz418b.
Import Qz334e.
Import Qz3302 Qz32fb Qz2b8d Qz3300 Qz30e2 Qz3310.
Import BBCopy Qz30c.
Import Qz1e3 Qza0 Qz2faa.
Import Qz3349.
Import Qz3348.
Import Qz332e.
Import Qz32e3.
Import Qz265b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qzd80 Qz1f62 Qz20af Qz20b0 Qz1f71 Qzd77 Qzf1f Qz47c Qz47d Qzb Qz190f Qz474 Qz45e Qz200 Qz206 Qz207 Qzd9f Qz1923 Qz70 Qz1e Qz2c4 Qz2df Qz7ca Qz1928 Qz2008 Qz1ee8 Qz1b41 Qz1d0 Qza1 Qz3060 Qz31f3 Qz3216 Qz3043 Qz2ea6 Qz3212 Qz3217 Qz2ea5 Qz2eae Qz3040 Qz30e1 Qz31ec Qz3218 Qz31f1 Qz3050 Qz3052 Qz2db5 Qz18bb Qz1e33 Qz782 Qzf20 Qzf Qzd44 Qz15 Qz352 Qza01 Qz18b3.
Import Qz32bb Qz3020 Qz3292.
Import Qz208a Qz32da.
Import Qz32e0 Qz31a3 Qz31a2.
Import Qz334f Qz32ff Qz32e1 Qz9b Qz26 Qz20b7 Qz20b2 Qz2119 Qzf58 Qz2ef.
Import Qzd Qzd81 Qz3361 Qz3362 Qz3363 Qz3365 Qz3366 Qz3368 Qz336d Qz338a Qzd6c.
Import Qz338b Qz338c Qz13d6.
Import Qz2ea4.
Import Qz338d.




Import ffi.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qz9b Qz136.
Import Qz1b1a Qz1b20 Qz3019 Qz204d.
Import Qz2064 Qz475.


Import Qz1029.
Import Qz202 Qz13ba Qz1f62 Qz13b8 Qz36a.
Import Qz22 Qz1f Qz33d Qz47d Qz8a Qzf7a Qz7ad.
Import Qz351 Qzf63 Qz50f Qz1ebd Qzf5c.
Import Qzf61 Qzf62 Qz474 Qz18b3 Qz280 Qz2de Qz143.
Import Qz18bb Qz1011 Qz13b7 Qz13b6 Qz32e0.
Import Qz3081 Qz307d Qz3018 Qz3786 Qz3787 Qz3788 Qz1a98.
Import Qz2207 Qz1a99 Qz3017 Qz378d Qz1989 Qz3040 Qz378a.
Import Qz334f Qz3215 Qz338d Qz3541 Qz353f.
Import Qz353b Qz353c Qz378e.
Import Qz30c Qza01 Qz20e8.
Import Qz2744.
Import Qz20f6 Qz20f5 Qzd6c.
Import Qz20d7 Qz2746 Qz20cf Qz20d2 Qz20f2 Qz20ec Qz20f1.

Import Qz20bf.

Import Qzb.
Import Qzd77.

Import Qz206.
Import Qzfa.

Import Qz207.
Import Qz1c19 Qzaf Qz7cd Qz13d6.
Import Qz2083 Qz20d0 Qz1ae5 Qz120c Qzf33 Qz1b2b Qz200.
Import Qz1c25 Qz1bd9 Qz1c23 Qz1429 Qz4c7 Qz1c07 Qzf0e Qze74.
Import Qz1c2c Qz1c8c Qz1a0 Qz1ce7 Qzf30 Qzdff.
Import Qz2084 Qz1cb2 Qz45e Qz1ce8.
Import Qz20e4 Qz20b0 Qz20af Qz352 Qz121b Qz11e9 Qz199c Qz1928 Qz207e Qzf58 Qz2df Qz274 Qz70 Qz203 Qzc4 Qz1925 Qz774.
Import Qz274d Qzc46 Qz130e.
Import Qza02 Qz9b0 Qz9af Qz2c1 Qz1719 Qzcbd Qz9fb Qz342 Qz2e78 Qz846 Qz31a4.
Import Qz20b7 Qz20b2.

Import Qz2014 Qz12c Qzd Qz257 Qz4f8 Qz788 Qz125c Qz33e Qz2e6 Qz362 Qz37d Qz13c3 Qz96 Qz37c Qz13c4 Qzd9f Qzfc5 Qz1eec Qz2010 Qzede Qz1cb9 Qz2012 Qz377 Qz483 Qz95b Qz2c4 Qz1ba0 Qz3ba Qz197c Qz2ef Qzeb Qz36b Qz78f Qz200a Qz2008 Qz1b4a Qz375 Qz1c62 Qz1ee8 Qz11bf Qzda3 Qzee1 Qz1dd Qz1b41 Qz95c Qz1d0 Qza0 Qz1930 Qz312 Qz1b3c Qz782 Qz1e3 Qz6f Qz11ad Qzda0 Qz1c64 Qz1b3b Qzee5 Qz13c7 Qz95d Qz1e2 Qzc7 Qz787.
Import Qz2faa Qz2f9a Qz209e Qz2098 Qz1f71 Qz45f Qz13e3 Qz26 Qz2f9c Qz1e Qz7ca Qz3049 Qzf Qz3024 Qz15 Qz2f91 Qz2f99 Qz2fb3 Qz2fb4 Qz2fc5 Qz2fc9 Qz2f41 Qz2f43 Qz2f5c Qz2f80 Qz2f8d Qz2f8e.
Import Qz301f.
Import Qz31a5 Qz3020 Qz304a Qz2018 Qz1feb Qz780 Qz1f72 BBPc Qz201d BBJump BBSwap Qz2023 Qz2025 Qz2027 Qz2028 Qz202a BBCopy Qz2088 Qz208a Qzfc2 Qz1e33 Qz111c Qz13e8 Qz31a7 Qz31a8.
Import Qz3ba0 Qz3b99 Qz365f Qz378c Qz378b Qz378f Qz31a6 Qz3a9f Qz365d Qz20b3 Qz20eb Qz2119.
Import panSem.
Import Qz3ba1.
Import Qz87e.
Import Qz304b.
Import Qz417f Qz2e32 Qz2e33 Qz3f6c Qz3f6d Qz784 Qz87a Qz26 Qz1e.
Open Scope N_scope.
Local Abbreviation finish_code:=(function_body guestFn_finish_child).
Import Qz418a Qz4007 Qz403f Qz40c8.
Local Opaque evaluate guest_table guestAst evaluate_decls.

(** * finish_child in the covered runs: every entry of destroy_storage has the price *)
Lemma run_clock {F}p(s:state 64 F)r t:evaluate(p,s)=(r,t) ->clock t<=clock s.
Proof. exact(evaluate_clock p s r t). Qed.
Lemma late_start {F}lower p(s:state 64 F):late_run lower p s ->lower<=clock s.
Proof. intro L;destruct(evaluate(p,s))as[r t]eqn:E;pose proof(L r t E);pose proof(run_clock p s r t E);lia. Qed.
Lemma late_everywhere d s0 k:ends_late d s0 k ->forall p s,reached Qz15.entry_call(set_clock k s0)p s ->late_run d p s.
Proof. intros E p s At r t Run;exact(late_exit d s0 k p s r t E At Run). Qed.
Definition covered_ground input ctxt s0 k:Prop:=let start:=set_clock k s0 in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 /\code start=guest_table /\base_addr start=n2w 2701131776 /\
unpaired_releases_from Qz15.entry_call start 1 /\saved_pair_words Qz15.entry_call start 1 /\rollback_heads_from start 1.
Theorem covered_ground_holds:covered_starts(fun input ctxt s0 k=>covered_ground input ctxt s0 k).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ covered_facts covered_histories))).
intros input ctxt s0 k (D & Facts & Meter & _);unfold covered_ground;cbv zeta.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock k s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U0 & P0).
destruct(raised_transaction_cut _ _ _ U0 P0)as(U & P).
destruct(proj2 Meter 0 U P)as(_ & _ & Heads & _).
exact(conj D(conj(proj1 M)(conj B(conj U(conj P Heads))))).
Qed.
Theorem finish_covered:covered_starts(fun _ _ s0 k=>ends_late 3 s0 k ->
forall en,reached Qz15.entry_call(set_clock k s0)finish_code en ->cheap_destroys finish_code en).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_ground_holds finish_heads)).
intros input ctxt s0 k ((D & _ & B & U & P & Heads) & Entries)E en At.
pose proof(late_everywhere 3 s0 k E _ en At)as L.
pose proof(late_start _ _ _ L)as T.
refine(finish_round input ctxt s0 k 1 en D B Heads U P(Entries en At ltac:(lia))_).
intros r t Run;pose proof(L r t Run);lia.
Qed.
End Qz418b.

Module Qz418c.
Import Qz334e.
Import Qz3302 Qz32fb Qz2b8d Qz3300 Qz30e2 Qz3310.
Import BBCopy Qz30c.
Import Qz1e3 Qza0 Qz2faa.
Import Qz3349.
Import Qz3348.
Import Qz332e.
Import Qz32e3.
Import Qz265b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qzd80 Qz1f62 Qz20af Qz20b0 Qz1f71 Qzd77 Qzf1f Qz47c Qz47d Qzb Qz190f Qz474 Qz45e Qz200 Qz206 Qz207 Qzd9f Qz1923 Qz70 Qz1e Qz2c4 Qz2df Qz7ca Qz1928 Qz2008 Qz1ee8 Qz1b41 Qz1d0 Qza1 Qz3060 Qz31f3 Qz3216 Qz3043 Qz2ea6 Qz3212 Qz3217 Qz2ea5 Qz2eae Qz3040 Qz30e1 Qz31ec Qz3218 Qz31f1 Qz3050 Qz3052 Qz2db5 Qz18bb Qz1e33 Qz782 Qzf20 Qzf Qzd44 Qz15 Qz352 Qza01 Qz18b3.
Import Qz32bb Qz3020 Qz3292.
Import Qz208a Qz32da.
Import Qz32e0 Qz31a3 Qz31a2.
Import Qz334f Qz32ff Qz32e1 Qz9b Qz26 Qz20b7 Qz20b2 Qz2119 Qzf58 Qz2ef.
Import Qzd Qzd81 Qz3361 Qz3362 Qz3363 Qz3365 Qz3366 Qz3368 Qz336d Qz338a Qzd6c.
Import Qz338b Qz338c Qz13d6.
Import Qz2ea4.
Import Qz338d.




Import ffi.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qz9b Qz136.
Import Qz1b1a Qz1b20 Qz3019 Qz204d.
Import Qz2064 Qz475.


Import Qz1029.
Import Qz202 Qz13ba Qz1f62 Qz13b8 Qz36a.
Import Qz22 Qz1f Qz33d Qz47d Qz8a Qzf7a Qz7ad.
Import Qz351 Qzf63 Qz50f Qz1ebd Qzf5c.
Import Qzf61 Qzf62 Qz474 Qz18b3 Qz280 Qz2de Qz143.
Import Qz18bb Qz1011 Qz13b7 Qz13b6 Qz32e0.
Import Qz3081 Qz307d Qz3018 Qz3786 Qz3787 Qz3788 Qz1a98.
Import Qz2207 Qz1a99 Qz3017 Qz378d Qz1989 Qz3040 Qz378a.
Import Qz334f Qz3215 Qz338d Qz3541 Qz353f.
Import Qz353b Qz353c Qz378e.
Import Qz30c Qza01 Qz20e8.
Import Qz2744.
Import Qz20f6 Qz20f5 Qzd6c.
Import Qz20d7 Qz2746 Qz20cf Qz20d2 Qz20f2 Qz20ec Qz20f1.

Import Qz20bf.

Import Qzb.
Import Qzd77.

Import Qz206.
Import Qzfa.

Import Qz207.
Import Qz1c19 Qzaf Qz7cd Qz13d6.
Import Qz2083 Qz20d0 Qz1ae5 Qz120c Qzf33 Qz1b2b Qz200.
Import Qz1c25 Qz1bd9 Qz1c23 Qz1429 Qz4c7 Qz1c07 Qzf0e Qze74.
Import Qz1c2c Qz1c8c Qz1a0 Qz1ce7 Qzf30 Qzdff.
Import Qz2084 Qz1cb2 Qz45e Qz1ce8.
Import Qz20e4 Qz20b0 Qz20af Qz352 Qz121b Qz11e9 Qz199c Qz1928 Qz207e Qzf58 Qz2df Qz274 Qz70 Qz203 Qzc4 Qz1925 Qz774.
Import Qz274d Qzc46 Qz130e.
Import Qza02 Qz9b0 Qz9af Qz2c1 Qz1719 Qzcbd Qz9fb Qz342 Qz2e78 Qz846 Qz31a4.
Import Qz20b7 Qz20b2.

Import Qz2014 Qz12c Qzd Qz257 Qz4f8 Qz788 Qz125c Qz33e Qz2e6 Qz362 Qz37d Qz13c3 Qz96 Qz37c Qz13c4 Qzd9f Qzfc5 Qz1eec Qz2010 Qzede Qz1cb9 Qz2012 Qz377 Qz483 Qz95b Qz2c4 Qz1ba0 Qz3ba Qz197c Qz2ef Qzeb Qz36b Qz78f Qz200a Qz2008 Qz1b4a Qz375 Qz1c62 Qz1ee8 Qz11bf Qzda3 Qzee1 Qz1dd Qz1b41 Qz95c Qz1d0 Qza0 Qz1930 Qz312 Qz1b3c Qz782 Qz1e3 Qz6f Qz11ad Qzda0 Qz1c64 Qz1b3b Qzee5 Qz13c7 Qz95d Qz1e2 Qzc7 Qz787.
Import Qz2faa Qz2f9a Qz209e Qz2098 Qz1f71 Qz45f Qz13e3 Qz26 Qz2f9c Qz1e Qz7ca Qz3049 Qzf Qz3024 Qz15 Qz2f91 Qz2f99 Qz2fb3 Qz2fb4 Qz2fc5 Qz2fc9 Qz2f41 Qz2f43 Qz2f5c Qz2f80 Qz2f8d Qz2f8e.
Import Qz301f.
Import Qz31a5 Qz3020 Qz304a Qz2018 Qz1feb Qz780 Qz1f72 BBPc Qz201d BBJump BBSwap Qz2023 Qz2025 Qz2027 Qz2028 Qz202a BBCopy Qz2088 Qz208a Qzfc2 Qz1e33 Qz111c Qz13e8 Qz31a7 Qz31a8.
Import Qz3ba0 Qz3b99 Qz365f Qz378c Qz378b Qz378f Qz31a6 Qz3a9f Qz365d Qz20b3 Qz20eb Qz2119.
Import panSem.
Import Qz3ba1.
Import Qz87e.
Import Qz304b.
Import Qz31c9.
Import Qz31a0.
Import Qz31c0.
Import Qz170e.
Import Qz248.
Import Qz12dc.
Import Qz417f Qz2e32 Qz2e33 Qz3f6c Qz3f6d Qz784 Qz87a Qz26 Qz1e.
Import Qz169f.
Import Qz200 Qz202 Qz206 Qz203 Qzf5b Qz2df.
Import Qz4180 Qz4181 Qz4187 Qz4188 Qz418b.
Open Scope N_scope.
Local Abbreviation finish_code:=(function_body guestFn_finish_child).
Import Qz418a Qz4007 Qz403f Qz40c8.
Local Opaque evaluate guest_table guestAst evaluate_decls.

(** * The rounds of the covered runs: destroy_storage inside frame_iteration *)
(** ** At a stopped head the round does not dispatch *)
Theorem stopped_rounds:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
forall head x,reached Qz15.entry_call start driver head ->done_word head ->Qzf58.driver_prefix head x ->enters_loop frame_guard x=true ->2<=clock x ->
x=initial_frames head).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ covered_facts covered_histories))).
intros input ctxt s0 k (D & Facts & Meter & _);cbv zeta;intros head x Hd Done Pre On Late.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
set(start:=set_clock k s0)in *.
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order start M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U0 & P0).
destruct(raised_transaction_cut _ _ _ U0 P0)as(U & P).
destruct(proj2 Meter 0 U P)as((_ & Inside) & _ & Layout & _).
destruct(Inside(N.le_0_l _))as(_ & Setters & Auth & _).
assert(Roots:driver_roots_from start(0+1))
by(intros s L R;exact(payment_root_at_timed_exited input ctxt s0 k(0+1)D (setter_tables_next _ _ Setters)
(proj1(completed_authorizations_up start 0 (0+1) ltac:(lia) Auth)) (proj1 Meter _ U P) U P s ltac:(lia)R)).
exact(proj2(stopped_head_first input ctxt s0 k 0 head x D U P Roots Layout Hd Done Pre On ltac:(lia))).
Qed.
Lemma gas_load_word {F}(s:state 64 F)key off base val:FLOOKUP(globals s)key=Some(ValWord base) ->eval s(gas_load key off)=Some val ->
exists w,val=ValWord w /\gas_cell s base off=panSem.Word w.
Proof.
intros H E.
assert(A:eval s(Op asm.Add[Var Global key;panLang.Const(n2w off)])=Some(ValWord(base+n2w off)%w))by exact(gas_address_eval s key base off H).
assert(W:exists w,val=ValWord w).
{ change(eval s(panLang.Load One(Op asm.Add[Var Global key;panLang.Const(n2w off)]))=Some val)in E.
cbn[eval]in E;repeat match type of E with context[match ?c with _=>_ end]=>destruct c eqn:?;try discriminate E end.
cbn in E;repeat match type of E with context[match ?c with _=>_ end]=>destruct c eqn:?;try discriminate E end.
injection E as <-;match goal with |-exists w,Val ?m=_=>let q:=fresh in destruct m as[q];exists q;reflexivity end. }
destruct W as(w & ->);exists w;split;[reflexivity|exact(read_cell_word s _ _ _ A E)].
Qed.
Lemma stopped_no_dispatch {F}(head h:state 64 F):done_word head ->state_frame h=state_frame head ->eval h stop_test=Some(ValWord(n2w 0)) ->False.
Proof.
intros(rec & Cur & Cell)Eq E.
assert(Eg:globals h=globals head)by exact(f_equal(@globals 64 _)Eq).
change(gas_cell(state_frame head)rec 32=panSem.Word(n2w 1))in Cell;rewrite<-Eq in Cell;change(gas_cell h rec 32=panSem.Word(n2w 1))in Cell.
rewrite<-Eg in Cur.
change stop_test with(Cmp NotEqual(gas_load(strlit "cur_cont")32)(panLang.Const(n2w 0:word 64)))in E.
cbn[eval]in E;destruct(eval h(gas_load(strlit "cur_cont")32))as[v|]eqn:V;[|discriminate E].
pose proof(gas_load_word h(strlit "cur_cont")32 rec v Cur V)as G.
destruct G as(w & -> & G);rewrite Cell in G;injection G as <-.
injection E as E;vm_compute in E;discriminate E.
Qed.
(** ** The place of an opcode in a round *)
Definition opcode_place(start head x s h:state 64 HostMemory.HostMemory)(op:prog 64)(k:N):Prop:=
reached Qz15.entry_call start driver head /\~done_word head /\Qzf58.driver_prefix head x /\enters_loop frame_guard x=true /\2<=clock x /\
reached Qz15.entry_call start frame_dispatch_call s /\state_frame s=state_frame x /\eval s frame_opcode_fetch=Some(ValWord(n2w k)) /\
reached frame_dispatch_call s op h /\state_frame h=state_frame s.
Definition opcode_cheap(f:funname)(k:N):Prop:=covered_starts(fun _ _ s0 r=>ends_late 3 s0 r ->
forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof f)k ->cheap_destroys(bodyof f)h).
Theorem destruct_covered:opcode_cheap(strlit "op_selfdestruct")255.
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_ground_holds loop_head_targets)).
intros input ctxt s0 k ((D & _ & _ & U & P & _) & Targets)E head x s h (Hd & Open & Pre & On & Late & Site & Begin & Fetch & Hit & Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & O & Ta).
refine(destruct_round input ctxt s0 k 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin Fetch _ Hit Eq).
intros r t Run;pose proof(late_everywhere 3 s0 k E _ s Site r t Run);lia.
Qed.
(** ** All rounds *)
Definition launch_codes:list(funname*N):=[(strlit "op_create",240);(strlit "op_call",241);(strlit "op_callcode",242);(strlit "op_delegatecall",244);(strlit "op_create2",245);(strlit "op_staticcall",250)].
Definition round_names:list funname:=strlit "finish_child"::strlit "op_selfdestruct"::map fst launch_codes.
(** The functions that reach destroy_storage without a call of one of these *)
Definition destroy_users:list funname:=[strlit "attempt_l1"; strlit "attempt_l2"; strlit "attempt_l3"; strlit "attempt_l4"; strlit "attempt_l5"; strlit "attempt_l6"; strlit "attempt_l7"; strlit "clear_account_preserving_balance"; strlit "create_ether"; strlit "create_finish"; strlit "depth0_prepare"; strlit "destroy_account"; strlit "destroy_storage"; strlit "execute_block"; strlit "frame_prologue"; strlit "frame_start"; strlit "generic_call"; strlit "generic_create"; strlit "increment_nonce"; strlit "main"; strlit "modify_state_commit"; strlit "move_ether"; strlit "process_checked_system_transaction"; strlit "process_create_message"; strlit "process_general_purpose_requests"; strlit "process_message"; strlit "process_message_call"; strlit "process_transaction"; strlit "process_unchecked_system_transaction"; strlit "process_withdrawals"; strlit "run_attempt"; strlit "set_account_balance"; strlit "set_code"; strlit "set_delegation"; strlit "start_child"; strlit "verify_stateless_new_payload"].
Definition round_allow f:=negb(in_list destroy_users f).
Lemma covered_list {A}(Q:A ->InputBlob ->_ ->_ ->_ ->Prop)l:List.Forall(fun c=>covered_starts(Q c))l ->
covered_starts(fun input ctxt s0 k=>forall c,List.In c l ->Q c input ctxt s0 k).
Proof.
induction l as[|c l IH];intro All.
- refine(covered_map _ _ _ covered_setup);intros input ctxt s0 k _ c [].
- apply List.Forall_cons_iff in All as[H T];refine(covered_map _ _ _(covered_both _ _ H(IH T))).
intros input ctxt s0 k [Here Rest] d [<-|I];[exact Here|exact(Rest d I)].
Qed.
Example round_codes_checked:List.forallb(fun c=>round_check(fst c)(snd c))((strlit "op_selfdestruct",255)::launch_codes)=true.
Proof. vm_compute;reflexivity. Qed.
Example round_names_checked:forallb(through_entry round_names destroy_mark round_allow)(functions guestAst)=true /\excludes_site destroy_mark round_allow frame_iteration=true.
Proof. split;vm_compute;reflexivity. Qed.
Lemma named_code f:named round_names f=true ->f=strlit "finish_child" \/exists k,List.In(f,k)((strlit "op_selfdestruct",255)::launch_codes).
Proof.
intro N;unfold named in N;apply List.existsb_exists in N as(g & I & E);apply bool_decide_spec in E;subst g.
destruct I as[<-|I];[left;reflexivity|right].
unfold round_names,launch_codes in I;cbn[List.map fst List.In]in I;repeat destruct I as[<-|I];try contradiction;eexists;cbn[List.In launch_codes];eauto 12.
Qed.
Lemma entry_code {F}(s:state 64 F)f args b ls rt:code s=guest_table ->Qz1d0.entry_call s f args b ls rt ->b=bodyof f.
Proof. intros C E;pose proof(Qz125c.entry_body _ _ _ _ _ _ C E)as B;first[exact B|exact(eq_sym B)]. Qed.
(** The premise is part 3: the six launch opcodes at a place of a round. *)
Theorem rounds_cheap:List.Forall(fun c=>opcode_cheap(fst c)(snd c))launch_codes ->
covered_starts(fun _ _ s0 k=>ends_late 3 s0 k ->forall h,reached Qz15.entry_call(set_clock k s0)frame_iteration h ->cheap_destroys frame_iteration h).
Proof.
intro Launch.
assert(Seven:List.Forall(fun c=>opcode_cheap(fst c)(snd c))((strlit "op_selfdestruct",255)::launch_codes))by(constructor;[exact destruct_covered|exact Launch]).
pose proof(covered_list(fun c _ _ s0 r=>ends_late 3 s0 r ->forall head x s h,opcode_place(set_clock r s0)head x s h(bodyof(fst c))(snd c) ->cheap_destroys(bodyof(fst c))h)
_ Seven)as All.
refine(covered_map _ _ _(covered_both _ _ covered_ground_holds(covered_both _ _ stopped_rounds(covered_both _ _ finish_covered All)))).
intros input ctxt s0 r ((D & C0 & _) & Stopped & Finish & Codes)E h At.
set(start:=set_clock r s0)in *.
destruct(reached_iteration_prefix start h C0 At)as(head & x & Hd & Pre & On & Eh).
assert(Ch:code h=guest_table)by exact(reach_code start _ _ h C0 At).
assert(Late:2<=clock x).
{ pose proof(late_start _ _ _(late_everywhere 3 s0 r E _ h At))as L;rewrite Eh in L;change(3<=clock x-1)in L;lia. }
refine(cheap_through round_names round_allow frame_iteration h(proj1 round_names_checked)(proj2 round_names_checked)Ch _).
intros f c y args b ls rt N Ac Here En.
assert(Cy:code y=guest_table)by exact(reach_code h _ _ y Ch Ac).
pose proof(entry_code y f args b ls rt Cy En)as Eb.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Ac Here En)as Ent.
destruct(named_code f N)as[->|(k & I)].
- assert(Fb:bodyof(strlit "finish_child")=finish_code)by(vm_compute;reflexivity).
rewrite Fb in Eb;subst b;exact(Finish E _(reached_trans _ _ _ _ _ _ At Ent)).
- subst b;pose proof(proj1(List.forallb_forall _ _)round_codes_checked(f,k)I)as Ck.
destruct(opcode_from_round f k h y c args (bodyof f) ls rt Ck Ch Ac Here En)as(pc & Site & Stop & Fetch & Hit & Eq).
refine(Codes(f,k)I E head x _ _ _).
split;[exact Hd|split].
{ intro Done;refine(stopped_no_dispatch head h Done _ Stop);rewrite Eh,(Stopped head x Hd Done Pre On Late);reflexivity. }
split;[exact Pre|split;[exact On|split;[exact Late|split;[exact(reached_trans _ _ _ _ _ _ At Site)|split;[|split;[exact Fetch|split;[exact Hit|exact Eq]]]]]]].
rewrite Eh;reflexivity.
Qed.
End Qz418c.

Module Qz418d.
Import Qz334e.
Import Qz3302 Qz32fb Qz2b8d Qz3300 Qz30e2 Qz3310.
Import BBCopy Qz30c.
Import Qz1e3 Qza0 Qz2faa.
Import Qz3349.
Import Qz3348.
Import Qz332e.
Import Qz32e3.
Import Qz265b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qzd80 Qz1f62 Qz20af Qz20b0 Qz1f71 Qzd77 Qzf1f Qz47c Qz47d Qzb Qz190f Qz474 Qz45e Qz200 Qz206 Qz207 Qzd9f Qz1923 Qz70 Qz1e Qz2c4 Qz2df Qz7ca Qz1928 Qz2008 Qz1ee8 Qz1b41 Qz1d0 Qza1 Qz3060 Qz31f3 Qz3216 Qz3043 Qz2ea6 Qz3212 Qz3217 Qz2ea5 Qz2eae Qz3040 Qz30e1 Qz31ec Qz3218 Qz31f1 Qz3050 Qz3052 Qz2db5 Qz18bb Qz1e33 Qz782 Qzf20 Qzf Qzd44 Qz15 Qz352 Qza01 Qz18b3.
Import Qz32bb Qz3020 Qz3292.
Import Qz208a Qz32da.
Import Qz32e0 Qz31a3 Qz31a2.
Import Qz334f Qz32ff Qz32e1 Qz9b Qz26 Qz20b7 Qz20b2 Qz2119 Qzf58 Qz2ef.
Import Qzd Qzd81 Qz3361 Qz3362 Qz3363 Qz3365 Qz3366 Qz3368 Qz336d Qz338a Qzd6c.
Import Qz338b Qz338c Qz13d6.
Import Qz2ea4.
Import Qz338d.




Import ffi.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qz9b Qz136.
Import Qz1b1a Qz1b20 Qz3019 Qz204d.
Import Qz2064 Qz475.


Import Qz1029.
Import Qz202 Qz13ba Qz1f62 Qz13b8 Qz36a.
Import Qz22 Qz1f Qz33d Qz47d Qz8a Qzf7a Qz7ad.
Import Qz351 Qzf63 Qz50f Qz1ebd Qzf5c.
Import Qzf61 Qzf62 Qz474 Qz18b3 Qz280 Qz2de Qz143.
Import Qz18bb Qz1011 Qz13b7 Qz13b6 Qz32e0.
Import Qz3081 Qz307d Qz3018 Qz3786 Qz3787 Qz3788 Qz1a98.
Import Qz2207 Qz1a99 Qz3017 Qz378d Qz1989 Qz3040 Qz378a.
Import Qz334f Qz3215 Qz338d Qz3541 Qz353f.
Import Qz353b Qz353c Qz378e.
Import Qz30c Qza01 Qz20e8.
Import Qz2744.
Import Qz20f6 Qz20f5 Qzd6c.
Import Qz20d7 Qz2746 Qz20cf Qz20d2 Qz20f2 Qz20ec Qz20f1.

Import Qz20bf.

Import Qzb.
Import Qzd77.

Import Qz206.
Import Qzfa.

Import Qz207.
Import Qz1c19 Qzaf Qz7cd Qz13d6.
Import Qz2083 Qz20d0 Qz1ae5 Qz120c Qzf33 Qz1b2b Qz200.
Import Qz1c25 Qz1bd9 Qz1c23 Qz1429 Qz4c7 Qz1c07 Qzf0e Qze74.
Import Qz1c2c Qz1c8c Qz1a0 Qz1ce7 Qzf30 Qzdff.
Import Qz2084 Qz1cb2 Qz45e Qz1ce8.
Import Qz20e4 Qz20b0 Qz20af Qz352 Qz121b Qz11e9 Qz199c Qz1928 Qz207e Qzf58 Qz2df Qz274 Qz70 Qz203 Qzc4 Qz1925 Qz774.
Import Qz274d Qzc46 Qz130e.
Import Qza02 Qz9b0 Qz9af Qz2c1 Qz1719 Qzcbd Qz9fb Qz342 Qz2e78 Qz846 Qz31a4.
Import Qz20b7 Qz20b2.

Import Qz2014 Qz12c Qzd Qz257 Qz4f8 Qz788 Qz125c Qz33e Qz2e6 Qz362 Qz37d Qz13c3 Qz96 Qz37c Qz13c4 Qzd9f Qzfc5 Qz1eec Qz2010 Qzede Qz1cb9 Qz2012 Qz377 Qz483 Qz95b Qz2c4 Qz1ba0 Qz3ba Qz197c Qz2ef Qzeb Qz36b Qz78f Qz200a Qz2008 Qz1b4a Qz375 Qz1c62 Qz1ee8 Qz11bf Qzda3 Qzee1 Qz1dd Qz1b41 Qz95c Qz1d0 Qza0 Qz1930 Qz312 Qz1b3c Qz782 Qz1e3 Qz6f Qz11ad Qzda0 Qz1c64 Qz1b3b Qzee5 Qz13c7 Qz95d Qz1e2 Qzc7 Qz787.
Import Qz2faa Qz2f9a Qz209e Qz2098 Qz1f71 Qz45f Qz13e3 Qz26 Qz2f9c Qz1e Qz7ca Qz3049 Qzf Qz3024 Qz15 Qz2f91 Qz2f99 Qz2fb3 Qz2fb4 Qz2fc5 Qz2fc9 Qz2f41 Qz2f43 Qz2f5c Qz2f80 Qz2f8d Qz2f8e.
Import Qz301f.
Import Qz31a5 Qz3020 Qz304a Qz2018 Qz1feb Qz780 Qz1f72 BBPc Qz201d BBJump BBSwap Qz2023 Qz2025 Qz2027 Qz2028 Qz202a BBCopy Qz2088 Qz208a Qzfc2 Qz1e33 Qz111c Qz13e8 Qz31a7 Qz31a8.
Import Qz3ba0 Qz3b99 Qz365f Qz378c Qz378b Qz378f Qz31a6 Qz3a9f Qz365d Qz20b3 Qz20eb Qz2119.
Import panSem.
Import Qz3ba1.
Import Qz87e.
Import Qz304b.
Import Qz417f Qz2e32 Qz3f6c Qz3f6d Qz784 Qz87a Qz26 Qz1e.
Import Qz206 Qz2e33 Qz418c Qz4039 Qz4024 Qz403d.
Open Scope N_scope.
Local Abbreviation finish_code:=(function_body guestFn_finish_child).
Import Qz418a Qz4007 Qz403f Qz40c8.
Local Opaque evaluate guest_table guestAst evaluate_decls.

(** * The premise of the rounds: destroy_storage inside frame_iteration, from part 3 only *)
Theorem budget_inside_late d region p n:
covered_starts(fun _ _ s0 k=>ends_late d s0 k ->forall s,reached Qz15.entry_call(set_clock k s0)region s ->reached_budget region s p n) ->budget_inside region p n.
Proof.
intro A;refine(covered_late d _ _ A _).
intros input ctxt s0 k C B s Hs x r t w At M Run N W.
pose proof(calm_reached _ _ _ _ C(reached_trans _ _ _ _ _ _ Hs At))as Cs.
refine(B(raised d s)(raised_reached d _ _ _ _ Hs)(raised d x)r(raised d t)w(raised_reached d _ _ _ _ At)M(raised_run d _ _ _ _ Run N)N _).
rewrite(raised_work _ d p x Cs);exact W.
Qed.
Example destroy_price_fits:heap_destroy_price<=destroy_given.
Proof. vm_compute;discriminate. Qed.
Theorem destroy_inside_rounds:List.Forall(fun c=>opcode_cheap(fst c)(snd c))launch_codes ->
budget_inside frame_iteration(function_body guestFn_destroy_storage)destroy_given.
Proof.
intro Launch;refine(budget_inside_late 3 _ _ _ _).
refine(covered_map _ _ _(rounds_cheap Launch)).
intros input ctxt s0 k Cheap E h At x r t w In _ Run N W.
pose proof(Cheap E h At x In r t w Run N W);pose proof destroy_price_fits;lia.
Qed.
End Qz418d.

Module Qz418e.
(* LightWarm for any result of the dispatch, copied by a script. *)
Import Classical.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import SourceAllocation.
Import Qz1cbf Qz1adb Qz478 Qz472 Qz1d2.
Import Base.
Import Qz144 Qz1f41 Qzd77.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import Qz1ac8.
Import option.
Import alist.
Import panProps.
Import Qz112 Qz1c2c.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz11c Qz0 Qz7b2 Qz1031 Qzfc9 Qz102a Qz13b Qz95.
Import list.
Import Qz122.
Import ffi.
Import Qz1700 Qz18f Qz19b Qzd5 Qzd6 Qz1ccf Qz4a1 Qzc1 Qz341 Qz1e2 Qz2ef Qz12b Qz190 Qz423 Qzda6 Qz258 Qzf7f Qz489 Qz200 Qz963 Qzf85 Qzd Qzb Qz135 Qz1d6 Qzfa Qz98 Qz129 Qz25c Qz1e Qz12c Qza0 Qz1a0 Qz26 Qz15 Qz36b Qzb4 Qz7ca Qz9b Qz1d85 Qza12 Qz822 Qz2c1 Qzf24 Qz1ccc Qzd81 Qze32 Qzf11 Qz769 Qzf20 Qz1d0 Qz24e Qzf Qz30f Qz136 Qz1f44 Qz1725 Qz1f45 Qz1cd0 Qz1a87 Qze93 Qz157f Qz95b Qz1f46.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Lemma cut_invocation_anchor_cut {ow} {F}(a u e x z:state 64 F) mark body site f args p ls rt r lower:
reached frame_dispatch_call a body e ->evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
reached(before_mark mark body)e site x ->calls_here site f args ->Qz1d0.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
lower<=clock z /\reached frame_dispatch_call a p(set_locals ls(dec_clock x)).
Proof.
intros Rd DRun Low At Here Enter Body.
destruct(reached_cut_call mark _ _ _ _ _ _ _ _ Rd At Here)as(site' & R' & H').
assert(Rp:reached frame_dispatch_call a p(set_locals ls(dec_clock x)))
by exact(reached_child _ _ _ _ _ _ R'(call_site_child x site' f args p ls rt H' Enter)).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Rp DRun Body)as Ck.
split;[lia|exact Rp].
Qed.
End Qz418e.

Module Qz418f.
(* PaidResidentFrame for any result of the dispatch, copied by a script. *)
Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.

Import SourceAllocation.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qz1cd0 Qz9a8 Qz2e9 Qz2c1 Qzd Qzb Qze93 Qz200 Qz136 Qz1ccf Qz1cce Qz1ccc Qz24e Qz26 Qz1f45 Qz208d Qz1f41 Qz1f44 Qz1f40 Qz1f46 Qz1e Qz95b Qzfa Qz11ab Qzea8 Qz1d5 Qz2ef Qz7ca Qz1dd Qz30f Qzeca Qz1d0 Qz489 Qzf2c Qza0 Qz822 Qza27 Qz205c Qz1e3 Qzd81 Qzf Qz1d85 Qzafe Qzf8b Qz15 Qz848 Qz1e2 Qz1175 Qz11aa Qz2f00. Import Qz418e.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Lemma readable_inv_anch_cut {ow} input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "get_account")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->Qz1d0.entry_call x(strlit "get_account")args p ls rt ->readable_rt(set_locals ls(dec_clock x))) ->
preserves_invocation(before_mark mark body)e(rjbL o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
assert(C0:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(cut_invocation_anchor_cut a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
assert(GS:forall x' p' ls' rt' r' z',reached(before_mark mark body)e site x' ->Qz1d0.entry_call x'(strlit "get_account")args p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock x'))=(r',z') ->
reached Qz15.entry_call start(function_body guestFn_get_account)(set_locals ls'(dec_clock x')) /\lower<=clock z' /\readable_rt(set_locals ls'(dec_clock x'))).
{ intros x' p' ls' rt' r' z' At' Enter' Body'.
destruct(cut_invocation_anchor_cut a u e x' z' mark body site _ args p' ls' rt' r' lower Rd DRun Low At' Here Enter' Body')as(Lz' & Rp').
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp'))as Mn'.
pose proof Enter' as(vs' & _ & Look' & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mn')Fn Look')as Bq;subst p'.
exact(conj(reached_trans _ _ _ _ _ _ Site Rp')(conj Lz'(Seeds x' _ ls' rt' At' Enter'))).
}
pose proof(readable_inv_light input ctxt s0 k lower(before_mark mark body)e o ev rec site args D U P Me Fe Gap Here GS
x _ ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl)as(Bz & Pz).
exact(conj Bz(conj Pz(arenas_after input ctxt s0 k lower _ z _ r D U P(reached_trans _ _ _ _ _ _ Site Rp)ga_safe ga_complete Body Fl Lz(proj2(proj2 Ix))))).
Qed.
End Qz418f.

Module Qz4190.
(* ReceiptCreateGetterBundle for any result of the dispatch, copied by a script. *)
Import Qz3169 Qz31df.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cd0 Qz21dd Qz233f Qz2276 Qz2448 Qzd77 Qz12c Qzd Qz2f31 Qz2f30 Qz2f36 Qz2f3a Qze93 Qz45e Qz200 Qz96 Qz136 Qz26 Qzd6c Qz11a8 Qz1cc6 Qz1f40 Qz1f46 Qz1e Qze13 Qz1abf Qz1abb Qz2ef Qz2f00 Qz2f29 Qz7ca Qz30f Qz1d0 Qz489 Qz130e Qz32a0 Qz31d8 Qz3033 Qz205c Qz1e3 Qzf Qz1d85 Qz15 Qz1e2 Qz31ce Qz31cd Qza12.
Import SourceSemantics Parameters.
Import extra.
Import Qz32a1. Import Qz418e Qz418f.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma creation_getter_bundle_cut {ow} sel q ws kb input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first buf site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(function_body guestFn_op_create)e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
w2n rec<=w2n q ->calls_here site(strlit "get_account")args ->
preserves_invocation(creation_prefix false)e(creation_cache_watch cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q)site(strlit "get_account")args.
Proof.
intros D start builder Work Before After U P Site Rd DRun Low M Fr Gap Floor Order (Ie & (Idx & Target) & _) Level Here x p ls rt r z At ((((_ & Cell) & Seed & Snap) & Buf & Ga) & Words) Enter Body Fl.
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)).
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Iz:rjbL x ev rec z).
{ refine(readable_inv_anch_cut input ctxt s0 k lower a u e x ev rec create_mark (function_body guestFn_op_create)
site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt r z At Ix Enter Body Fl).
intros x' p' ls' rt' At' Enter'.
exact(creation_runtime start e x' ev rec bs pl rows n bo arr tx log builder msg fence first site args p' ls' rt'
C Root M Fr Gap Ie Idx Target At' Here Enter').
}
destruct(cut_invocation_anchor_cut a u e x z create_mark (function_body guestFn_op_create) site _ args p ls rt r lower
Rd DRun Low At Here Enter Body)as(Time & Rp).
destruct(creation_sender_key start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap Ie Idx Target At Here Enter)as(key & Addr & Key & Phase).
destruct(creation_reached_cells start e x ev rec site args C Root M Fr Gap Ie At Here)as(((Dom & Byte & Keys & Writes) & Slot) & V).
pose proof(proj1(proj1(proj1(proj1 Ie))))as Ev.
assert(SameEv:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals e)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first e x
(conj Ev Idx)Keys SameEv Dom Byte(fun a A=>Writes a(or_introl A))))as Index.
destruct Enter as(vs & _ & L & _);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
}
set(c:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(lookup_indexes_data x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix)))as(sp & Sp & Lo & Hi).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory c q).
{ intros qq B;exact(readable_account_high input ctxt s0 k c z rv qq sp lower bs pl rows n bo arr tx log builder msg fence first
D Into (proj1 Ic) key Phase Addr Sp ltac:(lia) ltac:(lia) U P Body Time).
}
assert(Empty:preserves_regions e z ev ev ev ev ev).
{ intros y (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia.
}
destruct Iz as((Sz & _) & Bz & Az).
refine(conj(conj(conj(conj Empty (conj Sz(conj _ (eq_trans(High q Level)(proj2(proj2 Cell))))))_)(conj Bz Az))_).
- assert(Same:forall i,i=8 \/ i=232 ->gas_cell z ev i=gas_cell x ev i).
{ intros i I;apply High.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
}
intros base cap E F;rewrite Same in E,F by auto;exact(proj1(proj2 Cell) base cap E F).
- destruct(pinned_frame cacheTag x c bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Seed)
as(RT & item & address & items & Place & Gap0 & Loc & Above & Rows & Sep).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Mode:account_key_phase true c tx key /\ account_block_key c bs key \/
table_resident_key_at c tx 8 20 key /\table_resident_key_at c bs 72 20 key).
{ destruct(readable_key_reads bs tx msg fence first c key Key (proj2(proj2 Ic)))as[SepKey|New];[left|now right].
apply(key_facts_of_lookup c bs tx key (proj2(proj2 Ic))).
destruct SepKey as[KeyLow|UpperKey];[exact(paid_low_key c bs pl rows n bo arr tx log builder msg fence first key Ic KeyLow)|now left].
}
destruct(dispatch_getter_rows_placed input ctxt s0 k lower a c z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (pin_floor tx cacheTag) items key rv ws item kb
D M0 Site Rp U P (conj Place Rows) Before After Floor Work Mode Addr Body Time)as(Post & Next).
split.
2:{ exact(account_snapshot_trans e x z bs tx Snap(account_snapshot_trans x c z bs tx
(account_snapshot_frame x x c bs tx eq_refl(account_snapshot_start x bs tx))
(get_account_snapshot_mode input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Body Time Floor (proj1 Ic) key Mode Addr))).
}
split.
+ exact(proj1(receipt_getter_packet sel input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Body Time Floor key (readable_key_reads bs tx msg fence first c key Key (proj2(proj2 Ic))) Addr Ic sel RT)).
+ exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
- intros i L0;rewrite <-(Words i L0);apply High.
rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
Qed.
End TrackCache.
End Qz4190.

Module Qz4191.
(* ReceiptCreateSetupBundle for any result of the dispatch, copied by a script. *)
Import Qz31d4 Qz3169.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21dd Qz21e0 Qz233f Qz2331 Qz237a Qz2448 Qz21e2 Qzd77 Qz2f3a Qz157f Qz45f Qz362 Qz1b30 Qz45e Qz200 Qz136 Qzfc5 Qz26 Qzd6c Qz483 Qz1c07 Qz1caf Qz428 Qz1cc6 Qz487 Qz2ef2 Qz2efa Qz1f40 Qz1e Qze13 Qz13b8 Qz2ef Qz7ca Qz30f Qz1d0 Qz130e Qza0 Qza1 Qz3298 Qz30aa Qz32a1 Qz32a0 Qz3296 Qz30a9 Qz1e3 Qzf Qz15 Qz2f5e Qzaf Qzb4 Qz31ce Qz31cd Qza12.
Import SourceSemantics Parameters.
Import extra.
Import Qz32a2. Import Qz4190.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma expand_create_bundle sel ws kb (start e x z:S) site ev rec args p ls rt r q bs pl rows n bo arr tx log msg fence first buf:
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
panSem.code start=guest_table ->reached Qz15.entry_call start site x ->calls_here site(strlit "extend_memory")args ->mapped x ->
frame_record ev ->w2n rec+104<=w2n ev ->copy_clear ev rec q ->
creation_cache_watch cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q x ->
Qz1d0.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
creation_cache_watch cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q z.
Proof.
intros Before After Cs Root Here Mx Fr Gap Clear ((((_ & Cell) & Bundle & Snap) & Buf & Ga) & Words) Enter Body Fl.
assert(I:rjbL x ev rec x)by exact(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)).
destruct(expand_scratch_watch start x z e site ev rec args p ls rt r q Cs Root Here Mx Fr Gap Clear
(conj Cell(conj Buf Ga)) Enter Body Fl)as(Cz & Bz & Az).
pose proof(expansion_record start x z site ev rec args p ls rt r Cs Root Here Mx Fr Gap I Enter Body Fl)as Wz.
destruct(setup_log_site x ev rec 88 Fr Gap (proj1 Cell) eq_refl)as(_ & _ & _ & _ & Slot).
assert(Id:preserves_regions x x bs tx msg fence first).
{ intros own R;exists own;split;auto.
}
destruct(bundle_setup_expand_snapshot cacheTag start x z x ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel site args p ls rt r
Cs Root Here Mx Fr Gap Enter Body Fl Before After
(conj(conj(conj(conj Id Slot)(conj Bundle(fun _ _=>eq_refl)))(conj Buf Ga))(fun _ _=>eq_refl)))
as((((_ & Stored & _) & _) & _) & Step).
assert(Empty:preserves_regions e z ev ev ev ev ev).
{ intros y (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia.
}
exact(conj(conj(conj(conj Empty Cz)(conj Stored(account_snapshot_trans e x z bs tx Snap Step)))(conj Bz Az))(fun i L=>eq_trans(Wz i L)(Words i L))).
Qed.
Lemma creation_setup_bundle_cut {ow} sel ws kb input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first buf d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n ws ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
pinned_bundle cacheTag e bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->launch_flow r ->
forall q,copy_clear ev rec q ->handler_outside ev rec q ->cellP e ev rec q(memory e q) ->
creation_cache_watch cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q pre.
Proof.
intros D start builder Work Front Before After Bundle U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow q Clear Hand Cell.
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(proj1(proj2(proj2 Clear)))as Level.
set(Layout:=fun x:S=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb sel /\Qz3169.account_snapshot e x bs tx).
assert(Shift:forall x z,setup_plain x z ev ->Layout x ->Layout z).
{ intros x z D0 (Old & Snap);split.
- exact(pinned_operand cacheTag x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After (proj1 D0) Old).
- destruct D0 as((_ & Dom & Byte & Below) & _).
exact(account_snapshot_trans e x z bs tx Snap
(pin_low_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel x z Old Dom Byte Below)).
}
refine(checked_pair_watch e ev ev ev ev ev ev rec q Fr Gap Clear Hand Layout Shift e false d M _
(creation_pair_bundle cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q d false Level M Scratch Floor Fr Gap Front Before After)
e r pre (reached_root _ _) _ Run Flow).
- intros site f args [->|(-> & ->)] Here.
+ intros x p ls rt rr z At I Enter Body Fl.
destruct(reached_cut_call create_mark _ _ _ _ _ _ _ _ Root At Here)as(w & V & Hw).
exact(expand_create_bundle sel ws kb start e x z w ev rec args p ls rt rr q bs pl rows n bo arr tx log msg fence first buf
Before After C V Hw (path_mapped _ _ _ _ M At) Fr Gap Clear I Enter Body Fl).
+ exact(creation_getter_bundle_cut cacheTag sel q ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf
site args D Work Before After U P Site Rd DRun Low M Fr Gap Floor Order Seed Level Here).
- destruct Seed as((_ & Buf & Ga) & (Ix & _) & _).
assert(Empty:preserves_regions e e ev ev ev ev ev).
{ intros y (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia.
}
exact(conj(conj(conj(conj Empty Cell)(conj Bundle(account_snapshot_start e bs tx)))(conj Buf Ga))
(fun _ _=>eq_refl)).
Qed.
Lemma creation_bundle_prefix_at_cut {ow} sel ws kb root stack tail l input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first buf d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n sponge_frontier<=w2n ws ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
pinned_bundle cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
state_frame e=state_frame a ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->placed_frame_buffer a ev ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->launch_flow r ->
pinned_bundle cacheTag pre bs pl rows n bo arr tx log buf msg fence first ws kb sel /\Qz3169.account_snapshot a pre bs tx.
Proof.
intros D start builder Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb (Floor & Order & Ix & _) Target pre r Run Flow.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 X)as Ex.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity.
}
pose proof(dispatch_keccak_layout start a frame_dispatch_call M Base ltac:(vm_compute;reflexivity) Site)as Scratch.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site Handler))as Me.
assert(ScratchE:keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch.
}
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec (f_equal (@memory_globals HostMemory.HostMemory) Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)].
}
assert(Seed:sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e).
{ exact(conj I(conj(conj(lookup_indexes_frame a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(readable_target_frame bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))).
}
destruct(creation_site e ev rec 112 Fr Gap (proj1(proj1 I)) eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qzb4.offset_equal in Alias;change(dimword 64)with 18446744073709551616 in *;lia.
}
destruct(creation_setup_bundle_cut sel ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work Front Before After (pinned_frame cacheTag a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ea Bundle)
U P Site Handler Body Low Me Fr Gap Floor Order ScratchE Seed pre r Run Flow _ Cls Hand Cell)
as(((_ & Stored & Snap) & _) & _).
exact(conj Stored(account_snapshot_trans a e pre bs tx (account_snapshot_frame a a e bs tx Ea(account_snapshot_start a bs tx)) Snap)).
Qed.
End TrackCache.
End Qz4191.

Module Qz4192.
(* ReceiptCreateGetter for any result of the dispatch, copied by a script. *)
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21dd Qz233f Qz29c2 Qz2448 Qz12c Qzd Qz2f31 Qz2f34 Qz2f36 Qz2f3a Qze93 Qz45e Qz200 Qz96 Qz136 Qz11a8 Qz1cc6 Qz1f40 Qz1f46 Qz1e Qze13 Qz2ef Qz2f00 Qz7ca Qz30f Qz1d0 Qz489 Qz30a8 Qz3033 Qz1e3 Qzf Qz1d85 Qz15 Qz1e2.
Import SourceSemantics Parameters.
Import extra.
Import Qz30ab. Import Qz418e Qz418f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma creation_getter_watch_cut {ow} sel q input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(function_body guestFn_op_create)e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
w2n rec<=w2n q ->calls_here site(strlit "get_account")args ->
preserves_invocation(creation_prefix false)e(create_watch e ev rec bs pl rows n bo arr tx log msg fence first sel q builder)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order (Ie & (Idx & Target) & _) Level Here x p ls rt r z At ((((_ & Cell) & Index & Pack) & Buf & Ga) & Words) Enter Body Fl.
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)).
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Iz:rjbL x ev rec z).
{ refine(readable_inv_anch_cut input ctxt s0 k lower a u e x ev rec create_mark (function_body guestFn_op_create)
site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt r z At Ix Enter Body Fl).
intros x' p' ls' rt' At' Enter'.
exact(creation_runtime start e x' ev rec bs pl rows n bo arr tx log builder msg fence first site args p' ls' rt'
C Root M Fr Gap Ie Idx Target At' Here Enter').
}
destruct(cut_invocation_anchor_cut a u e x z create_mark (function_body guestFn_op_create) site _ args p ls rt r lower
Rd DRun Low At Here Enter Body)as(Time & Rp).
destruct(creation_sender_key start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap Ie Idx Target At Here Enter)as(key & Addr & Key & Phase).
destruct Enter as(vs & _ & L & _);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
}
set(c:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(lookup_indexes_data x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
destruct(creator_getter_cells input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv
D Into U P Ic Addr Key Floor Order Body Time)as(Pass & Post & Cells & Linked).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix)))as(sp & Sp & Lo & Hi).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory c q).
{ intros qq B;exact(readable_account_high input ctxt s0 k c z rv qq sp lower bs pl rows n bo arr tx log builder msg fence first
D Into (proj1 Ic) key Phase Addr Sp ltac:(lia) ltac:(lia) U P Body Time).
}
assert(Empty:preserves_regions e z ev ev ev ev ev).
{ intros y (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia.
}
destruct Iz as((Sz & _) & Bz & Az).
refine(conj(conj(conj(conj Empty (conj Sz(conj _ (eq_trans(High q Level)(proj2(proj2 Cell))))))(conj Post _))(conj Bz Az))_).
- assert(Same:forall i,i=8 \/ i=232 ->gas_cell z ev i=gas_cell x ev i).
{ intros i I;apply High.
destruct Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
}
intros base cap E F;rewrite Same in E,F by auto;exact(proj1(proj2 Cell) base cap E F).
- refine(packet_reservations_trans e x z _ _ _ _ _ sel Pack _).
refine(packet_reservations_trans x c z _ _ _ _ _ sel (packet_reservations_frame x c _ _ _ _ _ sel eq_refl) _).
exact(receipt_getter_packet sel input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Body Time Floor key (readable_key_reads bs tx msg fence first c key Key (proj2(proj2 Ic))) Addr Ic).
- intros i L0;rewrite <-(Words i L0);apply High.
rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Qz4192.

Module Qz4193.
(* ReceiptCreateSetupWatch for any result of the dispatch, copied by a script. *)
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21dd Qz21e0 Qz233f Qz2278 Qz29c6 Qz2331 Qz29c2 Qz237a Qz233d Qz21e1 Qz21e2 Qz2f3a Qz157f Qz362 Qz45e Qz200 Qz136 Qz11a8 Qz1c07 Qz428 Qz1cc6 Qz487 Qz1e Qze13 Qz2ef Qz7ca Qz1d0 Qz30aa Qz30ab Qz30a8 Qz30a5 Qz1e3 Qzf Qz15 Qz2f5e Qzb4.
Import SourceSemantics Parameters.
Import extra.
Import Qz30ac. Import Qz4192.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma creation_setup_watch_cut {ow} sel input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->launch_flow r ->
forall q,copy_clear ev rec q ->handler_outside ev rec q ->cellP e ev rec q(memory e q) ->
create_watch e ev rec bs pl rows n bo arr tx log msg fence first sel q builder pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow q Clear Hand Cell.
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(proj1(proj2(proj2 Clear)))as Level.
set(Layout:=fun x:S=>lookup_indexes x bs pl rows n bo arr tx log builder msg fence first /\
packet_reservations e x bs tx msg fence first sel).
assert(Shift:forall x z,setup_plain x z ev ->Layout x ->Layout z).
{ intros x z D0 (Ix & Lx);split.
- exact(indexes_operand x z _ _ _ _ _ _ _ _ _ _ _ _ (proj1 D0) Ix).
- exact(packet_reservations_trans e x z _ _ _ _ _ sel Lx
(refund_reservations x z _ _ _ _ _ sel (refund_memory x z (proj1 D0)))).
}
refine(checked_pair_watch e ev ev ev ev ev ev rec q Fr Gap Clear Hand Layout Shift e false d M _
(create_pair_watch e ev rec bs pl rows n bo arr tx log msg fence first sel q builder d false Level M Scratch Floor Fr Gap)
e r pre (reached_root _ _) _ Run Flow).
- intros site f args [->|(-> & ->)] Here.
+ intros x p ls rt rr z At I Enter Body Fl.
destruct(reached_cut_call create_mark _ _ _ _ _ _ _ _ Root At Here)as(w & V & Hw).
exact(expand_create_watch sel start e x z w ev rec args p ls rt rr q bs pl rows n bo arr tx log msg fence first builder
C V Hw (path_mapped _ _ _ _ M At) Fr Gap Clear I Enter Body Fl).
+ exact(creation_getter_watch_cut sel q input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder
site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Level Here).
- destruct Seed as((_ & Buf & Ga) & (Ix & _) & _).
assert(Empty:preserves_regions e e ev ev ev ev ev).
{ intros y (_ & _ & _ & _ & _ & _ & _ & Bad & _);lia.
}
exact(conj(conj(conj(conj Empty Cell)(conj Ix(packet_reservations_frame e e _ _ _ _ _ sel eq_refl)))(conj Buf Ga))
(fun _ _=>eq_refl)).
Qed.
Lemma creation_setup_packet_cut {ow} sel input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->launch_flow r ->
quiet_cells e pre ev /\record_words e pre rec /\
lookup_indexes pre bs pl rows n bo arr tx log builder msg fence first /\
packet_reservations e pre bs tx msg fence first sel.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow.
pose proof(creation_setup_watch_cut sel input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow)as Watch.
pose proof(proj1(proj1(proj1 Seed)))as Ex.
split.
- intros rec' q _ _ Cls Hand Cell.
pose proof(proj1(proj2(proj1 Ex)))as R.
pose proof(proj1(proj2(proj1(proj1 Cell))))as R'.
rewrite R in R';injection R' as <-.
exact(proj2(proj1(proj1(proj1(Watch q Cls Hand Cell))))).
- destruct(creation_site e ev rec 112 Fr Gap Ex eq_refl)as(K & Hand & Unt & Lev & Cell).
assert(Cls:copy_clear ev rec (ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qzb4.offset_equal in Alias;change(dimword 64)with 18446744073709551616 in *;lia.
}
destruct(Watch _ Cls Hand Cell)as(((_ & Result) & _) & Words).
exact(conj Words Result).
Qed.
End Qz4193.

Module Qz4194.
(* ReceiptCreateEntryPacket for any result of the dispatch, copied by a script. *)
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz233f Qz29c2 Qz2448 Qz233d Qz2f3a Qz45f Qz1b30 Qz45e Qz200 Qzfc5 Qz26 Qz11a8 Qz1caf Qz428 Qz487 Qz2ef2 Qz2efa Qz1f40 Qz1e Qz13b8 Qz2ef Qz7ca Qz1d0 Qza0 Qza1 Qz30a6 Qz1c07 Qz30a5 Qz30ac Qz30a3 Qz1ba7 Qz1e3 Qzf Qz15 Qz2f5e Qzaf.
Import SourceSemantics Parameters.
Import extra.
Import Qz30ad. Import Qz4193.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma creation_packet_prefix_at_cut {ow} root stack tail l input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
state_frame e=state_frame a ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->placed_frame_buffer a ev ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->launch_flow r ->
launch_handler_fields a pre ev rec tail /\quiet_cells a pre ev /\record_words e pre rec /\
lookup_indexes pre bs pl rows n bo arr tx log builder msg fence first /\
packet_reservations a pre bs tx msg fence first (fun _ _=>True).
Proof.
intros D start U P Site Handler Body Low Ea Nest X Arena Pb (Floor & Order & Ix & _) Target Chain pre r Run Flow.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(proj1 X)as Ex.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity.
}
pose proof(dispatch_keccak_layout start a frame_dispatch_call M Base ltac:(vm_compute;reflexivity) Site)as Scratch.
pose proof(path_mapped _ _ _ _ M (reached_trans _ _ _ _ _ _ Site Handler))as Me.
assert(ScratchE:keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch.
}
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec (f_equal (@memory_globals HostMemory.HostMemory) Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)].
}
assert(Seed:sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e).
{ exact(conj I(conj(conj(lookup_indexes_frame a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(readable_target_frame bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))).
}
destruct(creation_setup_packet_cut (fun _ _=>True) input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Me Fr Gap Floor Order ScratchE Seed pre r Run Flow)as(Cells & Words & Index & Pack).
assert(Q:quiet_cells a pre ev).
{ intros c q F G Clear Hand Cell.
assert(Mem:memory e=memory a)by exact(f_equal (@memory 64 _) Ea).
rewrite <-Mem;refine(Cells c q F G Clear Hand _).
rewrite Mem;exact(cellP_data a e ev c q _ (f_equal (@memory_globals HostMemory.HostMemory) Ea) Cell).
}
pose proof(packet_reservations_trans a e pre _ _ _ _ _ _ (packet_reservations_frame a e _ _ _ _ _ _ Ea) Pack)as Pass.
exact(conj(prefix_packet_fields a pre ev rec root stack tail l bs tx msg fence first Nest X Arena Chain Q Pass)
(conj Q(conj Words(conj Index Pass)))).
Qed.
End Qz4194.

Module Qz4195.
(* CreateGetterScan for any result of the dispatch, copied by a script. *)
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz233f Qz2448 Qz12c Qzd Qz2f31 Qz2f34 Qz2f35 Qz2f36 Qz2f3a Qze93 Qz45e Qz200 Qz96 Qz136 Qz1cc6 Qz1f40 Qz1f46 Qz1e Qze13 Qz2ef Qz2f00 Qz7ca Qz30f Qz1d0 Qz489 Qz1e3 Qzf Qz1d85 Qz15 Qz1e2 Qz2f32.
Import SourceSemantics Parameters.
Import extra.
Import Qz2f3b. Import Qz418e Qz418f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma creation_getter_scan_cut {ow} input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(function_body guestFn_op_create)e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
calls_here site(strlit "get_account")args ->
preserves_invocation(creation_prefix false)e(sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order (Ie & (Idx & Target) & _) Here x p ls rt r z At (Ix & Live) Enter Body Fl.
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Iz:rjbL e ev rec z).
{ refine(readable_inv_anch_cut input ctxt s0 k lower a u e e ev rec create_mark (function_body guestFn_op_create)
site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt r z At Ix Enter Body Fl).
intros x' p' ls' rt' At' Enter'.
exact(creation_runtime start e x' ev rec bs pl rows n bo arr tx log builder msg fence first site args p' ls' rt'
C Root M Fr Gap Ie Idx Target At' Here Enter').
}
split;[exact Iz|].
destruct(cut_invocation_anchor_cut a u e x z create_mark (function_body guestFn_op_create) site _ args p ls rt r lower
Rd DRun Low At Here Enter Body)as(Time & Rp).
destruct(creation_sender_key start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap Ie Idx Target At Here Enter)as(key & Addr & Key & Phase).
destruct Enter as(vs & _ & L & _);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
}
set(c:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
destruct Live as(Live & Slot & Msg & Links).
destruct(sender_live_frame ev bs pl rows n bo arr tx log msg fence first builder x c eq_refl Live)as(Ic & Tc).
destruct(creator_getter_cells input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv
D Into U P Ic Addr Key Floor Order Body Time)as(Pass & Post & Cells & Linked).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix)))as(sp & Sp & Lo & Hi).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory c q).
{ intros q B;exact(readable_account_high input ctxt s0 k c z rv q sp lower bs pl rows n bo arr tx log builder msg fence first
D Into (proj1 Ic) key Phase Addr Sp ltac:(lia) ltac:(lia) U P Body Time).
}
split.
2:{ refine(conj(eq_trans _ Slot)(conj(eq_trans(Cells 152 ltac:(lia))Msg)(fun H=>Linked(warm_link_data x c msg eq_refl (Links H))))).
unfold gas_cell;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
}
split;[exact Post|].
refine(readable_target_regions bs tx msg fence first c z ev _ (conj (Cells 32 ltac:(lia)) _) _ Tc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ X=>X)).
- intros q Top;apply High;lia.
- unfold gas_cell;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz4195.

Module Qz4196.
(* CreateIndexedGetter for any result of the dispatch, copied by a script. *)
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz233f Qzd Qz2f36 Qz2f3a Qze93 Qz45e Qz200 Qz136 Qz1cc6 Qz1f46 Qz1e Qze13 Qz2ef Qz7ca Qz30f Qz1d0 Qz489 Qz1e3 Qzf Qz1d85 Qz15 Qz1e2.
Import SourceSemantics Parameters.
Import extra.
Import Qz2f3b Qz2f94 Qz1197 Qz241c Qz2f01 Qz2f95. Import Qz4195 Qz418e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma indexed_getter_scan_cut {ow} input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(function_body guestFn_op_create)e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
calls_here site(strlit "get_account")args ->
preserves_invocation(creation_prefix false)e(indexed_scan e ev rec bs pl rows n bo arr tx log msg fence first builder)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Seed Here x p ls rt r z At (Ix & Live & Tables) Enter Body Fl.
pose proof(creation_getter_scan_cut input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder site args
D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here x p ls rt r z At (conj Ix Live) Enter Body Fl)as(Iz & Post).
refine(conj Iz(conj Post _)).
destruct Seed as(Ie & (Idx & Target) & _).
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(cut_invocation_anchor_cut a u e x z create_mark (function_body guestFn_op_create) site _ args p ls rt r lower
Rd DRun Low At Here Enter Body)as(Time & Rp).
destruct(creation_sender_key start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap Ie Idx Target At Here Enter)as(key & Addr & Key & Phase).
destruct Enter as(vs & _ & L & _);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
}
set(c:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(indexed_transfer_tables_same_data x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Tables)as Tc.
destruct Key as[Sep|Created].
- exact(indexed_getter_separated input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv
D Into U P Tc Addr Sep Floor Body Time).
- exact(proj1(creation_account input ctxt s0 k c z key lower bs pl rows n bo arr tx log builder msg fence first rv
D Into U P Tc Addr Created Floor Body Time)).
Qed.
End Qz4196.

Module Qz4197.
(* CreateHandlerFields for any result of the dispatch, copied by a script. *)
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzd Qz1cc8 Qzb Qz1d85 Qza0 Qz2f5f Qz2f3a Qz45e Qz200 Qz136 Qz428 Qz1e Qze13 Qz7ca Qz1d0 Qza1 Qz1e3 Qzf Qz15 Qz2f5e.
Import SourceSemantics Parameters.
Import extra.
Import Qz118b Qz1189 Qz89e Qz11a8 Qz2f94 Qz2f95 Qz1197 Qz2f96. Import Qz4196.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma handler_indexed_fields_cut {ow} input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
transaction_fields_after_record e tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field e tx spec) ->
forall en,reached(creation_handler d)e gc_body en ->transaction_fields_after_record en tx /\
forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed Fields Links en At.
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
destruct(generic_entry_prefix d e en (proj1 M) At)as(pre & Run & Frame).
pose proof(proj1(proj2 Seed))as(Ix & _).
assert(Initial:indexed_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e).
{ exact(conj(proj1 Seed)(conj(proj2 Seed)(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))).
}
assert(Post:indexed_scan e ev rec bs pl rows n bo arr tx log msg fence first builder pre).
{ refine(indexed_scan_prefix e ev rec bs pl rows n bo arr tx log msg fence first builder start d false
C Root M Floor Fr Gap Scratch _ e None pre (reached_root _ _) Initial Run Logic.I).
intros -> site args Here.
exact(indexed_getter_scan_cut input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder
site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here).
}
exact(proj2(proj2(indexed_transfer_tables_same_data pre en bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals Frame)(f_equal memaddrs Frame)(f_equal be Frame)(proj2(proj2 Post))))).
Qed.
End Qz4197.

Module Qz4198.
(* CreateHandlerIndexed for any result of the dispatch, copied by a script. *)
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz233f Qzd Qz2f31 Qz1cc8 Qz2f3b Qzb Qz22cc Qz237a Qz2f61 Qz1d85 Qz12c Qza0 Qz2f5f Qz2f65 Qz2f35 Qz2f66 Qz2f3a Qz45e Qz200 Qz136 Qz428 Qz1cc6 Qz1f40 Qz1e Qze13 Qz2f00 Qz7ca Qz1d0 Qz489 Qza1 Qz1e3 Qzf Qz15 Qz2f5e Qz2f32.
Import SourceSemantics Parameters.
Import extra.
Import Qz2f92 Qz118b Qz1189 Qz89e Qz11a8 Qz2f93. Import Qz4195 Qz418f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma handler_sender_indexed_cut {ow} input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(forall en,reached(creation_handler d)e gc_body en ->transaction_fields_after_record en tx /\
forall spec,List.In spec tx_rows ->linked_transaction_field en tx spec) ->
preserves_phrase(creation_prefix d)e(rjbL e ev rec)(creation_prefix d) /\
forall en,reached(creation_handler d)e gc_body en ->sender_source en /\
(gas_cell e ev 168=gas_cell e msg 152 ->named_indexed_sender a en ev bs tx msg fence first) /\
warm_link e en msg /\
exists ca,has_word en(strlit "contract_address")ca /\created_key en bs tx msg fence first ca.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed Journal Fields.
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
split.
- refine(pair_prefix_light start e ev rec d C Root M Fr Gap Scratch _).
intros -> site args Here.
refine(readable_inv_anch_cut input ctxt s0 k lower a u e e ev rec create_mark (function_body guestFn_op_create)
site args D U P Site Rd DRun Low Fr Gap Here _).
intros x p ls rt At Enter.
destruct Seed as(I & (Idx & Target) & _).
exact(creation_runtime start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt
C Root M Fr Gap I Idx Target At Here Enter).
- intros en At.
destruct(generic_entry_prefix d e en (proj1 M) At)as(pre & Run & Frame).
assert(Scan:forall early prior,evaluate(creation_cut early d,e)=(None,prior) ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder prior).
{ intros early prior RunCut.
refine(sender_scan_prefix e ev rec bs pl rows n bo arr tx log msg fence first builder start d early
C Root M Floor Fr Gap Scratch _ e None prior (reached_root _ _) Seed RunCut Logic.I).
intros -> site args Here.
exact(creation_getter_scan_cut input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder
site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Here).
}
pose proof(Scan false pre Run)as Post.
destruct Post as(I & Live & Slot & Msg & Links).
pose proof(rjbL_data e pre en ev rec(f_equal (@memory_globals HostMemory.HostMemory)Frame)I)as J.
destruct(proj1(proj1(proj1 J)))as(Ev & _ & Emp & _).
pose proof(sender_live_frame ev bs pl rows n bo arr tx log msg fence first builder pre en Frame Live)as Final.
split.
+ exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;exact(conj Fr(conj Ev(conj Emp Final))).
+ split.
2:{ split;[exact(fun H=>warm_link_data pre en msg Frame (Links H))|].
refine(allocated_contract_address e en d bs pl rows n bo arr tx log builder msg fence first M Scratch At Floor _).
intros early prior Exec;exact(proj1(proj1(proj1(proj2(Scan early prior Exec))))).
}
intros Link.
destruct(executing_scratch_ptr en ev rec(proj1(proj1 J)))as(sp & Sp & LoSp & Hi).
exists pl,rows,n,bo,arr,log,builder,sp.
refine(conj Fr(conj Ev(conj Emp(conj(proj1 Final)(conj(proj2 Final)(conj Floor(conj Order(conj Sp(conj LoSp(conj _ _))))))))));[lia|].
split.
2:{ destruct(Fields en At)as(F & L).
exact(conj(conj(proj1(proj1 Final))(conj(proj2(proj2(proj1 Final)))(conj F L)))Journal).
}
change(gas_cell(state_frame en)ev 168=gas_cell(state_frame en)msg 152);rewrite Frame.
exact(eq_trans Slot(eq_trans Link(eq_sym Msg))).
Qed.
End Qz4198.

Module Qz4199.
(* LightAnchor for any result of the dispatch, copied by a script. *)
Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import Qz512 Qz1b0 Qz7fe.
Import SourceAllocation.
Import Qze04 Qz1c33 Qz1b42 Qz959 Qz1cbf Qze74 Qz13dc Qzefe Qz1adb Qz1417 Qzee1 Qz1f40 Qz313 Qz37f Qz478 Qz484 Qz48d Qz48e Qz472 Qz4a6 Qz1d2.
Import Base.
Import Qz253 Qz144 Qz826 Qz1f43 Qz987 Qzd12 Qze84 Qzd77.
Import words alignment.
Import panSem.
Import Qz957 Qzcac Qz1885.
Import Ast HostMemory.
Import Qzf8c Qzf8e Qze10 Qzf22 Qz11ab.
Import extra.
Import Qz7f2 Qz7f1 Qz7fb Qz545 Qz846 Qz9d1 Qz1ac4 Qz1ac2 Qz1ac1 Qz119e Qz640 Qz5cb Qz1d5 Qzb1b Qz1ac8 Qz1ac7 Qz1886.
Import option.
Import Qz98c Qz381 Qzff Qz100 Qz2f3 Qzf3 Qz343 Qz137.
Import panProps.
Import Qzb1 Qzc Qz163 Qzf2 Qz76 Qz3d6 Qz112 Qz3eb Qz3aa Qzcb Qz3f5 Qz3f9 Qz457 Qz5ed Qz5da Qz5ef Qz1df Qz1ba9 Qz186a Qz1c2d Qz1c4a Qz1cbc Qz1cc0 Qz1c6c Qz1c71 Qz1c2c Qz1c8c Qz1cb3 Qz1cb2 Qz1cb1 Qz1cbe Qz1c2f Qz1bf7 Qz1bfe Qz6e2 Qz1bf8 Qz16 Qz1c1a.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qz11c Qz0 Qz310 Qzf5a Qz33d Qz7f8 Qz7b2 Qz477 Qzeed Qz1031 Qz160 Qzfc9 Qz48f Qzfda Qz102a Qz1029 Qz795 Qz1c23 Qz13b Qz1c26 Qz95 Qz1c19 Qz1c18 Qz1c25.
Import list.
Import Qz7c Qz1f Qz77 Qz8d Qz122 Qzf6 Qz116 Qz977.
Import ffi.
Import Qz2e7 Qz33f Qz2c6 Qz1700 Qz18f Qzdfe Qz1b25 Qzfc Qz19b Qzfe Qzd5 Qzd6 Qz19a Qz3c6 Qz1a1 Qze03 Qze19 Qz53c Qzf41 Qz799 Qz798 Qz98d Qz4a1 Qz1bfc Qz1719 Qz130d Qz7a6 Qzeeb Qz13fd Qz192f Qz87a Qz34c Qz873 Qz46c Qz3bb Qz341 Qz483 Qz785 Qz1b30 Qzd08 Qze11 Qzea5 Qza2a Qz7b4 Qz5d5 Qz7b3 Qz7d2 Qz7ce Qz34b Qz9b0 Qz1e2 Qz11 Qz342 Qz9d4 Qz4b5 Qz509 Qz1db Qz306 Qz2ef Qz9e1 Qz849 Qz9fa Qza02 Qz1d4 Qza16 Qza20 Qzb2f Qzbe6 Qzc82 Qzc8b Qzc8d Qzcb9 Qzcbd Qzce3 Qzce4 Qzcaf Qz50a Qzce5 Qz208 Qzce8 Qzceb Qzcf0 Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3d Qzd5f Qzd5d Qzd60 Qzd71 Qzd72 Qzcf9 Qzcfb Qzc44 Qzd73 Qzd02 Qzcef Qza0c Qzd79 Qzd7a Qz84b Qz30a Qzd2d Qze79 Qze0f Qzea6 Qzdfd Qze13 Qzd8c Qzebd Qz79a Qzecd Qz1172 Qzf14 Qzf2e Qz11a0 Qz11a4 Qz11a6 Qz11a7 Qz12b Qz423 Qz22 Qz277 Qz27c Qz27b Qz4fe Qz34d Qz191 Qz377 Qz258 Qzf7f Qz11ce Qz11b9 Qz489 Qz256 Qzf80 Qz505 Qzf9c Qz11d6 Qzeb Qz6f Qz200 Qz70 Qz207 Qz1dd Qz963 Qzf85 Qzfa9 Qz1ae9 Qzb Qzb0 Qz135 Qz1d6 Qzd9 Qz171 Qzfa Qz1d7 Qz98 Qz8e Qz9d Qz129 Qz1c6 Qz25c Qza0 Qzd7b Qz1cce Qz1ccd Qz166 Qz4c5 Qz26 Qz15 Qzb4 Qz1cb5 Qz1abe Qz1d85 Qzf88 Qza12 Qzf2c Qz11a8 Qz11ca Qz1418 Qzd8b Qzd80 Qzd7d Qz192 Qze01 Qzd81 Qzdff Qz2da Qze02 ProtectedGlobal Qz257 Qze5e Qzf11 Qz281 Qz1d0 Qz1d1 Qz24e Qz4f8 Qz1e3 Qz136 Qz1d86 Qz1cd0 Qz1a87.
Import finite_map alist.
Import Qz466 Qz30f Qz30d Qz467 Qz259 Qz463 Qz248 Qz7aa Qz339 Qzed Qzaf Qzf Qzd Qz1e Qzc1 Qz12 Qze Qz13 Qzd2 Qz1f46 Qz7ca Qz468 Qz45f Qz208d. Import Qz418e.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Lemma warm_inv_anch_cut {ow} input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "warm_address")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->Qz1d0.entry_call x(strlit "warm_address")args p ls rt ->warm_seeds rec(set_locals ls(dec_clock x))) ->
preserves_invocation(before_mark mark body)e(rjbL o ev rec)site(strlit "warm_address")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
assert(C0:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(cut_invocation_anchor_cut a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(warm_inv_light(before_mark mark body)e o ev rec site args Me Fe Gap Here Seeds x p ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl)as(Bz & Pz).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
exact(conj Bz(conj Pz(arenas_after input ctxt s0 k lower _ z _ r D U P(reached_trans _ _ _ _ _ _ Site Rp)warm_safe warm_complete Body Fl Lz(proj2(proj2 Ix))))).
Qed.
End Qz4199.

Module Qz419a.
(* PaidReadRoom for any result of the dispatch, copied by a script. *)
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
Import Qzd Qze93 Qz200 Qz136 Qz24e Qz26 Qz208d Qz1f46 Qz1e Qz2ef Qz2f00 Qz7ca Qz2f0f Qz30f Qz1d0 Qz489 Qz1e3 Qzf Qz1d85 Qz15 Qz1e2 Qz2fcf Qz2fd0.
Import SourceSemantics.
Import Qz2fd3. Import Qz4199 Qz418e Qz418f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(function_body guestFn_ext_code_of).
Lemma warm_above_anch_cut {ow} input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "warm_address")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->Qz1d0.entry_call x(strlit "warm_address")args p ls rt ->warm_seeds rec(set_locals ls(dec_clock x))) ->
above_launch(before_mark mark body)e o ev rec site(strlit "warm_address")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(warm_inv_anch_cut input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
exact(warm_inv_above _ e o ev rec site args Me Fe Gap Here Seeds x p ls rt r z At
(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl).
Qed.
Lemma readable_above_anch_cut {ow} input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "get_account")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->Qz1d0.entry_call x(strlit "get_account")args p ls rt ->readable_rt(set_locals ls(dec_clock x))) ->
above_launch(before_mark mark body)e o ev rec site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(readable_inv_anch_cut input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(cut_invocation_anchor_cut a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Kp & Ka).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix)))as(sp & Spen & SpLo & SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- intros addr A.
exact(readable_account_high input ctxt s0 k _ z rv addr sp lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Site Rp) RM key Kp Ka Spen ltac:(lia) ltac:(lia) U P Body Lz).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite (proj1 Men:panSem.code x=guest_table) in Look.
exact(no_dispatch_nonfee_error(strlit "get_account")ltac:(vm_compute;reflexivity) _ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
End Qz419a.

Module Qz419b.
(* ReceiptCreateSetupWord for any result of the dispatch, copied by a script. *)
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz233f Qz244e Qz2448 Qzd Qz2f31 Qz2f30 Qz2f3a Qz45e Qz200 Qz136 Qz428 Qz1cc6 Qz487 Qz1f46 Qz1e Qze13 Qz2ef Qz2f2a Qz2fd3 Qz2f2e Qz2f29 Qz7ca Qz1d0 Qz2fe6 Qz2fe4 Qz2e8e Qz2ffd Qz1e3 Qzf Qz15 Qz2f5e.
Import SourceSemantics Parameters.
Import extra.
Import Qz2ffe. Import Qz418e Qz419a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma creation_setup_word_cut {ow} input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
mapped e ->frame_record ev ->w2n rec+104<=w2n ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier ->
Qz2f3a.sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->launch_flow r ->
launch_cell e ev rec msg 32 pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow.
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
assert(Msg:receipt_root e msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first;exact(conj(proj1(proj1(proj1(proj2 Seed))))Floor).
}
refine(creation_prefix_cell msg 32 start e pre e d ev rec r (or_intror(receipt_root_low e msg Msg)) C Root M Fr Gap _
(creation_pair_cell e ev rec d msg 32 (or_intror(conj Msg eq_refl)) M Scratch Fr Gap) (conj(proj1 Seed)eq_refl) Run Flow).
intros site f args (-> & ->) Here x p ls rt rv z At (Live & Slot0) Enter Body Fl.
destruct Seed as(I & (Idx & Target) & _).
split.
- refine(proj1(readable_above_anch_cut input ctxt s0 k lower a u e e ev rec create_mark (function_body guestFn_op_create)
site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt rv z At Live Enter Body Fl)).
intros t q vs ret Hit CallE.
exact(creation_runtime start e t ev rec bs pl rows n bo arr tx log builder msg fence first site args q vs ret
C Root M Fr Gap I Idx Target Hit Here CallE).
- rewrite <-Slot0.
destruct(cut_invocation_anchor_cut a u e x z create_mark (function_body guestFn_op_create) site _ args p ls rt rv lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
destruct(creation_reached_cells start e x ev rec site args C Root M Fr Gap I At Here)as((Outer & Slot) & V).
pose proof(proj1(proj1(proj1(proj1 I))))as Ev.
destruct(outer_effect e x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(Cells & Pass).
destruct Outer as(Dom & B & Keys & Writes).
assert(Same:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals e)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first e x
(conj Ev Idx)Keys Same Dom B(fun a A=>Writes a(or_introl A))))as Ix.
destruct(runtime_readable_sender 241 e e x ev bs pl rows n bo arr tx log builder msg fence first Fr eq_refl
(proj1 Idx)Target(fun _=>Cells)(fun pm addr _ _=>readable_key_regions bs tx msg fence first e x addr Pass))
as(pm & key & Ptr & Safe & Old & Now & Mode).
destruct(readable_create_argument e x ev bs tx msg fence first site args p ls rt M V At Here Enter
ltac:(exists pm,key;exact(conj Ptr(conj Safe(conj Old(conj(Now eq_refl)Mode))))) Slot)as(addr & Addr & Key).
exact(receipt_lookup_word input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt rv addr
D U P (reached_trans _ _ _ _ _ _ Site Rp) Lz (path_mapped _ _ _ _ M At) Enter Body Fl Floor Ix
(or_introl(readable_key_reads bs tx msg fence first x addr Key (proj2(proj2 Ix)))) Addr).
Qed.
End Qz419b.

Module Qz419c.
(* ReceiptHandlerContract for any result of the dispatch, copied by a script. *)
Import panLang.
Import ffi.
Import string.
Import mlstring.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.

Import HostMemory.

Import Classical_Prop.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.

Import List.
Import Qz2448 Qz12c Qz2f96 Qz2f93 Qz2f32 Qz45f Qz13e3 Qz17d9 Qz45e Qz200 Qz136 Qzfc5 Qz26 Qz1bc3 Qz11a8 Qz1caf Qz1cb0 Qz428 Qz2ef2 Qz1f40 Qz1e Qz2ef Qz7ca Qz1d0 Qza0 Qza1 Qz2fa7 Qz2ffb Qz1e3 Qzf Qz1197 Qz15 Qz118b Qz1189 Qz89e Qzaf Qz233f Qz1cc8 Qz2f92 Qz22cc Qzb Qz487 Qz2fe4 Qz2f5e Qz2fff. Import Qz4197 Qz4198 Qz419b.
Open Scope N_scope.
Local Opaque guestAst guest_table.
Import ListNotations.
Local Abbreviation RunState:=(state 64 HostMemory.HostMemory).
Lemma receipt_handler_sender_cut {ow} input ctxt s0 k lower (a u:RunState) ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
executing_stack_state a ev rec ->frame_record ev ->w2n rec+104<=w2n ev ->placed_frame_buffer a ev ->guest_arenas a ->
lookup_indexes a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->gas_cell a ev 168=gas_cell a msg 152 ->
linked_slot a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
transaction_fields_after_record a tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field a tx spec) ->
forall d e,reached frame_dispatch_call a(creation_handler d)e ->state_frame e=state_frame a ->
(forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->launch_flow r ->launch_cell e ev rec msg 32 pre) /\
(forall en,reached(creation_handler d)e gc_body en ->
named_indexed_sender a en ev bs tx msg fence first /\
exists ca,has_word en(strlit "contract_address")ca /\created_key en bs tx msg fence first ca /\linked_slot en msg 152).
Proof.
intros D start U P Site Body Low Ex Fr Gap Pb Arena Ix Target Link Init Journal Fields Links.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
intros d e Handler Ea.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity.
}
pose proof(dispatch_keccak_layout start a frame_dispatch_call M Base ltac:(vm_compute;reflexivity) Site)as Scratch.
pose proof(proj1 Ix)as(hp & old & fresh & warm & _ & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
destruct(initialized_dispatch_sponge_floor input ctxt s0 k a D Site)as(block & B & Floor).
rewrite Bs in B;injection B as <-.
pose proof(initialized_dispatch_key_order input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(reached_trans _ _ _ _ _ _ Site Handler)as Root.
assert(ScratchE:keccak_scratch_layout e sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch.
}
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec (f_equal (@memory_globals HostMemory.HostMemory) Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)].
}
pose proof(indexed_transfer_tables_same_data a e bs pl rows n bo arr tx log builder msg fence first
(f_equal memory_globals Ea)(f_equal memaddrs Ea)(f_equal be Ea)
(conj(proj1 Ix)(conj(proj2(proj2 Ix))(conj Fields Links))))as Ie.
split.
{ exact(creation_setup_word_cut input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root) Fr Gap Floor Order ScratchE
(conj I(conj(conj(lookup_indexes_frame a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(readable_target_frame bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H)))))).
}
intros en AtG.
pose proof(handler_indexed_fields_cut input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root) Fr Gap Floor Order ScratchE
(conj I(conj(conj(lookup_indexes_frame a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(readable_target_frame bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) (proj1(proj2(proj2 Ie))) (proj2(proj2(proj2 Ie))))as G.
destruct(handler_sender_indexed_cut input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low(path_mapped _ _ _ _ M Root) Fr Gap Floor Order ScratchE
(conj I(conj(conj(lookup_indexes_frame a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(readable_target_frame bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))) Journal G)as(Prefix & Sender).
assert(Le:gas_cell e ev 168=gas_cell e msg 152).
{ change(gas_cell(state_frame e)ev 168=gas_cell(state_frame e)msg 152);rewrite Ea;exact Link.
}
destruct(Sender en AtG)as(Src & Warm & Transport & ca & Arg & Owned).
split;[exact(Warm Le)|exists ca;exact(conj Arg(conj Owned (Transport(warm_link_data a e msg Ea Init))))].
Qed.
End Qz419c.

Module Qz419d.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qza1 Qz1dd Qz30f Qzd Qzf Qz1e Qz1d0 Qz1e3 Qz1d1 Qz24e Qz2e3 Qz17f3 Qz1029 Qz248.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
(** * Lexical paths: from a reached destruction to the first named call in the body, and past a cut of the body *)
Section Through.
Context {F:Type}(mark:prog 64->bool)(named allow:funname->bool).
Hypothesis closed:forallb(excluded_entry mark allow)(functions guestAst)=true.
Local Abbreviation ok:=(excludes_site mark(fun f=>named f||allow f)).
Lemma ok_step (p:prog 64)(s:state 64 F)q u:ok p=true ->lchild p s q u ->ok q=true.
Proof.
intros O L;destruct L;cbn[excludes_site]in O;repeat rewrite andb_true_iff in O;try tauto.
- destruct(negb(bool_decide(w=n2w 0)));tauto.
- cbn[excludes_site];repeat rewrite andb_true_iff;tauto.
Qed.
Theorem first_named_call (root:prog 64)(s:state 64 F)q u:code s=guest_table ->ok root=true ->reached root s q u ->mark q=true ->
exists f c x args b ls rt,named f=true /\lreach root s c x /\calls_here c f args /\Qz1d0.entry_call x f args b ls rt /\
reached b(set_locals ls(dec_clock x))q u.
Proof.
intros C O R Q.
assert(I:(lreach root s q u /\ok q=true) \/(excludes_site mark allow q=true /\code u=guest_table) \/
exists f c x args b ls rt,named f=true /\lreach root s c x /\calls_here c f args /\Qz1d0.entry_call x f args b ls rt /\
reached b(set_locals ls(dec_clock x))q u).
{ clear Q;induction R as[|p v q u R IH Edge];[left;split;[apply lr0|exact O]|].
destruct IH as[(L & K)|[(X & Cv)|(f & c & x & args & b & ls & rt & N & Lc & Here & En & In)]].
- destruct(child_cases _ _ _ _ Edge)as[Down|(f & args & ls & rt & Here & En & ->)].
+ left;exact(conj(lrs _ _ _ _ _ _ L Down)(ok_step _ _ _ _ K Down)).
+ pose proof(lreach_code _ _ _ _ C L)as Cv.
assert(A:named f||allow f=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site]in K;
apply andb_true_iff in K as[_ K].
- destruct o as[[? [[? [? ?]]|]]|];try(apply andb_true_iff in K as[K _]);exact K.
- apply andb_true_iff in K as[K _];exact K. }
destruct(named f)eqn:N.
* right;right;exists f,p,v,args,q,ls,rt;repeat split;try assumption;apply reached_root.
* right;left;split;[exact(excluded_body mark allow closed v f args q ls rt Cv En A)|exact Cv].
- right;left;split.
+ exact(exclusion_step mark allow closed p v q u Cv Edge X).
+ exact(path_code _ _ Cv _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)).
- right;right;exists f,c,x,args,b,ls,rt;repeat split;try assumption;exact(reached_child _ _ _ _ _ _ In Edge). }
destruct I as[(_ & K)|[(X & _)|All]];[| |exact All].
- destruct q;cbn[excludes_site]in K;rewrite Q in K;discriminate K.
- destruct q;cbn[excludes_site]in X;rewrite Q in X;discriminate X.
Qed.
End Through.
Section Cut.
Context {F:Type}(site:prog 64->bool)(cut:prog 64->bool).
Hypothesis head_dec:forall k sh e a b,site(Dec k sh e a)=site(Dec k sh e b).
Hypothesis head_seq:forall p a b,site(Seq p a)=site(Seq p b).
Hypothesis head_call:forall k sh f args a b,site(DecCall k sh f args a)=site(DecCall k sh f args b).
Local Abbreviation free:=(excludes_site site(fun _=>true)).
Lemma free_no (p:prog 64):free p=true ->site p=false.
Proof. destruct p;cbn[excludes_site];rewrite andb_true_iff,negb_true_iff;tauto. Qed.
Lemma free_reach (p:prog 64)(s:state 64 F)q u:free p=true ->lreach p s q u ->free q=true.
Proof.
intros O L;induction L as[|a v q u L IH Down];[exact O|].
destruct Down;cbn[excludes_site]in IH;repeat rewrite andb_true_iff in IH;try tauto.
- destruct(negb(bool_decide(w=n2w 0)));tauto.
- cbn[excludes_site];repeat rewrite andb_true_iff;tauto.
Qed.
Lemma first_lchild (p:prog 64)(s:state 64 F)q u:lreach p s q u ->(q=p /\u=s) \/exists a v,lchild p s a v /\lreach a v q u.
Proof.
induction 1 as[|a v q u L IH Down];[left;auto|].
destruct IH as[(-> & ->)|(b & w & E & Later)];right.
- exists q,u;split;[exact Down|apply lr0].
- exists b,w;split;[exact E|exact(lrs _ _ _ _ _ _ Later Down)].
Qed.
Theorem lexical_cut (p target:prog 64):prefix_target cut[]p=Some target ->free(before_mark cut p)=true ->
forall(s:state 64 F)q u,site q=true ->lreach p s q u ->exists v,caller_path cut target v p s /\lreach target v q u.
Proof.
induction p;intros T O st q u Q L;cbn[prefix_target]in T;
match type of T with context[if cut ?x then _ else _]=>destruct(cut x)eqn:Cut end;
try solve[injection T as <-;exists st;split;[apply at_mark;exact Cut|exact L]];try discriminate T;
cbn[before_mark]in O;rewrite Cut in O;cbn[excludes_site]in O;repeat rewrite andb_true_iff in O;rewrite negb_true_iff in O;
destruct(first_lchild _ _ _ _ L)as[(-> & _)|(a & v & E & Later)].
- rewrite(head_dec _ _ _ _ p)in O;destruct O;congruence.
- inversion E;subst;cbn in T.
match goal with H:eval st _=Some _ |-_=>pose proof H as Ev end.
destruct(IHp T(proj2 O)_ _ _ Q Later)as(w & Path & In).
exists w;split;[eapply after_dec;eauto|exact In].
- rewrite(head_seq _ _ p2)in O;destruct O as(O & _);congruence.
- destruct(_ && _)%bool in T;[|discriminate T];destruct O as(_ & O1 & O2).
inversion E;subst.
+ exfalso;pose proof(free_no _(free_reach _ _ _ _ O1 Later));congruence.
+ match goal with H:evaluate(_,st)=(None,_) |-_=>pose proof H as Ev end.
destruct(IHp2 T O2 _ _ _ Q Later)as(w & Path & In).
exists w;split;[eapply after_seq;eauto|exact In].
- rewrite(head_call _ _ _ _ _ p)in O;destruct O;congruence.
- inversion E;subst;cbn in T.
destruct(IHp T(proj2(proj2 O))_ _ _ Q Later)as(w & Path & In).
exists w;split;[eapply after_bind;eauto|exact In].
Qed.
(** The state at the cut: the prefix has returned normally and memory and globals are its result. *)
Corollary cut_state (p target:prog 64)(s:state 64 F)q u:prefix_target cut[]p=Some target ->free(before_mark cut p)=true ->
site q=true ->lreach p s q u ->
exists v pre,lreach target v q u /\caller_path cut target v p s /\reached p s target v /\evaluate(before_mark cut p,s)=(None,pre) /\memory_globals pre=memory_globals v.
Proof.
intros T O Q L;destruct(lexical_cut p target T O s q u Q L)as(v & Path & In).
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Run & Same).
exists v,pre;exact(conj In(conj Path(conj(cut_path_reaches _ _ _ _ _ Path)(conj Run Same)))).
Qed.
End Cut.
(** Calls of the named functions, as a mark that does not look at the tail *)
Definition calls_one(names:list funname)(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>existsb(fun g=>bool_decide(g=f))names|_=>false end.
Lemma calls_one_here names c f args:calls_here c f args ->existsb(fun g=>bool_decide(g=f))names=true ->calls_one names c=true.
Proof. intros H N;destruct c;cbn in H;try contradiction;destruct H as[-> _];exact N. Qed.
End Qz419d.

Module Qz419e.
(* CreateMessageLight for any result of the dispatch, copied by a script. *)
Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import SourceAllocation.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qz101e Qze07 Qze05 Qz12c Qzd Qz157f Qz45f Qz200 Qz96 Qz136 Qz24e Qz26 Qz1f41 Qz1f40 Qz1e Qz959 Qzb0 Qz2ef Qz7ca Qz7d9 Qz30f Qz1d0 Qz1248 Qz1e3 Qzf Qz1d85 Qz1029 Qz15 Qz11ad Qze06 Qz2f0b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma direct_child_message_cut {ow} input ctxt s0 k lower (a u h o:S) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "child_message")args ->
preserves_lexical_invocation(before_mark mark body)h(qbb o ev rec)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Ix Enter Body Fl.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(reached_cut_call mark _ _ _ _ _ _ _ _ Rd At Here)as(site' & R' & H').
pose proof(reached_exit_clock _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(cm_call_arenas start a frame_dispatch_call lower site' x args Map
(Qz45f.declaration_base _ _ _ D) U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs & _ & Look & _);rewrite C in Look.
destruct(child_entry_arguments(dec_clock x)vs p ls rt Look)as(-> & gas & bank & Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(function_body guestFn_child_message,set_locals ls(dec_clock x))C
ltac:(vm_compute;reflexivity) _ _ Body ex eq_refl).
}
pose proof Ga as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & _ & Order & _).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix)))as(q & Q & _ & Cap).
rewrite Sp in Q;injection Q as <-.
destruct(child_message_globals(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m & -> & Lo & Hi & Gm).
destruct(constructed_child_message_footprint(set_locals ls(dec_clock x))z fp sp gas bank(ValWord m)C Sp Fp Order Typed Body)as(region & Rlo & Rhi & Outside).
split.
- refine(light_scratch_keep x z o ev rec fp sp m Fe Gap Ga Fp Sp Lo ltac:(lia) Cap Gm _ (proj1 Ix)).
intros addr A;apply Outside;unfold outside_allocation;lia.
- apply(buffer_fields_transfer x z ev);[| |exact(proj2 Ix)].
+ change(globals z=globals x |+ (strlit "scratch_ptr",ValWord m))in Gm.
rewrite Gm,FLOOKUP_UPDATE;reflexivity.
+ intros i I;unfold buffer_offset in I;unfold gas_cell;apply Outside;unfold outside_allocation;right.
pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qz419e.

Module Qz419f.
(* ReceiptCreateChildLive for any result of the dispatch, copied by a script. *)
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
Import HostMemory.
Import extra.
Import Qz29c2 Qz101e Qze07 Qze05 Qzd Qz2f0b Qz157f Qz45f Qz200 Qz136 Qz24e Qz26 Qz1e Qz959 Qz2ef Qz2f29 Qz7ca Qz7d9 Qz30f Qz1d0 Qz30af Qz1248 Qz196e Qz1e3 Qz1a68 Qzf Qz1d85 Qz1029 Qze74 Qz15 Qze06 Qz30c3. Import Qz419e.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma creation_child_live_cut {ow} input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "child_message")args ->
preserves_lexical_invocation(before_mark mark body)h(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route (Ix & Quiet & Words & Idx & Pack) Enter Body Fl.
pose proof(direct_child_message_cut input ctxt s0 k lower a u h o ev rec mark body site args D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Ix Enter Body Fl)as Iz.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(reached_cut_call mark _ _ _ _ _ _ _ _ Rd At Here)as(site' & R' & H').
pose proof(reached_exit_clock _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(cm_call_arenas start a frame_dispatch_call lower site' x args Map
(Qz45f.declaration_base _ _ _ D) U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs & _ & Look & _);rewrite C in Look.
destruct(child_entry_arguments(dec_clock x)vs p ls rt Look)as(-> & gas & bank & Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(function_body guestFn_child_message,set_locals ls(dec_clock x))C
ltac:(vm_compute;reflexivity) _ _ Body ex eq_refl).
}
pose proof Ga as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Floor & Order & _).
destruct(constructed_child_message_footprint(set_locals ls(dec_clock x))z fp sp gas bank rv C Sp Fp Order Typed Body)as(region & Rlo & Rhi & Outside).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix)))as(q & Q & _ & Cap).
rewrite Sp in Q;injection Q as <-.
destruct(child_message_globals(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m & _ & _ & _ & Gm).
change(globals z=globals x |+ (strlit "scratch_ptr",ValWord m))in Gm.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
assert(Keep:forall b,w2n b+8<=scratchStart ->memory z b=memory x b).
{ intros b L;apply Outside;left;lia.
}
assert(High:forall b,w2n rec<=w2n b ->memory z b=memory x b).
{ intros b L;apply Outside;right;lia.
}
destruct(creation_above a e o x z ev rec Fe Gap Ix Iz High Quiet Words)as(Qz & Wz).
refine(conj Iz(conj Qz(conj Wz(conj _ _)))).
- refine(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first x z
(conj(proj1(proj1(proj1(proj1 Ix))))Idx) _ _ Dom Byte Keep)).
+ intros key I;cbn[table_global_keys List.map List.In]in I.
destruct I as[<-|[<-|[<-|[]]]];rewrite Gm,FLOOKUP_UPDATE;reflexivity.
+ rewrite Gm,FLOOKUP_UPDATE;reflexivity.
- refine(packet_reservations_trans a x z _ _ _ _ _ _ Pack _).
apply packet_reservations_low;[|intros b _ L;exact(Keep b L)].
intros X R;refine(runtime_tables_heap_frame x z _ _ _ _ _ _ R Dom Byte _ Keep).
intros key I;cbn[registered_handler_keys List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite Gm,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz419f.

Module Qz41a0.
(* ReceiptCreateNonceLive for any result of the dispatch, copied by a script. *)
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
Import HostMemory.
Import extra.
Import Qz2e9 Qz2346 Qz22cc Qz241f Qz29c2 Qz2448 Qz1a70 Qzd6e Qzd Qzb Qz1cc8 Qz2efe Qz2f01 Qz2f08 Qz2f09 Qz2f6d Qz1f43 Qz45e Qz200 Qz136 Qz24e Qz11a8 Qz1f41 Qz1f44 Qz1f46 Qz1e Qz95b Qz959 Qz2ef Qz7ca Qz30f Qz1d0 Qz2fa7 Qz30b2 Qz30af Qz1248 Qz1e3 Qzf Qz1d85 Qz1197 Qz1029 Qz15 Qz1a0 Qz30c1. Import Qz418e.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma creation_nonce_live_cut {ow} input ctxt s0 k lower (a u en o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->mapped en ->
frame_record ev ->w2n rec+104<=w2n ev ->
forall branch h root,(branch=gc_col /\root=gc_col \/branch=gc_rest2 /\root=before_mark sc_mark gc_rest2) ->
reached gc_body en branch h ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(exists child,contract_for h child msg) ->
forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation root h(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap branch h root Kind At Journal (child & Packet)
site args Here x p ls rt r z Route (Bank & Quiet & Words & Ix & Pack) Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(reached_trans _ _ _ _ _ _ R At)as Rh.
pose proof(lreach_reached _ _ _ _ Route)as Reach.
pose proof(path_mapped _ _ _ _ Mh Reach)as Mx.
assert(Visit:reached frame_dispatch_call a p(set_locals ls(dec_clock x))).
{ destruct Kind as[(-> & ->)|(-> & ->)].
- exact(reached_child _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Rh Reach)
(call_site_child x site _ args p ls rt Here Enter)).
- exact(proj2(cut_invocation_anchor_cut a u h x z sc_mark gc_rest2 site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)).
}
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit DRun Body)as Bound.
assert(Time:lower<=clock z)by lia.
assert(Hit:exists hit,lreach(nonce_part hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route.
}
destruct Hit as(hit & L).
pose proof Packet as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Act & _).
destruct(nonce_site h x child hit site args Mh Act L Here)as(Gas & Names & ->).
destruct(contract_at_live x child bs pl rows n bo arr tx log builder msg fence first
(contract_gas_for h x child msg Packet Gas Names) Ix)as(Tables & Floor & sender & Sender & Key).
assert(J:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "journal")=Some(ValWord log)).
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj1 journal_globals_fixed));exact Journal.
}
destruct Enter as(vs & Args & Lookup & _);
rewrite(proj1 Mx)in Lookup;
assert(Fn:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(function_body guestFn_increment_nonce,One)))by(vm_compute;reflexivity);
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & ->);
cbn[Qz2346.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as <-.
all: destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all: try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;
exact(evm_free_sound(function_body guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl)].
all: set(c:=set_locals ls(dec_clock x))in *;
pose proof(indexed_transfer_tables_same_data x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;
assert(Kc:Qz2448.readable_key bs tx msg fence first c sender)by
(destruct Key as[Sep|Created];[now left|right];
exact(created_key_keep x c _ _ _ _ _ _ (Qz1a70.preserve_reservations_frame x c _ _ _ _ _ eq_refl)Created)).
assert(Bz:Qz1f41.qbb o ev rec z).
{ refine(nonce_light input ctxt s0 k a c z o ev rec rv lower D Site Visit U P Body Time Fr Gap _ (qbb_data o x c ev rec eq_refl Bank)).
right;exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender.
exact(conj Tc(conj Addr(conj Kc(conj J Floor)))).
}
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Bank)))as(sp & Sp & LowSp & Hi).
destruct(indexed_nonce_high input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv sp
D Site Visit U P Mx Tc Addr Kc J Sp Floor Body Time)as(Post & High).
destruct(creation_above a e o x z ev rec Fr Gap Bank Bz (fun q H=>High q ltac:(lia) ltac:(lia)) Quiet Words)as(Q & W).
pose proof(proj1(dispatch_table_bounds input ctxt s0 k a _ c bs pl rows n bo arr tx log builder msg fence first D Site Visit (proj1 Tc) J))as Order.
refine(conj Bz(conj Q(conj W(conj(indexed_transfer_lookup z bs pl rows n bo arr tx log builder msg fence first Post Order)_)))).
refine(packet_reservations_trans a x z _ _ _ _ _ _ Pack _).
refine(packet_reservations_trans x c z _ _ _ _ _ _ (packet_reservations_frame x c _ _ _ _ _ _ eq_refl) _).
exact(indexed_nonce_packet input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv
D Site Visit U P Mx Tc Addr Kc J Floor Body Time).
Qed.
End Qz41a0.

Module Qz41a1.
(* CreateDeployLight for any result of the dispatch, copied by a script. *)
Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.

Import SourceAllocation.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qz1cd0 Qzd Qz136 Qz1cce Qz24e Qz208d Qz1e Qzfa Qz11ab Qz1d5 Qz2ef Qz7ca Qz1dd Qz30f Qz1d0 Qza0 Qzf Qz1d85 Qz15 Qz848 Qz1e2 Qz2f00 Qz1f46 Qz1f41 Qz200 Qz1029 Qz1248 Qz2f07 Qz2f18 Qz2f19 Qz2367 Qz959 Qzc41 Qz95b Qzf2c Qz1e3 Qz205c Qz45e Qzd81 Qzb Qz1f44 Qz2f1a. Import Qz418e.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma direct_account_deployable_cut {ow} input ctxt s0 k lower (a u h o:S) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "account_deployable")args ->
direct_seed (before_mark mark body) h(strlit "account_deployable") deploy_seed ->
preserves_lexical_invocation(before_mark mark body)h(qbb o ev rec)site(strlit "account_deployable")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor_cut a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low & Rp).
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
End Qz41a1.

Module Qz41a2.
(* CreateDeploySeed for any result of the dispatch, copied by a script. *)
Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import SourceAllocation.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qz234c Qz234b Qzd Qz2f2b Qz1cc8 Qz2f1a Qz2f1b Qz2f07 Qz2f2c Qz2f1f Qz2f1e Qz200 Qz24e Qz1e Qz95b Qz2ef Qz7ca Qz169d Qz1d0 Qz169b Qz1e3 Qzf Qz1029 Qz15 Qz2f2d.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Lemma creation_deploy_seed_cut {ow} input ctxt s0 k lower (a u s:S) ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a gc_rest1 s ->evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
mapped s ->creation_read_entry s ev ->
direct_seed (before_mark gc_m2 gc_rest1) s(strlit "account_deployable") deploy_seed.
Proof.
intros D start U P Site Rd DRun Low M Seed site args x p ls rt Here Route Enter.
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Route))as Mx.
change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")Qz234b.warm_args after_alive_cut)w site x)in L.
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
End Qz41a2.

Module Qz41a3.
(* ReceiptCreateDeployLive for any result of the dispatch, copied by a script. *)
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
Import HostMemory.
Import extra.
Import Qz2e9 Qz234c Qz234b Qz22cc Qz29c2 Qz1a70 Qzd Qzb Qz1cc8 Qz2f1a Qz2f6c Qz2f2d Qz2f2c Qz2f1f Qz2f64 Qz2f1d Qz2f1e Qz17d9 Qzda6 Qz200 Qz136 Qz24e Qzd9f Qz483 Qz2ef2 Qz1f46 Qz1e Qz95b Qz959 Qz2ef Qz7ca Qz36b Qz169d Qz30f Qz1d0 Qza0 Qz30bc Qz30bd Qz30bf Qz30af Qz769 Qz1248 Qz169b Qz1e3 Qzf Qz1d85 Qz1029 Qz15 Qz30c0. Import Qz41a1 Qz41a2 Qz418e.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma creation_deploy_live_cut {ow} input ctxt s0 k lower (a u s o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest1 s ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->creation_named_reads s ev bs tx msg fence first ca ->
calls_here site(strlit "account_deployable")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s
(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "account_deployable")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route (Ix0 & Quiet & Words & Ix & Pack) Enter Body Fl.
assert(Read:creation_read_entry s ev).
{ destruct Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & F).
exists bs,pl0,rows0,n0,bo0,arr0,tx,log0,builder0,msg,fence,first,ca;exact F.
}
pose proof(direct_account_deployable_cut input ctxt s0 k lower a u s o ev rec gc_m2 gc_rest1 site args
D U P Site R DRun Low M Fr Gap Here (creation_deploy_seed_cut input ctxt s0 k lower a u s ev D U P Site R DRun Low M Read)
x p ls rt r z Route Ix0 Enter Body Fl)as Iz.
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor_cut a u s x z gc_m2 gc_rest1 site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Route))as Mx.
change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")Qz234b.warm_args after_alive_cut)w site x)in L.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b & l & ty & val & fin & E & Call & _ & _ & Rest)].
+ exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+ rewrite warm_shape,alive_shape in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
destruct Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & _ & Ev & Link & Tr & K0 & C0 & I0 & Floor & Order & _).
destruct(creation_warm_lookup s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)
as(Nw & CreatedW & Iw & _).
assert(Kw:has_word w(strlit "contract_address")ca)by(unfold has_word;rewrite Nw;exact K0).
assert(Aw:active_child w ev).
{ destruct(creation_setter_view s w ev (load_table(memory s)ev 168) ca M K0 Ev
(conj(scalar_frame_access s ev 168 M Fr ltac:(lia) eq_refl)(load_cell_word s ev 168)) Warm)
as(en & endw & rv & Entry & Exit & _ & _ & _ & _ & RunW).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
unfold active_child;rewrite(f_equal globals Exit:globals w=globals endw),
(htab_set_frame_keys en endw _ (proj1 Me) RunW _ (or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
}
destruct(creation_key_after_alive input ctxt s0 k lower w fin b l ty val ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca
D U P (reached_trans _ _ _ _ _ _ Site Hit)(mapped_preserved _ _ _ _ Warm M) Floor Iw CreatedW Kw Order Aw E Call ltac:(lia))
as(Active & Iq & Cq & Kq).
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in *.
assert(Mq:mapped q)by exact(mapped_preserved _ _ _ _ Call (mapped_preserved _ _ _ _ Warm M)).
destruct(deploy_after_alive ev q x site args Mq Active Rest Here)as(G & Names & ->).
destruct(creation_gas_key q x ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca Fr Active G Names Iq Cq Kq)as(Created & K).
destruct Enter as(vs & Args & Look & _).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP guest_table(strlit "account_deployable")=Some([(strlit "addr",One)],(function_body guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Qz234b.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(function_body guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)
ltac:(vm_compute;reflexivity) _ _ Body ex eq_refl).
}
set(en:=set_locals ls(dec_clock x))in *.
pose proof(lookup_indexes_frame x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(created_key_keep x en bs tx msg fence first ca (preserve_reservations_frame x en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix0)))as(sp & Sp & Lo & Hi).
pose proof(proj1(proj1(proj1(proj1 Ix0))))as Ex.
destruct(deploy_post_packet (fun _ _=>True) input ctxt s0 k en z ev sp ca rv lower bs pl rows n bo arr tx log builder msg fence first
D V U P Body Lz Ex Sp Lo Floor Order Addr Cx Index)as(Pass & High).
destruct(deploy_post input ctxt s0 k en z ev sp ca rv lower bs pl rows n bo arr tx log builder msg fence first
D V U P Body Lz Ex Sp Lo Floor Order Addr Cx Index)as(_ & Post & _).
destruct(creation_above a e o x z ev rec Fr Gap Ix0 Iz (fun h H=>High h ltac:(lia)) Quiet Words)as(Q & WordsZ).
refine(conj Iz(conj Q(conj WordsZ(conj Post _)))).
refine(packet_reservations_trans a x z _ _ _ _ _ _ Pack _).
exact(packet_reservations_trans x en z _ _ _ _ _ _ (packet_reservations_frame x en _ _ _ _ _ _ eq_refl)Pass).
Qed.
End Qz41a3.

Module Qz41a4.
(* CreateWarmFromSender for any result of the dispatch, copied by a script. *)
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cd0 Qz2e9 Qz2346 Qz2462 Qz2448 Qz1a70 Qz17f3 Qz12c Qzd Qz1cc8 Qz2f34 Qz2f62 Qz2f63 Qz2f1e Qz45e Qz200 Qz96 Qz2d0 Qz136 Qzd9f Qz11a8 Qz2ef2 Qz1e Qz95b Qze13 Qz2ef Qz2f2a Qz2f2e Qz2f00 Qz2f29 Qz7ca Qz1d0 Qza0 Qz1e3 Qzf Qz15 Qzb4.
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import Qzb Qz1ccf Qz186a Qz23d0 Qz2f32 Qz22cc Qz2f1f Qz17d9 Qz2f64.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem named_reads_from_sender_cut {ow} input ctxt s0 k lower(a u h w:S) ev bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
mapped h ->named_sender h ev bs tx msg fence first ->reached gc_body h gc_rest1 w ->
creation_warm_row w ev /\
(forall ca,has_word h(strlit "contract_address")ca ->created_key h bs tx msg fence first ca ->
linked_slot h msg 152 ->creation_named_reads w ev bs tx msg fence first ca).
Proof.
intros Decl start U P Site Rd DRun Cut M
(pl & rows & n & bo & arr & log & builder & sp & Fr & Ev & Emp & Idx & Target & Floor & Order & Sp & LoSp & Le & Link) Rw.
destruct(warming_origin h w M Rw)as(x & p & ls & rt & rv & z & Path & Enter & Body & Frame & LocalSender).
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
pose proof At as SiteX;rewrite sender_binding in SiteX.
pose proof(reached_child _ _ _ _ _ _ SiteX(bound_run _ _ _ _ _ x p ls rt Enter))as Child.
pose proof(proj1 Idx)as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & Msg & First & _).
change(w2n hp<=scratchStart)in Hi.
destruct(readable_sender_path h x ev bs tx msg fence first (proj1 M) Fr Ev Emp Target ltac:(lia) Path)
as(Clear & addr & KeyAt & Key0 & _).
pose proof(clear_outer h x ev Fr Clear)as Outer.
destruct(outer_effect h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_ & Pass).
destruct Outer as(D & B & Keys & Writes).
pose proof(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first h x
(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity) D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(readable_key_regions bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs & Args & Lookup & _).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & ->).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as <-.
assert(Phase:readable_phase true x tx addr).
{ destruct(readable_key_reads bs tx msg fence first x addr Key (proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(key_facts_of_lookup x bs tx addr (proj2(proj2 Ix))(band_lookup_key x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res.
}

set(c:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Rd Child)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Into.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(lookup_indexes_frame x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ic.
assert(Kc:readable_key bs tx msg fence first c addr).
{ refine(readable_key_regions bs tx msg fence first x c addr _ Key).
intros owns R;exists owns;exact(conj(preserve_reservations_frame x c bs tx msg fence first eq_refl owns R)(fun _ _ X=>X)).
}
destruct(creator_getter_cells input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Ic Addr Kc Floor Order Body ltac:(lia))as(Move & Post & Cells & Linked).
pose proof(lookup_indexes_frame z w _ _ _ _ _ _ _ _ _ _ _ _ Frame Post)as Iw.
enough(W:gas_cell w ev 168=gas_cell w msg 152).
{ split;[exact(creation_runtime_row w ev bs pl rows n bo arr tx log builder msg fence first (proj1 Iw) W)|].
intros ca Ca Created Init.
assert(Tr:linked_slot w msg 152).
{ apply(warm_link_data z w msg Frame);apply Linked;apply(warm_link_data x c msg eq_refl).
refine(warm_link_below h x bs pl rows n bo arr tx log builder msg fence first hp (proj1 Idx)(proj1 Ix) Ptr D B _ Init).
intros q0 _ A;apply Writes;left;lia.
}
exists pl,rows,n,bo,arr,log,builder.
refine(conj Fr(conj _(conj W(conj Tr(conj _(conj _(conj Iw(conj Floor _)))))))).
- rewrite(f_equal globals Frame:globals w=globals z).
assert(Mc:mapped c)by exact(path_mapped _ _ _ _ M Child).
rewrite(get_account_frame_keys c z _ (proj1 Mc)Body _ (or_introl eq_refl)).
change(active_child x ev);unfold active_child;rewrite(proj1 Clear);exact Ev.
- pose proof(sequence_spine_path warming_head warming_clear warming_closed gc_body warming_spine h w gc_rest1 (proj1 M) Rw eq_refl)as Route.
unfold has_word;rewrite(caller_path_keeps (strlit "contract_address") _ _ _ _ _ Route ltac:(vm_compute;reflexivity));exact Ca.
- exact(created_key_keep z w bs tx msg fence first ca(preserve_reservations_frame z w _ _ _ _ _ Frame)
(created_key_keep c z bs tx msg fence first ca Move
(created_key_keep x c bs tx msg fence first ca(preserve_reservations_frame x c _ _ _ _ _ eq_refl)
(created_key_regions h x bs tx msg fence first ca Pass Created)))).
- split;[exact Order|].
exists sp,addr;split.
+ rewrite(f_equal globals Frame:globals w=globals z).
assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))
by(change(globals c)with(globals x);rewrite(proj1 Clear);exact Sp).
exact(get_account_returns_scratch c z sp rv (path_mapped _ _ _ _ M Child) Spx Body).
+ split;[exact LoSp|split].
* unfold has_word;rewrite LocalSender;exact KeyAt.
* refine(readable_key_regions bs tx msg fence first c w addr _ Kc).
intros X R;exists X;split;[|auto].
exact(preserve_reservations_frame z w _ _ _ _ _ Frame X(Move X R)).
}
change(gas_cell(state_frame w)ev 168=gas_cell(state_frame w)msg 152);rewrite Frame.
change(gas_cell z ev 168=gas_cell z msg 152);rewrite(Cells 152 ltac:(lia)).
change(gas_cell z ev 168=gas_cell x msg 152).
assert(MsgX:gas_cell x msg 152=gas_cell h msg 152).
{ unfold gas_cell;apply Writes;left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
}
rewrite MsgX,<-Link.
destruct Clear as(G & _ & _ & Keep).
transitivity(gas_cell x ev 168).
- assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))
by(change(globals c)with(globals x);rewrite G;exact Sp).
destruct Fr as(Lo & Roof & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Roof.
assert(Off:w2n(ev+n2w 168)%w=w2n ev+168)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
exact(readable_account_high input ctxt s0 k c z rv (ev+n2w 168)%w sp lower bs pl rows n bo arr tx log builder msg fence first
Decl Into (proj1 Ic) addr (readable_frame true x c tx addr eq_refl Phase) Addr Spx ltac:(lia) ltac:(lia) U P Body ltac:(lia)).
- unfold gas_cell;apply Keep;intros i In E;apply Qzb4.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;cbn in In;lia.
Qed.
End Qz41a4.

Module Qz41a5.
(* CreateDirectOwned for any result of the dispatch, copied by a script. *)
Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.

Import SourceAllocation.
Import Base.
Import words.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qz2f05 Qz505 Qzd Qz7aa Qz259 Qzb Qze93 Qz200 Qz136 Qz1cce Qz1ccc Qz24e Qz26 Qz1f45 Qz208d Qz1f41 Qz1f44 Qz1f46 Qz1e Qz95b Qzfa Qz2ef Qz7ca Qz30f Qz1d0 Qz1e3 Qz1177 Qzd81 Qzf Qz1ac8 Qz1d85 Qz15 Qz1e2 Qz2f00 Qz1248 Qz1029 Qz2f07 Qz2f1a Qz45e Qz22cb Qzf20 Qz11a8.
Import alignment.
Import Qz2f1b. Import Qz418e.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Lemma direct_alive_readable_cut {ow} input ctxt s0 k lower (a u h o:state 64 HostMemory.HostMemory) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "is_account_alive")args ->
direct_seed (before_mark mark body) h(strlit "is_account_alive") readable_rt ->
preserves_lexical_invocation(before_mark mark body)h(qbb o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor_cut a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low & Rp).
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
End Qz41a5.

Module Qz41a6.
(* ReceiptCreateAliveLive for any result of the dispatch, copied by a script. *)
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
Import HostMemory.
Import extra.
Import Qz2e9 Qz234b Qz22cc Qz29c2 Qz1a70 Qzd Qzb Qz2f16 Qz1cc8 Qz2e89 Qz2f1b Qz2f1f Qz2f64 Qz2f1d Qz2f1e Qze93 Qz17d9 Qz200 Qz136 Qz24e Qz483 Qz2ef2 Qz1f46 Qz1e Qz2ef Qz7ca Qz169d Qz30f Qz1d0 Qza0 Qz30b4 Qz30af Qz30b6 Qz30bb Qz1248 Qz169b Qz1e3 Qzf Qz1d85 Qz1029 Qz15 Qz30bc. Import Qz41a5 Qz418e.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma creation_alive_live_cut {ow} input ctxt s0 k lower (a u s o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest1 s ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->creation_named_reads s ev bs tx msg fence first ca ->
calls_here site(strlit "is_account_alive")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s
(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route (Ix0 & Quiet & Words & Ix & Pack) Enter Body Fl.
assert(Read:creation_read_entry s ev).
{ destruct Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & F).
exists bs,pl0,rows0,n0,bo0,arr0,tx,log0,builder0,msg,fence,first,ca;exact F.
}
pose proof(direct_alive_readable_cut input ctxt s0 k lower a u s o ev rec gc_m2 gc_rest1 site args
D U P Site R DRun Low M Fr Gap Here (creation_alive_seed s ev M Read)
x p ls rt r z Route Ix0 Enter Body Fl)as Iz.
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor_cut a u s x z gc_m2 gc_rest1 site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")Qz234b.warm_args after_alive_cut)w site x)in L.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b & l & ty & val & fin & _ & _ & _ & _ & Rest)].
2:{ exfalso;exact(no_call_reach _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)).
}
pose proof(proj2 Here)as Eq;subst args.
destruct Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & _ & Ev & Link & Tr & K0 & C0 & I0 & Floor & Order & _).
destruct(creation_warm_lookup s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)
as(Names & Created & _).
assert(K:has_word w(strlit "contract_address")ca)by(unfold has_word;rewrite Names;exact K0).
destruct Enter as(vs & Args & Look & _).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(no_dispatch_nonfee_error(strlit "is_account_alive")ltac:(vm_compute;reflexivity) _ _ _ _ Look (set_locals ls(dec_clock w)) z ex (proj1 Mx) Body).
}
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Qz234b.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock w))in *.
pose proof(lookup_indexes_frame w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(created_key_keep w en bs tx msg fence first ca (preserve_reservations_frame w en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(executing_scratch_ptr w ev rec(proj1(proj1 Ix0)))as(sp & Sp & Lo & Hi).
destruct(creation_alive_packet (fun _ _=>True) input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first ca sp
D V U P Lz Floor Index Addr Cx Sp Lo Body)as(Pass & High).
pose proof(proj1(created_alive_post input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first ca
D V U P Body Lz Floor ltac:(pose proof(proj1 Order);lia) Index Cx Addr))as Post.
destruct(creation_above a e o w z ev rec Fr Gap Ix0 Iz (fun q H=>High q ltac:(lia)) Quiet Words)as(Q & W).
refine(conj Iz(conj Q(conj W(conj Post _)))).
refine(packet_reservations_trans a w z _ _ _ _ _ _ Pack _).
exact(packet_reservations_trans w en z _ _ _ _ _ _ (packet_reservations_frame w en _ _ _ _ _ _ eq_refl)Pass).
Qed.
End Qz41a6.

Module Qz41a7.
(* CreateDirectRead for any result of the dispatch, copied by a script. *)
Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.

Import SourceAllocation.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qz1cd0 Qzd Qzb Qze93 Qz136 Qz1cce Qz24e Qz208d Qz1f44 Qz1e Qzfa Qz11ab Qz1d5 Qz2ef Qz7ca Qz1dd Qz30f Qz1d0 Qzf2c Qza0 Qz1e3 Qzd81 Qzf Qz1d85 Qz15 Qz1e2 Qz2f06 Qz2f00 Qz1f46 Qz1f41 Qz200 Qz1029 Qz1248 Qz2f07. Import Qz418e.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma direct_get_account_cut {ow} input ctxt s0 k lower (a u h o:S) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "get_account")args ->
direct_seed (before_mark mark body) h(strlit "get_account") readable_rt ->
preserves_lexical_invocation(before_mark mark body)h(qbb o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Cut M Fe Gap Here Seeds x p ls rt r z Route Ix Enter Body Fl.
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor_cut a u h x z mark body site _ args p ls rt r lower Rd DRun Cut At Here Enter Body)as(Low & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Re.
destruct(Seeds site args x _ ls rt Here Route Enter)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Kp & Ka).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(qbb_data o x _ ev rec eq_refl Ix).
destruct(executing_scratch_ptr _ ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(readable_account_light input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
End Qz41a7.

Module Qz41a8.
(* ReceiptCreateSenderLive for any result of the dispatch, copied by a script. *)
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cd0 Qz2e9 Qz21df Qz21e0 Qz2346 Qz29c2 Qz2462 Qz2448 Qz233d Qz12c Qzd Qz1cc8 Qz2f07 Qz2f34 Qz2f62 Qz2f66 Qze93 Qz362 Qz45e Qz200 Qz96 Qz2d0 Qz136 Qz24e Qzd9f Qz1c4c Qz11a8 Qz1c07 Qz1f41 Qz1f46 Qz1e Qze13 Qz2ef Qz2f2a Qz2f2e Qz2f00 Qz7ca Qz30f Qz1d0 Qz3033 Qz1248 Qz1e3 Qzf Qz1d85 Qz1029 Qz15 Qz1e2.
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import Qz30af. Import Qz41a7 Qz418e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma creation_sender_live_cut {ow} input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->active_child h ev ->empty_word h ->
lookup_indexes h bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
calls_here site(strlit "get_account")args ->
preserves_lexical_invocation(before_mark gc_m1 gc_body)h
(creation_live a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "get_account")args.
Proof.
intros Decl start U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route
(Ix0 & Quiet & Words & Index & Pack) Enter Body Fl.
assert(Iz:qbb o ev rec z).
{ refine(direct_get_account_cut input ctxt s0 k lower a u h o ev rec gc_m1 gc_body site args
Decl U P Site R DRun Low M Fr Gap Here (sender_runtime h M _) x p ls rt r z Route Ix0 Enter Body Fl).
exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;auto.
}
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(creation_sender_path h x site args (proj1 M) At Here)as(Path & ->).
pose proof(proj1 Idx)as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & Msg & First & _).
change(w2n hp<=scratchStart)in Hi.
destruct(readable_sender_path h x ev bs tx msg fence first (proj1 M) Fr Ev Emp Target ltac:(lia) Path)
as(Clear & addr & KeyAt & Key0 & _).
pose proof(clear_outer h x ev Fr Clear)as Outer.
destruct(outer_effect h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_ & Pass).
pose proof(readable_key_regions bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs & Args & Lookup & _).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & _).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as <-.
destruct(cut_invocation_anchor_cut a u h x z gc_m1 gc_body site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
assert(Phase:readable_phase true x tx addr).
{ destruct(readable_key_reads bs tx msg fence first x addr Key (proj2(proj2 Index)))as[[Band|Above]|[Res _]].
- left;exact(proj1(key_facts_of_lookup x bs tx addr (proj2(proj2 Index))(band_lookup_key x bs pl rows n bo arr tx log builder msg fence first addr Index Band))).
- left;left;exact(conj(proj1(proj2(proj2 Index)))Above).
- right;exact Res.
}
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs0 & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lookup(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
}
set(c:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(lookup_indexes_data x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
pose proof(readable_key_regions bs tx msg fence first h c addr
(regions_frame h x c _ _ _ _ _ eq_refl Pass)Key0)as Kc.
destruct(creator_getter_cells input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Ic Addr Kc Floor Order Body Lz)as(_ & Post & _).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix0)))as(sp & Sp & Lo & HiSp).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory x q).
{ intros qq B;exact(readable_account_high input ctxt s0 k c z rv qq sp lower bs pl rows n bo arr tx log builder msg fence first
Decl Into (proj1 Ic) addr (readable_frame true x c tx addr eq_refl Phase) Addr Sp ltac:(lia) ltac:(lia) U P Body Lz).
}
destruct(creation_above a e o x z ev rec Fr Gap Ix0 Iz High Quiet Words)as(Q & W).
refine(conj Iz(conj Q(conj W(conj Post _)))).
refine(packet_reservations_trans a x z _ _ _ _ _ _ Pack _).
refine(packet_reservations_trans x c z _ _ _ _ _ _ (packet_reservations_frame x c _ _ _ _ _ _ eq_refl) _).
exact(receipt_getter_packet (fun _ _=>True) input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
Decl Into U P Body Lz Floor addr (readable_key_reads bs tx msg fence first c addr Kc (proj2(proj2 Ic))) Addr Ic).
Qed.
End Qz41a8.

Module Qz41a9.
(* ReceiptCreateRegisteredSender for any result of the dispatch, copied by a script. *)
Import Qz3169 Qz31df Qz848.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cd0 Qz2e9 Qz21df Qz2346 Qz2276 Qz2462 Qz2448 Qzd77 Qzd Qz1cc8 Qz2e89 Qz2f62 Qze93 Qz45e Qz200 Qz2d0 Qz136 Qz24e Qzd9f Qz26 Qzd6c Qz11a8 Qz487 Qz1f46 Qz1e Qze13 Qz1abf Qz1abb Qz2ef Qz2f2a Qz7ca Qz30f Qz1d0 Qz130e Qz2fea Qz31e1 Qz30af Qz31d8 Qz3033 Qz1248 Qz205c Qz1e3 Qzf Qz1029 Qz15 Qz1e2 Qz31ce Qz31cd Qza12.
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import Qz31e3. Import Qz418e Qz41a8.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma creation_sender_registered_cut {ow} sel ws kb input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->active_child h ev ->empty_word h ->
lookup_indexes h bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
calls_here site(strlit "get_account")args ->
preserves_lexical_invocation(before_mark gc_m1 gc_body)h
(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "get_account")args.
Proof.
intros Decl start builder Work Before After U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route
(L & Seed & Snap) Enter Body Fl.
split;[exact(creation_sender_live_cut input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first site args
Decl U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route L Enter Body Fl)|].
destruct L as(_ & _ & _ & Index & _).
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(creation_sender_path h x site args (proj1 M) At Here)as(Path & ->).
pose proof(proj1 Idx)as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & Msg & First & _).
change(w2n hp<=scratchStart)in Hi.
destruct(readable_sender_path h x ev bs tx msg fence first (proj1 M) Fr Ev Emp Target ltac:(lia) Path)
as(Clear & addr & KeyAt & Key0 & _).
pose proof(clear_outer h x ev Fr Clear)as Outer.
destruct(outer_effect h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_ & Pass).
pose proof(readable_key_regions bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs & Args & Lookup & _).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & _).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as <-.
destruct(cut_invocation_anchor_cut a u h x z gc_m1 gc_body site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs0 & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "get_account")Dn _ _ _ _ Lookup(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
}
set(c:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(lookup_indexes_data x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
pose proof(readable_key_regions bs tx msg fence first h c addr
(regions_frame h x c _ _ _ _ _ eq_refl Pass)Key0)as Kc.
destruct(pinned_frame cacheTag x c bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Seed)
as(RT & item & address & items & Place & Gap0 & Loc & Above & Rows & Sep).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 Decl)|exact(declaration_domain guestAst _ s0 Decl)]).
assert(Mode:account_key_phase true c tx addr /\ account_block_key c bs addr \/
table_resident_key_at c tx 8 20 addr /\table_resident_key_at c bs 72 20 addr).
{ destruct(readable_key_reads bs tx msg fence first c addr Kc (proj2(proj2 Ic)))as[SepKey|New];[left|now right].
apply(key_facts_of_lookup c bs tx addr (proj2(proj2 Ic))).
destruct SepKey as[KeyLow|UpperKey];[exact(paid_low_key c bs pl rows n bo arr tx log builder msg fence first addr Ic KeyLow)|now left].
}
destruct(dispatch_getter_rows_placed input ctxt s0 k lower a c z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (pin_floor tx cacheTag) items addr rv ws item kb
Decl M0 Site Rp U P (conj Place Rows) Before After Floor Work Mode Addr Body Lz)as(Post & Next).
split.
2:{ exact(account_snapshot_trans a x z bs tx Snap(account_snapshot_trans x c z bs tx
(account_snapshot_frame x x c bs tx eq_refl(account_snapshot_start x bs tx))
(get_account_snapshot_mode input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
Decl Into U P Body Lz Floor (proj1 Ic) addr Mode Addr))).
}
split.
+ exact(proj1(receipt_getter_packet sel input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
Decl Into U P Body Lz Floor addr (readable_key_reads bs tx msg fence first c addr Kc (proj2(proj2 Ic))) Addr Ic sel RT)).
+ exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.
Lemma creation_registered_prefix_cut {ow} sel ws kb input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->readable_target bs tx msg fence first h ev ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->
evaluate(before_mark gc_m1 gc_body,h)=(r,t) ->launch_flow r ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel t.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
refine(creation_checked_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After h t _ r create_get
(proj1 creation_pointer_checks)M Fr Gap L _ Run Flow).
intros site f args Name Here;unfold create_get in Name;apply bool_decide_spec in Name;subst f.
destruct (proj1 L) as(((St & _) & _) & _ & _ & Ix & _).
destruct(proj1 St)as(Ev & _ & Emp & _).
exact(creation_sender_registered_cut sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first site args
D Work Before After U P Site R DRun Low M Fr Gap Ev Emp Ix Target Floor Order Here).
Qed.
End TrackCache.
End Qz41a9.

Module Qz41aa.
(* ReceiptCreateRegisteredStages for any result of the dispatch, copied by a script. *)
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2448 Qz2e3 Qz143a Qzdaa Qz1bd7 Qz1cc8 Qz2e89 Qz45e Qz200 Qz136 Qz24e Qzd6c Qz483 Qz1c2d Qz487 Qz1d1 Qz1e Qze13 Qz2ef Qz7ca Qz30f Qz1d0 Qz130e Qza0 Qza1 Qz2fea Qz31e1 Qz31e3 Qz2fe9 Qz1248 Qzf Qz15 Qz1c54 Qz31cd Qza12.
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Import Qz31e4. Import Qz41a9.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section LocalWrite.
Context (a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(buf msg fence first ws kb:word 64)(sel:word 64->N->Prop).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Local Abbreviation Live:=(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel).
Local Lemma creation_registered_stage (en:S) p mark c yes b (s t:S) r arm:
mapped en ->frame_record ev ->w2n rec+104<=w2n ev ->
prefix_target mark [] p=Some(Seq(If c yes panLang.Skip)b) ->
(forall y v,evaluate(before_mark mark p,s)=(v,y) ->launch_flow v ->Live y) ->
checked_extra_effects reject_special(create_direct arm)yes=true ->
(forall u,reached gc_body en yes u ->forall site f args,arm f=true ->calls_here site f args ->
preserves_lexical_invocation yes u Live site f args) ->
reached gc_body en p s ->evaluate(p,s)=(r,t) ->finish_or_error r ->
Live t \/exists m last,reached gc_body en b m /\Live m /\evaluate(b,m)=(r,last) /\state_frame t=state_frame last.
Proof.
intros M Fr Gap Cut Prefix L ArmSites Root Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/
exists u last,caller_path mark(Seq(If c yes panLang.Skip)b)u p s /\
reached gc_body en(Seq(If c yes panLang.Skip)b)u /\evaluate(Seq(If c yes panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(checked_prefix_path _ _ _ _ Cut _ _ _ _ _ Root Run)as(u & last & Path & Site & _ & Bind).
right;exists u,last;auto.
- exact(throwing_prefix_path _ _ _ Cut _ _ _ _ _ _ Root Run).
}
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Go:launch_flow r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u & last & Path & Site & Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(caller_path_exit_frame _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(before_mark_state _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(Prefix pre None Exec Logic.I)as Ipre.
assert(Iu:Live u).
{ pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(mapped_preserved _ _ _ _ Exec Ms)as Mp.
refine(creation_registered_data cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After pre u Fr Gap
(eq_sym Data) _ _ Ipre).
- rewrite(proj2 Mu),(proj2 Mp);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec)))),
(reached_byte_order _ _ _ _ Root);reflexivity.
}
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c yes panLang.Skip,u)=(v,m) ->launch_flow v ->Live m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try (injection E as <- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(creation_checked_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After u m _ v arm L (path_mapped _ _ _ _ M Site) Fr Gap Iu (ArmSites u SiteB) E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <- <-;exact Iu.
}
destruct(seq_split _ _ _ _ _ Bind)as[(m & Test & Rest)|(_ & Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test))
(conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;exact(creation_registered_data cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After last t Fr Gap
(f_equal (@memory_globals HostMemory.HostMemory) Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Arm last r Test Go)).
Qed.
End LocalWrite.




End TrackCache.
End Qz41aa.

Module Qz41ab.
(* ReceiptCreateRegisteredAlive for any result of the dispatch, copied by a script. *)
Import Qz31e2 Qz3169 Qz31d3 Qzd80.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2e9 Qz505 Qz234b Qz22cc Qz1a70 Qz2359 Qzd77 Qzd Qzb Qz1cc8 Qz2e89 Qz2f1f Qz2f64 Qz2f1d Qz2f1e Qze93 Qz17d9 Qz45e Qz200 Qz136 Qz24e Qz26 Qzd6c Qz11a8 Qz483 Qz2ef2 Qz1f46 Qz1e Qz95b Qz2ef Qz7ca Qz169d Qz30f Qz1d0 Qz130e Qza0 Qz30bc Qz30b4 Qz31e1 Qz31e4 Qz31e5 Qz31e6 Qz31d7 Qz1248 Qz169b Qz1e3 Qzf Qz1d85 Qz1029 Qz15 Qz31ce Qz31cd Qza12.
Import Parameters SourceSemantics.
Import extra.
Import Qz31e7. Import Qz41a4 Qz418e Qz41a6 Qz41aa.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(function_body guestFn_op_selfdestruct).
Local Theorem created_alive_rows_placed input ctxt s0 k sys (en z o:S) ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target ws item items:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=frame_dispatch_call in
let builder:=BuilderKeyBuffer buf in
let C:=@destruction_state HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in
reached Qz15.entry_call start main sys ->reached main sys(function_body guestFn_is_account_alive)en ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock z ->w2n sponge_frontier<=w2n bs ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
has_word en(strlit "addr")target ->created_key en bs tx msg fence first target ->
C en ->evaluate(function_body guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z /\account_snapshot en z bs tx.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[function_body body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b [ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:Qz1d0.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Enter with Qz1d0.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with (function_body guestFn_get_account_optional) in Run end.
destruct(evaluate(function_body guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
assert(Child:reached(function_body guestFn_is_account_alive)en(function_body guestFn_get_account_optional)x)
by(eapply reached_child;[apply reached_root|cbn[function_body body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(lookup_indexes_data en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(created_key_reads x bs tx msg fence first target
(created_key_keep en x _ _ _ _ _ _ (preserve_reservations_frame en x _ _ _ _ _ eq_refl) Mode)(proj2(proj2 I)))as(Kp & Kb).
destruct(read_optional_snapshot input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Sys At) U P B ltac:(lia) Sponge (proj1 I) target (or_intror(conj Kp Kb)) eq_refl)as(Ry & Sxy).
assert(Mid:C y).
{ destruct(destruction_same bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After en x eq_refl Live)as(Rows & Place & Cache).
split.
- exact(resident_rows input ctxt s0 k x y _ lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items
D (reached_trans _ _ _ _ _ _ Sys At) U P B ltac:(lia) Sponge Before After target Kp Kb eq_refl Rows).
- exact(dispatch_optional_cache input ctxt s0 k sys x y _ lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys At U P B ltac:(lia) Layout Sponge target (or_intror(conj Kp Kb)) eq_refl Cache Place).
}
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(mapped_preserved _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(arithmetic_read_only_sound _ (arithmetic_reader_sound 12) _ Check u last _ (proj1 My) Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom & _ & Byte & _).
split.
2:{ refine(account_snapshot_trans en x _ bs tx
(account_snapshot_frame en en x bs tx eq_refl(account_snapshot_start en bs tx)) _).
refine(account_snapshot_trans x y _ bs tx Sxy _).
lazymatch goal with |- account_snapshot y ?st bs tx=>refine(account_snapshot_frame y last st bs tx eq_refl _) end.
refine(interval_accounts y _ bs pl rows n bo arr tx log builder msg fence first
(message_table_regions bs pl rows n bo arr tx log builder fence first) Ry (fun _ _ W=>W) Dom Byte _).
intros q _ _ _ _;exact(f_equal(fun g=>fst g q)Data).
}
apply(destruction_move bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After y _);[|exact Mid].
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.
Lemma creation_alive_registered_cut {ow} sel ws kb input ctxt s0 k lower (a u s o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest1 s ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->creation_named_reads s ev bs tx msg fence first ca ->
calls_here site(strlit "is_account_alive")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s
(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "is_account_alive")args.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route (L0 & Bundle & Snap) Enter Body Fl.
split;[exact(creation_alive_live_cut input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0 & Quiet & Words & Ix & Pack).
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor_cut a u s x z gc_m2 gc_rest1 site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")Qz234b.warm_args after_alive_cut)w site x)in L.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b & l & ty & val & fin & _ & _ & _ & _ & Rest)].
2:{ exfalso;exact(no_call_reach _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)).
}
pose proof(proj2 Here)as Eq;subst args.
destruct Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & _ & Ev & Link & Tr & K0 & C0 & I0 & Floor & Order & _).
destruct(creation_warm_lookup s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)
as(Names & Created & _).
assert(K:has_word w(strlit "contract_address")ca)by(unfold has_word;rewrite Names;exact K0).
destruct Enter as(vs & Args & Look & _).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(no_dispatch_nonfee_error(strlit "is_account_alive")ltac:(vm_compute;reflexivity) _ _ _ _ Look (set_locals ls(dec_clock w)) z ex (proj1 Mx) Body).
}
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Qz234b.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
set(en:=set_locals ls(dec_clock w))in *.
pose proof(lookup_indexes_frame w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(created_key_keep w en bs tx msg fence first ca (preserve_reservations_frame w en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(executing_scratch_ptr w ev rec(proj1(proj1 Ix0)))as(sp & Sp & Lo & Hi).
destruct(creation_alive_packet (fun _ _=>True) input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first ca sp
D V U P Lz Floor Index Addr Cx Sp Lo Body)as(Pass & High).
destruct(pinned_frame cacheTag w en bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Bundle)
as(RT & item & address & items & Place & Gap0 & Loc & Above & Rows & Sep).
destruct(created_alive_rows_placed input ctxt s0 k a en z e rv lower kb bs pl rows n bo arr tx log buf address msg fence first (pin_floor tx cacheTag) ca ws item items
D Site Rp U P Lz Floor Before After Work Index Addr Cx (conj Rows Place) Body)as((Next & Post) & Step).
split;[|exact(account_snapshot_trans a w z bs tx Snap
(account_snapshot_trans w en z bs tx (account_snapshot_frame w w en bs tx eq_refl(account_snapshot_start w bs tx)) Step))].
split;[exact(proj1(Pass sel RT))|].
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.


End TrackCache.
End Qz41ab.

Module Qz41ac.
(* ReceiptCreateRegisteredDeploy for any result of the dispatch, copied by a script. *)
Import Qz31df Qz3169.
Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.

Import SourceAllocation.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qz2e9 Qz234c Qz22cb Qz234b Qz22cc Qz2367 Qz1a70 Qzd77 Qzd Qzb Qz1cc8 Qz2f2c Qz2f34 Qz2f1f Qz2f64 Qz2f1d Qz2f1e Qz17d9 Qz45e Qzda6 Qz200 Qz136 Qz1ccf Qz24e Qzd9f Qz26 Qzd6c Qz11a8 Qz483 Qz2ef2 Qz1f46 Qz1e Qz95b Qze13 Qz959 Qz2ef Qz7ca Qz36b Qz169d Qz1dd Qz30f Qz1d0 Qz130e Qza0 Qz31e0 Qz30bd Qz30c0 Qz31e1 Qz31e7 Qz31d8 Qz3033 Qz769 Qz1248 Qzc41 Qz205c Qz169b Qz1e3 Qzf Qz1d85 Qz1029 Qz15 Qz8a6 Qz9f8 Qz2e83 Qz31ce Qz31cd Qza12 Qz31e8. Import Qz418e Qz41a3 Qz41ab.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma deploy_entry:function_body guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof.
reflexivity.
Qed.
Local Theorem deploy_snapshot sel ws kb main sys input ctxt s0 k (en z:S) sp target ret lower bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
(forall p u,reached main sys p u ->FLOOKUP(globals u)nibble_key=FLOOKUP(globals(startup_mpt_state start))nibble_key) ->
reached Qz15.entry_call start main sys ->reached main sys(function_body guestFn_account_deployable)en ->
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(function_body guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->has_word en(strlit "addr")target ->
created_key en bs tx msg fence first target ->
lookup_indexes en bs pl rows n bo arr tx log builder msg fence first ->
pinned_bundle cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pinned_bundle cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel /\Qz3169.account_snapshot en z bs tx.
Proof.
intros D start builder Origin Sys Sub Work Before After U P Run Low Sp Floor Sponge Order Addr Created Ix Seed.
pose proof(reached_trans _ _ _ _ _ _ Sys Sub)as Visit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qz26.declaration_domain guestAst _ s0 D)).
assert(C:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(path_code _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run,Sub.
destruct(binding_returns_with_clock _ _ _ _ _ _ _ _ _ _ (reached_root _ _) Run)
as(vs & body & ls & rt & value & mid & last & Args & Lookup & ReadSite & Get & Post & Tail & Frame & _).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in * end.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(created_key_keep en e bs tx msg fence first target
(preserve_reservations_frame en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(creator_getter_cells input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value
D Root U P (lookup_indexes_frame en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
eq_refl (or_intror CeKey) Sponge Order Get ltac:(lia))as(Pass & Im & Cells & _).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:has_word x(strlit "addr")target)by(unfold has_word,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(lookup_indexes_frame mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(created_key_keep e mid bs tx msg fence first target Pass CeKey)as(Al & _ & Owned).
pose proof(proj2(address_queries mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
pose proof(get_account_returns_scratch e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
pose proof(lookup_indexes_frame en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ie.
destruct(created_key_reads e bs tx msg fence first target CeKey(proj2(proj2 Ie)))as(Tx & Bl).
destruct(pinned_frame cacheTag en e bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Seed)
as(RT & item & address & items & Place & Gap0 & Loc & Above & Rows & Sep).
destruct(root_getter_rows_placed input ctxt s0 k lower main sys e mid bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (pin_floor tx cacheTag) items target value ws item kb
D Origin Map Sys (reached_trans _ _ _ _ _ _ Sub ReadSite) U P (conj Place Rows) Before After Sponge Work (or_intror(conj Tx Bl)) eq_refl Get ltac:(lia))as(Placed & Next).
pose proof(receipt_getter_packet sel input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia) Sponge target (or_intror(conj Tx Bl)) eq_refl Ie)as P1.
assert(Px:pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb sel).
2:{ destruct(checks_bundle cacheTag sel ws kb main sys input ctxt s0 k x last sp target ret lower bs pl rows n bo arr tx log buf msg fence first
D Origin Sys (reached_trans _ _ _ _ _ _ Sub Post) Work Before After U P Tail ltac:(lia) Sx Floor Sponge Key
(table_resident_key_frame mid x _ _ _ _ eq_refl Bk) Ixx Px)as(Last & Snap).
split;[exact(pinned_frame cacheTag last z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Last)|].
pose proof(get_account_snapshot_mode input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia) Sponge (proj1 Ie) target (or_intror(conj Tx Bl)) eq_refl)as Read.
exact(account_snapshot_frame en last z bs tx Frame(account_snapshot_trans en x last bs tx
(account_snapshot_frame en mid x bs tx eq_refl(account_snapshot_trans en e mid bs tx
(account_snapshot_frame en en e bs tx eq_refl(account_snapshot_start en bs tx)) Read)) Snap)).
}
apply(pinned_frame cacheTag mid x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl).
split;[exact(proj1(P1 sel RT))|].
exists item,address,items;exact(conj Placed(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.
Lemma creation_deploy_registered_cut {ow} sel ws kb input ctxt s0 k lower (a u s o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_rest1 s ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->mapped s ->
frame_record ev ->w2n rec+104<=w2n ev ->creation_named_reads s ev bs tx msg fence first ca ->
calls_here site(strlit "account_deployable")args ->
preserves_lexical_invocation(before_mark gc_m2 gc_rest1)s
(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "account_deployable")args.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route (L0 & Bundle & Snap) Enter Body Fl.
split;[exact(creation_deploy_live_cut input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0 & Quiet & Words & Ix & Pack).
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(cut_invocation_anchor_cut a u s x z gc_m2 gc_rest1 site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ Route))as Mx.
change(lreach (Seq warm_call after_create_warm)s site x)in Route.
destruct(lreach_seq_inv _ _ _ _ _ Route)as[[-> _]|[L|(w & Warm & L)]].
- contradiction.
- exfalso;exact(no_call_reach _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")Qz234b.warm_args after_alive_cut)w site x)in L.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b & l & ty & val & fin & E & Call & _ & _ & Rest)].
+ exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+ rewrite warm_shape,alive_shape in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
destruct Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & _ & Ev & Link & Tr & K0 & C0 & I0 & Floor & Order & _).
destruct(creation_warm_lookup s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)
as(Nw & CreatedW & Iw & _).
assert(Kw:has_word w(strlit "contract_address")ca)by(unfold has_word;rewrite Nw;exact K0).
assert(Aw:active_child w ev).
{ destruct(creation_setter_view s w ev (load_table(memory s)ev 168) ca M K0 Ev
(conj(scalar_frame_access s ev 168 M Fr ltac:(lia) eq_refl)(load_cell_word s ev 168)) Warm)
as(en & endw & rv & Entry & Exit & _ & _ & _ & _ & RunW).
assert(Me:mapped en)by(change(mapped(state_frame en));rewrite Entry;exact M).
unfold active_child;rewrite(f_equal globals Exit:globals w=globals endw),
(htab_set_frame_keys en endw _ (proj1 Me) RunW _ (or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
}
destruct(creation_key_after_alive input ctxt s0 k lower w fin b l ty val ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca
D U P (reached_trans _ _ _ _ _ _ Site Hit)(mapped_preserved _ _ _ _ Warm M) Floor Iw CreatedW Kw Order Aw E Call ltac:(lia))
as(Active & Iq & Cq & Kq).
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in *.
assert(Mq:mapped q)by exact(mapped_preserved _ _ _ _ Call (mapped_preserved _ _ _ _ Warm M)).
destruct(deploy_after_alive ev q x site args Mq Active Rest Here)as(G & Names & ->).
destruct(creation_gas_key q x ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca Fr Active G Names Iq Cq Kq)as(Created & K).
destruct Enter as(vs & Args & Look & _).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP guest_table(strlit "account_deployable")=Some([(strlit "addr",One)],(function_body guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Look)as(addr & -> & Addr & ->).
cbn[Qz234b.warm_args extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as <-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(function_body guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)
ltac:(vm_compute;reflexivity) _ _ Body ex eq_refl).
}
set(en:=set_locals ls(dec_clock x))in *.
pose proof(lookup_indexes_frame x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(created_key_keep x en bs tx msg fence first ca (preserve_reservations_frame x en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix0)))as(sp & Sp & Lo & Hi).
pose proof(proj1(proj1(proj1(proj1 Ix0))))as Ex.
destruct(deploy_snapshot sel ws kb frame_dispatch_call a input ctxt s0 k en z sp ca rv lower bs pl rows n bo arr tx log buf msg fence first
D (fun p u=>dispatch_nibble_origin input ctxt s0 k a p u D Site) Site Rp Work Before After U P Body Lz Sp Lo Floor Order Addr Cx Index
(pinned_frame cacheTag x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Bundle))as(Pin & Step).
exact(conj Pin(account_snapshot_trans a x z bs tx Snap
(account_snapshot_trans x en z bs tx (account_snapshot_frame x x en bs tx eq_refl(account_snapshot_start x bs tx)) Step))).
Qed.


End TrackCache.
End Qz41ac.

Module Qz41ad.
(* ReceiptDeployRows for any result of the dispatch, copied by a script. *)
Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import SourceAllocation.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qz2f05 Qz2e9 Qz21dd Qz234c Qz235d Qz234b Qz22cc Qz241f Qz235e Qz2448 Qz1a70 Qzd6e Qzd Qzb Qz2f16 Qz1cc8 Qz2f6c Qz2f8b Qz2f88 Qz2f68 Qz2f71 Qz18d8 Qz45e Qz200 Qz96 Qz136 Qzd9f Qz118c Qz11a8 Qz2ef2 Qz1e Qz95b Qze13 Qzfa Qz2ef Qz2f2a Qz2f29 Qz7ca Qz1d0 Qz2fa7 Qz1e3 Qzf Qz1197 Qz15 Qz1a0 Qz9b.
Import extra.
Import Qz2ffa.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Opaque evaluate guest_table dispatcher guestAst.
Import ListNotations.
Theorem receipt_nonce_path_cut {ow} msg input ctxt s0 k lower (a u en t:S) branch:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a gc_body en ->evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
mapped en ->reached gc_body en branch t ->(branch=gc_col \/branch=gc_rest2) ->
(forall w s,reached gc_body en gc_rest1 w ->evaluate(warm_call,w)=(None,s) ->deploy_for msg a s) ->
exists child,contract_for t child msg.
Proof.
intros D start U P Site Rd Run Low M At Arms Ready.
destruct(nonce_branch_path en t branch (proj1 M) At Arms)as(w & Enter & Path).
pose proof(path_mapped _ _ _ _ M Enter)as Mw.
pose proof Enter as E;rewrite warm_shape,alive_shape in E,Path.
destruct(Qz18d8.path_seq _ _ _ _ _ _ Path eq_refl)as(s & Warm & Tail).
pose proof(Ready w s Enter Warm)as Start.
pose proof(mapped_preserved _ _ _ _ Warm Mw)as Ms.
destruct(nonce_bind _ _ _ _ _ _ _ Tail)as(b & ls & rt & v & z & Call & Body & Sh & Ty & Rest).
pose proof(reached_child _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Rd E)(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ s _ _ _ Call))as Hit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit Run Body)as Ck.
pose proof(receipt_alive_index msg input ctxt s0 k lower a s z b ls rt v D U P
(reached_trans _ _ _ _ _ _ Site Hit)Ms Start Call Body ltac:(lia))as Post.
set(q:=set_var(strlit "alive")v(set_locals(locals s)z))in *.
pose proof(reached_child _ _ _ _ _ _ W(continuation_run _ _ _ _ _ s _ _ _ _ _ Call Body Sh Ty))as Q.
assert(Mq:mapped q)by exact(mapped_preserved _ _ _ _ Body Ms).
pose proof Post as(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca & sender & ev & sp &
_ & _ & _ & _ & _ & _ & Active & _).
destruct(nonce_after_alive ev q t Mq Active Rest)as(x & Reach & Gas & Names & PathX).
pose proof(receipt_gas_index msg a q x ev Post Active Gas Names)as X.
unfold deploy_site in PathX,Reach.
destruct(nonce_bind _ _ _ _ _ _ _ PathX)as(p & l & ty & val & last & Inp & Check & Shape & Ty2 & End).
pose proof(Qz18d8.path_at _ _ _ _ End eq_refl)as ->.
pose proof(reached_child _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Q Reach)(bound_run _ _ _ _ _ x _ _ _ Inp))as Visit.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit Run Check)as Time.
pose proof(reached_child _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Q Reach)
(continuation_run _ _ _ _ _ x _ _ _ _ _ Inp Check Shape Ty2))as After.
refine(receipt_deploy_pass msg input ctxt s0 k lower a x last p l ty val D U P
(reached_trans _ _ _ _ _ _ Site Visit)(path_mapped _ _ _ _ Mq Reach) X Inp Check ltac:(lia) _).
exact(dispatch_journal input ctxt s0 k a _ _ _ D Site After (proj1 journal_globals_fixed)).
Qed.
End Qz41ad.

Module Qz41ae.
(* ReceiptWarmContract for any result of the dispatch, copied by a script. *)
Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import SourceAllocation.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qz1cd0 Qz2e9 Qz2346 Qz234b Qz22cc Qz241c Qz23d0 Qz2462 Qz2448 Qz1a70 Qz17f3 Qz12c Qzd Qzb Qz1cc8 Qz2f34 Qz2f92 Qz2f01 Qz2f8f Qz2f32 Qz2f69 Qz2f62 Qz1f43 Qz2f1d Qz2f63 Qz2f1e Qz17d9 Qz186a Qz45e Qzda6 Qz200 Qz96 Qz136 Qz1ccf Qz1ccc Qzd9f Qz26 Qz118c Qz11a8 Qz1f41 Qz2ef2 Qz1f46 Qz1e Qz95b Qze13 Qz2ef Qz2f2a Qz2f2e Qz2f00 Qz2f29 Qz7ca Qz36b Qz1d0 Qza0 Qza1 Qz2fa7 Qz2ffa Qz769 Qz1e3 Qzf Qz1197 Qz15 Qz1a0 Qzdfe Qz2f5e Qzb4 Qz2ffb.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Theorem receipt_from_sender_cut {ow} input ctxt s0 k lower(a u h w:S) ev bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a gc_body h ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
mapped h ->named_indexed_sender a h ev bs tx msg fence first ->reached gc_body h gc_rest1 w ->
creation_warm_row w ev /\
(forall ca,has_word h(strlit "contract_address")ca ->created_key h bs tx msg fence first ca ->
linked_slot h msg 152 ->receipt_entry msg a w ev).
Proof.
intros Decl start U P Site Rd DRun Cut M
(pl & rows & n & bo & arr & log & builder & sp & Fr & Ev & Emp & Idx & Target & Floor & Order & Sp & LoSp & Le & Link & Tables & J) Rw.
destruct(warming_origin h w M Rw)as(x & p & ls & rt & rv & z & Path & Enter & Body & Frame & LocalSender).
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
pose proof At as SiteX;rewrite sender_binding in SiteX.
pose proof(reached_child _ _ _ _ _ _ SiteX(bound_run _ _ _ _ _ x p ls rt Enter))as Child.
pose proof(proj1 Idx)as(hp & old & fresh & warm & Ptr & Align & Hi & _ & _ & _ & Msg & First & _).
change(w2n hp<=scratchStart)in Hi.
destruct(readable_sender_path h x ev bs tx msg fence first (proj1 M) Fr Ev Emp Target ltac:(lia) Path)
as(Clear & addr & KeyAt & Key0 & _).
pose proof(clear_outer h x ev Fr Clear)as Outer.
destruct(outer_effect h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_ & Pass).
destruct Outer as(D & B & Keys & Writes).
pose proof(proj2(sender_index_heap ev bs pl rows n bo arr tx log builder msg fence first h x
(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity) D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(readable_key_regions bs tx msg fence first h x addr Pass Key0)as Key.
destruct Enter as(vs & Args & Lookup & _).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & ->).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as <-.
assert(Phase:readable_phase true x tx addr).
{ destruct(readable_key_reads bs tx msg fence first x addr Key (proj2(proj2 Ix)))as[[Low|High]|[Res _]].
- left;exact(proj1(key_facts_of_lookup x bs tx addr (proj2(proj2 Ix))(band_lookup_key x bs pl rows n bo arr tx log builder msg fence first addr Ix Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ix)))High).
- right;exact Res.
}

set(c:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Rd Child)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Into.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(lookup_indexes_frame x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ic.
assert(Kc:readable_key bs tx msg fence first c addr).
{ refine(readable_key_regions bs tx msg fence first x c addr _ Key).
intros owns R;exists owns;exact(conj(preserve_reservations_frame x c bs tx msg fence first eq_refl owns R)(fun _ _ X=>X)).
}
destruct(creator_getter_cells input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Ic Addr Kc Floor Order Body ltac:(lia))as(Move & Post & Cells & Linked).
pose proof(lookup_indexes_frame z w _ _ _ _ _ _ _ _ _ _ _ _ Frame Post)as Iw.
enough(W:gas_cell w ev 168=gas_cell w msg 152).
{ split;[exact(creation_runtime_row w ev bs pl rows n bo arr tx log builder msg fence first (proj1 Iw) W)|].
intros ca Ca Created Init.
assert(Tr:linked_slot w msg 152).
{ apply(warm_link_data z w msg Frame);apply Linked;apply(warm_link_data x c msg eq_refl).
refine(warm_link_below h x bs pl rows n bo arr tx log builder msg fence first hp (proj1 Idx)(proj1 Ix) Ptr D B _ Init).
intros q0 _ A;apply Writes;left;lia.
}
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,ca.
refine(conj Fr(conj _(conj W(conj Tr(conj _(conj _(conj Iw(conj Floor _)))))))).
- rewrite(f_equal globals Frame:globals w=globals z).
assert(Mc:mapped c)by exact(path_mapped _ _ _ _ M Child).
rewrite(get_account_frame_keys c z _ (proj1 Mc)Body _ (or_introl eq_refl)).
change(active_child x ev);unfold active_child;rewrite(proj1 Clear);exact Ev.
- pose proof(sequence_spine_path warming_head warming_clear warming_closed gc_body warming_spine h w gc_rest1 (proj1 M) Rw eq_refl)as Route.
unfold has_word;rewrite(caller_path_keeps (strlit "contract_address") _ _ _ _ _ Route ltac:(vm_compute;reflexivity));exact Ca.
- exact(created_key_keep z w bs tx msg fence first ca(preserve_reservations_frame z w _ _ _ _ _ Frame)
(created_key_keep c z bs tx msg fence first ca Move
(created_key_keep x c bs tx msg fence first ca(preserve_reservations_frame x c _ _ _ _ _ eq_refl)
(created_key_regions h x bs tx msg fence first ca Pass Created)))).
- split;[exact Order|].
exists sp,addr;split.
+ rewrite(f_equal globals Frame:globals w=globals z).
assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))
by(change(globals c)with(globals x);rewrite(proj1 Clear);exact Sp).
exact(get_account_returns_scratch c z sp rv (path_mapped _ _ _ _ M Child) Spx Body).
+ split;[exact LoSp|].
split;[|split;[|split;[|exact J]]].
* unfold has_word;rewrite LocalSender;exact KeyAt.
* refine(readable_key_regions bs tx msg fence first c w addr _ Kc).
intros X R;exists X;split;[|auto].
exact(preserve_reservations_frame z w _ _ _ _ _ Frame X(Move X R)).
* assert(F:table_heap_frame h c hp hp).
{ constructor;[exact Ptr| |exact Align|split;[apply N.le_refl|exact Hi]| | |exact D|exact B|].
- change(heap_ptr_at x hp);unfold heap_ptr_at;rewrite(proj1 Clear);exact Ptr.
- exact(f_equal(fun g=>FLOOKUP g(strlit "bs"))(proj1 Clear)).
- exact(f_equal(fun g=>FLOOKUP g(strlit "ts"))(proj1 Clear)).
- intros arg Range;apply Writes;left;lia.
}
destruct Tables as(Rm & Reads & Fields & Links).
pose proof(indexed_table_heap_frame h c bs pl rows n bo arr tx log builder msg fence first hp hp Rm Reads Fields Links F)as Tc.
refine(indexed_transfer_tables_same_data z w _ _ _ _ _ _ _ _ _ _ _ _
(f_equal memory_globals Frame)(f_equal memaddrs Frame)(f_equal be Frame) _).
destruct Kc as[Sep|Contract].
-- exact(indexed_getter_separated input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Tc Addr Sep Floor Body ltac:(lia)).
-- exact(proj1(creation_account input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Tc Addr Contract Floor Body ltac:(lia))).
}
change(gas_cell(state_frame w)ev 168=gas_cell(state_frame w)msg 152);rewrite Frame.
change(gas_cell z ev 168=gas_cell z msg 152);rewrite(Cells 152 ltac:(lia)).
change(gas_cell z ev 168=gas_cell x msg 152).
assert(MsgX:gas_cell x msg 152=gas_cell h msg 152).
{ unfold gas_cell;apply Writes;left;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
}
rewrite MsgX,<-Link.
destruct Clear as(G & _ & _ & Keep).
transitivity(gas_cell x ev 168).
- assert(Spx:FLOOKUP(globals c)(strlit "scratch_ptr")=Some(ValWord sp))
by(change(globals c)with(globals x);rewrite G;exact Sp).
destruct Fr as(Lo & Roof & _);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Roof.
assert(Off:w2n(ev+n2w 168)%w=w2n ev+168)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
exact(readable_account_high input ctxt s0 k c z rv (ev+n2w 168)%w sp lower bs pl rows n bo arr tx log builder msg fence first
Decl Into (proj1 Ic) addr (readable_frame true x c tx addr eq_refl Phase) Addr Spx ltac:(lia) ltac:(lia) U P Body ltac:(lia)).
- unfold gas_cell;apply Keep;intros i In E;apply Qzb4.offset_equal in E;change(dimword 64)with 18446744073709551616 in *;cbn in In;lia.
Qed.
End Qz41ae.

Module Qz41af.
(* ReceiptCreateRegisteredBody for any result of the dispatch, copied by a script. *)
Import Qz329d Qz3169.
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
Import HostMemory.
Import extra.
Import Qz2e9 Qz2346 Qz22cc Qz241f Qz2448 Qz1a70 Qzd6e Qzd77 Qzd Qzb Qz1cc8 Qz2f92 Qz2f08 Qz2f6d Qz1f43 Qz2f64 Qz17d9 Qz200 Qz136 Qz24e Qzd6c Qz483 Qz1f46 Qz1e Qz95b Qz959 Qz2ef Qz7ca Qz30f Qz1d0 Qz130e Qza0 Qz2fa7 Qz30c1 Qz31e1 Qz31e8 Qz2ffa Qz2ffb Qz1248 Qz1e3 Qzf Qz1197 Qz1029 Qz15 Qza01 Qz31ce Qz31cd Qza12 Qz329e. Import Qz418e Qz41a0 Qz41ac Qz41ad Qz41ae.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma creation_nonce_registered_cut {ow} sel ws kb input ctxt s0 k lower (a u en o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->mapped en ->
frame_record ev ->w2n rec+104<=w2n ev ->
forall branch h root,(branch=gc_col /\root=gc_col \/branch=gc_rest2 /\root=before_mark sc_mark gc_rest2) ->
reached gc_body en branch h ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(exists child,contract_for h child msg) ->
forall site args,calls_here site(strlit "increment_nonce")args ->
preserves_lexical_invocation root h(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "increment_nonce")args.
Proof.
intros D start builder Work High Before After U P Site R DRun Low M Fr Gap branch h root Kind At Journal (child & Packet)
site args Here x p ls rt r z Route (Live & Bundle & Snap) Enter Body Fl.
split;[exact(creation_nonce_live_cut input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site R DRun Low M Fr Gap branch h root Kind At Journal (ex_intro _ child Packet)
site args Here x p ls rt r z Route Live Enter Body Fl)|].
destruct Live as(Bank & Quiet & Words & Ix & Pack).
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(reached_trans _ _ _ _ _ _ R At)as Rh.
pose proof(lreach_reached _ _ _ _ Route)as Reach.
pose proof(path_mapped _ _ _ _ Mh Reach)as Mx.
assert(Visit:reached frame_dispatch_call a p(set_locals ls(dec_clock x))).
{ destruct Kind as[(-> & ->)|(-> & ->)].
- exact(reached_child _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Rh Reach)
(call_site_child x site _ args p ls rt Here Enter)).
- exact(proj2(cut_invocation_anchor_cut a u h x z sc_mark gc_rest2 site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)).
}
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit DRun Body)as Bound.
assert(Time:lower<=clock z)by lia.
assert(Hit:exists hit,lreach(nonce_part hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route.
}
destruct Hit as(hit & L).
pose proof Packet as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Act & _).
destruct(nonce_site h x child hit site args Mh Act L Here)as(Gas & Names & ->).
destruct(contract_at_live x child bs pl rows n bo arr tx log builder msg fence first
(contract_gas_for h x child msg Packet Gas Names) Ix)as(Tables & Floor & sender & Sender & Key).
assert(J:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "journal")=Some(ValWord log)).
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj1 journal_globals_fixed));exact Journal.
}
destruct Enter as(vs & Args & Lookup & _);
rewrite(proj1 Mx)in Lookup;
assert(Fn:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(function_body guestFn_increment_nonce,One)))by(vm_compute;reflexivity);
destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & ->);
cbn[Qz2346.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as <-.
all: destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all: try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;
exact(evm_free_sound(function_body guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl)].
all: set(c:=set_locals ls(dec_clock x))in *;
pose proof(indexed_transfer_tables_same_data x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;
assert(Kc:Qz2448.readable_key bs tx msg fence first c sender)by
(destruct Key as[Sep|Created];[now left|right];
exact(created_key_keep x c _ _ _ _ _ _ (Qz1a70.preserve_reservations_frame x c _ _ _ _ _ eq_refl)Created)).
destruct(indexed_nonce_snapshot cacheTag sel ws kb input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log buf msg fence first rv
D Work High Site Visit U P Mx Tc Addr Kc J Floor Body Time
(pinned_frame cacheTag x c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Bundle))as(Pin & Step).
exact(conj Pin(account_snapshot_trans a x z bs tx Snap
(account_snapshot_trans x c z bs tx (account_snapshot_frame x x c bs tx eq_refl(account_snapshot_start x bs tx)) Step))).
Qed.


End TrackCache.
End Qz41af.

Module Qz41b0.
(* ReceiptCreateRegisteredLaunch for any result of the dispatch, copied by a script. *)
Import Qz3169 Qz31d4.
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
Import HostMemory.
Import extra.
Import Qz22cc Qz21e1 Qz2e3 Qz143a Qzd77 Qz101e Qzdaa Qz17f3 Qze07 Qze05 Qzd Qzb Qz1cc8 Qz2e89 Qz2f92 Qz1f43 Qz2f0d Qz157f Qz45f Qz17d9 Qz200 Qz136 Qz24e Qz26 Qzd6c Qz483 Qz1c2d Qz487 Qz1d1 Qz1e Qz959 Qz2ef Qz7ca Qz7d9 Qz30f Qz1d0 Qz130e Qza0 Qza1 Qz30c3 Qz31e1 Qz329e Qz2fed Qz31cf Qz1248 Qz1e3 Qzf Qz1d85 Qz1029 Qz15 Qza01 Qz1c54 Qze06 Qz31cd Qza12 Qz329f. Import Qz419f Qz41af.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation prefix:=(before_mark sc_mark gc_rest2).
Lemma creation_child_registered_cut {ow} sel ws kb input ctxt s0 k lower (a u h o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body h ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "child_message")args ->
preserves_lexical_invocation(before_mark mark body)h(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "child_message")args.
Proof.
intros D start builder Before After U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route (Live & Bundle & Snap) Enter Body Fl.
split;[exact(creation_child_live_cut input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first mark body site args
D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Live Enter Body Fl)|].
destruct Live as(Ix & Quiet & Words & Idx & Pack).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain _ _ _ D)]).
pose proof(lreach_reached _ _ _ _ Route)as At.
destruct(reached_cut_call mark _ _ _ _ _ _ _ _ Rd At Here)as(site' & R' & H').
pose proof(reached_exit_clock _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(cm_call_arenas start a frame_dispatch_call lower site' x args Map
(Qz45f.declaration_base _ _ _ D) U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs & _ & Look & _);rewrite C in Look.
destruct(child_entry_arguments(dec_clock x)vs p ls rt Look)as(-> & gas & bank & Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(evm_free_sound(function_body guestFn_child_message,set_locals ls(dec_clock x))C
ltac:(vm_compute;reflexivity) _ _ Body ex eq_refl).
}
pose proof Ga as(hp & fp & sp & (_ & Fp & Sp) & _ & _ & Floor & Order & _).
destruct(constructed_child_message_footprint(set_locals ls(dec_clock x))z fp sp gas bank rv C Sp Fp Order Typed Body)as(region & Rlo & Rhi & Outside).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix)))as(q & Q & _ & Cap).
rewrite Sp in Q;injection Q as <-.
destruct(child_message_globals(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m & _ & _ & _ & Gm).
change(globals z=globals x |+ (strlit "scratch_ptr",ValWord m))in Gm.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
assert(Keep:forall b,w2n b+8<=scratchStart ->memory z b=memory x b).
{ intros b L;apply Outside;left;lia.
}
split;[|exact(account_snapshot_trans a x z bs tx Snap
(pin_low_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel x z Bundle Dom Byte Keep))].
apply(refund_bundle cacheTag x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After);[|exact Bundle].
refine(refund_trans x (set_locals ls(dec_clock x)) z (refund_same x (set_locals ls(dec_clock x)) eq_refl) (refund_scratch _ _ _ _ Body _ Keep)).
intros key Diff;rewrite Gm,FLOOKUP_UPDATE;destruct(decide _)as[E|E];[exfalso;apply Diff;auto|reflexivity].
Qed.


End TrackCache.
End Qz41b0.

Module Qz41b1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235d Qz22cc Qz241f Qz2416 Qz2412 Qz2423 Qz2427 Qz235e Qz240a Qz2448 Qz1a70 Qzd6e Qz12c Qzd Qzb Qz1cc8 Qz2f82 Qz2f12 Qz2f08 Qz2f83 Qz2f81 Qz1f43 Qz13e3 Qz45e Qz200 Qz96 Qz136 Qze0d Qzd9f Qz26 Qz118c Qz1eda Qz1f41 Qz1e Qz95b Qz2ef Qz2f2a Qz7ca Qz1d0 Qza0 Qz2fa6 Qz1e3 Qz1a68 Qzf Qz1d85 Qz1197 Qz15 Qz1a0 Qz209 Qz9b.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Parameters SourceSemantics SourceAllocation.
Import lemmas.
Import extra.
Import Qz21d6 Qze09 Qze07 Qze05 Qze06 Qzb0 Qzfa Qz822 Qz2fa7 Qz1029 Qz169b Qz169d Qz30f Qz40c8.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
(** * The facts at the call of start_child in generic_create, on the path to the call *)
Lemma marker_reach (s x:S)k f g q c:
code s=guest_table ->FLOOKUP guest_table f=Some([],(panLang.Return(Var Global g),One)) ->
lreach(DecCall k One f [] q)s c x ->calls_here c(strlit "start_child")sc_args ->
exists v,FLOOKUP(globals s)g=Some v /\lreach q(set_var k v(set_locals(locals s)(set_locals FEMPTY(dec_clock s))))c x /\
reached(DecCall k One f [] q)s q(set_var k v(set_locals(locals s)(set_locals FEMPTY(dec_clock s)))).
Proof.
intros C Fn L Here.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & _)|(b & ls & rt & v & z & Entry & Run & Shape & Ty & Tail)].
{ cbn in Here;destruct Here as[_ E];discriminate E. }
assert(Step:reached(DecCall k One f [] q)s q(set_var k v(set_locals(locals s)z)))by
exact(reached_child _ _ _ _ _ _ (reached_root _ _)(continuation_run _ _ _ _ _ s _ _ _ _ _ Entry Run Shape Ty)).
destruct Entry as(vs & Args & Look & _);injection Args as <-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(FLOOKUP _ _)eqn:E in Run;try discriminate Run.
destruct(_<=?_)in Run;[injection Run as <- <-|discriminate Run];eexists;split;[exact E|split;[exact Tail|exact Step]].
Qed.
Lemma message_reach (x w:S)c ev sp fp ca sender:
mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp) ->
FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->w2n ev+280<=dimword 64 ->
has_word x(strlit "contract_address")ca ->has_word x(strlit "sender_address")sender ->
has_word x(strlit "child_mark")sp ->has_word x(strlit "child_mem_mark")fp ->
lreach creation_message x c w ->calls_here c(strlit "start_child")sc_args ->
exists m,reached creation_message x c w /\
has_word w(strlit "cm")m /\has_word w(strlit "contract_address")ca /\
has_word w(strlit "child_mark")sp /\has_word w(strlit "child_mem_mark")fp /\
memaddrs x m /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\
globals w=globals x |+ (strlit "scratch_ptr",ValWord m) /\
gas_cell w m 16=panSem.Word sender /\gas_cell w m 32=panSem.Word ca /\
gas_cell w m 152=gas_cell x ev 168 /\gas_cell w m 160=gas_cell x ev 176 /\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory w a=memory x a).
Proof.
intros M E Sp Fp Ord Parent Roof Ca Sender Mark MemMark L Here.
pose proof(lreach_reached _ _ _ _ L)as Visit.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & _)|(b & ls & rt & val & t & Entry & Body & Shape & Ty & Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs & Args & Fn & _);rewrite(proj1 M)in Fn.
destruct(child_entry_arguments(dec_clock x) vs b ls rt Fn)as(-> & gas & bank & Typed).
destruct(creation_formals x vs ls rt sender ca Args Fn Sender Ca)as(Caller & To).
set(en:=set_locals ls(dec_clock x))in *.
destruct(child_message_inherits_access en t ev fp sp gas bank val (proj1 M) E Sp Fp Ord Parent Roof Typed Body)
as(m & -> & Valid & Low & High & A & B).
destruct(constructed_child_addresses en t fp sp gas bank sender ca (ValWord m)
(proj1 M) Sp Fp Ord Typed Caller To Body)as(m' & [= <-] & From & Dest).
destruct(child_message_globals en t fp sp (ValWord m) (proj1 M) Sp Fp Ord Body)as(m' & [= <-] & _ & _ & Globals).
destruct(constructed_child_message_footprint en t fp sp gas bank (ValWord m)
(proj1 M) Sp Fp Ord Typed Body)as(region & Above & Limit & Outside).
assert(w=set_var(strlit "cm")(ValWord m)(set_locals(locals x)t)).
{ destruct(lreach_seq_inv _ _ _ _ _ Tail)as[(-> & _)|[In|(z & _ & In)]].
- contradiction Here.
- inversion In as[|p1 s1 q1 u1 Before Step];subst;[reflexivity|exfalso].
assert(Stop:forall p2 s2,lreach sc_call(set_var(strlit "cm")(ValWord m)(set_locals(locals x)t))p2 s2 ->p2=sc_call).
{ clear;intros p2 s2 R;induction R as[|p s q u R IH Down];[reflexivity|rewrite IH in Down;inversion Down]. }
rewrite(Stop _ _ Before)in Step;inversion Step.
- exfalso;inversion In as[|p1 s1 q1 u1 Before Step];subst;[contradiction Here|].
assert(Stop:forall p2 s2,lreach(panLang.Return(panLang.Const(n2w 1)))z p2 s2 ->p2=panLang.Return(panLang.Const(n2w 1))).
{ clear;intros p2 s2 R;induction R as[|p s q u R IH Down];[reflexivity|rewrite IH in Down;inversion Down]. }
rewrite(Stop _ _ Before)in Step;inversion Step. }
subst w;exists m;split;[exact Visit|].
split;[|split;[|split;[|split]]].
1-4:unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
refine(conj Valid(conj Low(conj High(conj Globals(conj From(conj Dest(conj A(conj B _)))))))).
intros a H;apply Outside;unfold outside_allocation;lia.
Qed.
Theorem site_contract_for msg input ctxt s0 k lower (d s w:S) ev rec c:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d gc_rest2 s ->
late_run lower frame_dispatch_call d ->
contract_for s ev msg ->executing_stack_state s ev rec ->
lreach gc_rest2 s c w ->calls_here c(strlit "start_child")sc_args ->launch_for w msg.
Proof.
intros D start U P Root Rd Late I Stack L Here.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as M.
set(slot:=match gc_rest2 with Dec _ _ e _=>e|_=>panLang.Const(n2w 0) end).
set(store:=match gc_rest2 with Dec _ _ _ (Seq p _)=>p|_=>panLang.Skip end).
change(lreach(Dec(strlit "reservoir")One slot (Seq store(Seq nonce_call(nonce_tail false))))s c w)in L.
destruct(lreach_dec_inv _ _ _ _ _ _ _ L)as[(-> & _)|(v & V & Sh & L1)];[contradiction Here|].
set(x:=set_var(strlit "reservoir")v s)in L1.
assert(X:reached gc_rest2 s (Seq store(nonce_arm false))x).
{ eapply reached_child;[apply reached_root|apply dec_run;[exact V|exact Sh]]. }
assert(G:gas_phrase ev store)by(apply gas_write;vm_compute;reflexivity).
pose proof(proj1(proj1 Stack))as A.
assert(Lx:gas_locals s x).
{ intros k0 I0;unfold x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct I0 as[->| ->];reflexivity. }
destruct(lreach_seq_inv _ _ _ _ _ L1)as[(-> & _)|[Bad|(y & Write & L2)]];[contradiction Here|exfalso;exact(no_call_reach _ _ _ _ _ _ Bad Here ltac:(vm_compute;reflexivity))|].
destruct(G x y None M A (or_introl eq_refl)Write)as(Gas0 & Loc0).
pose proof(reached_child _ _ _ _ _ _ X(seq_right_run _ _ _ _ Write))as Path.
assert(Names:gas_locals s y)by(intros k0 I0;exact(eq_trans(Loc0 eq_refl k0 I0)(Lx k0 I0))).
assert(Gas:gas_step s y ev)by exact Gas0.
destruct(contract_gas_for s y ev msg I Gas Names)as(bs & pl & rows & n & bo & arr & tx & log & builder & fence & first & ca & sender &
Fr & Act & T & Addr & Key & J & Floor & Ca & New).
pose proof(path_mapped _ _ _ _ M Path)as Mx.
destruct(lreach_seq_inv _ _ _ _ _ L2)as[(-> & _)|[Bad|(after & Call & L3)]];[contradiction Here|exfalso;exact(no_call_reach _ _ _ _ _ _ Bad Here ltac:(vm_compute;reflexivity))|].
destruct(returning_local_call y after None _ _ Call)as(pc & l & sh & rv & fin & (vs & Args & Lookup & Tick) & Nonce & Out & Loc).
assert(Enter:Qz1d0.entry_call y (strlit "increment_nonce") Qz2346.sender_args pc l sh)by(exists vs;auto).
cbn[Qz2346.sender_args extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(function_body guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 Mx),Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Nonce with evaluate(_,?z)=_=>set(en:=z)in * end.
assert(Site:reached(nonce_arm false)y(function_body guestFn_increment_nonce)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Enter]. }
assert(Next:reached(nonce_arm false)y(nonce_tail false)after).
{ eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]. }
assert(Init:state_frame en=state_frame y)by reflexivity.
assert(Arg:has_word en(strlit "addr")sender)by reflexivity.
pose proof(reached_trans _ _ _ _ _ _ Rd(reached_trans _ _ _ _ _ _ Path Site))as Visit.
pose proof(late_reached _ _ _ _ _ Late Visit _ _ Nonce)as Time.
destruct(prelude_frame_tables y en bs pl rows n bo arr tx log builder msg fence first ca Init T New)as(Te & Ke).
pose proof(path_mapped _ _ _ _ Mx Site)as Me.
assert(Read:readable_key bs tx msg fence first en sender).
{ destruct Key as[Sep|R];[now left|right].
exact(created_key_keep y en _ _ _ _ _ _ (preserve_reservations_frame y en _ _ _ _ _ Init)R). }
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Init:globals en=globals y);exact J).
destruct(indexed_nonce_reserved input ctxt s0 k d en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv
D Root Visit U P Me Te Arg Read Je Floor Nonce Time)as(Tf & Keep).
destruct(prelude_frame_tables fin after bs pl rows n bo arr tx log builder msg fence first ca Out Tf
(created_key_keep en fin _ _ _ _ _ _ Keep Ke))as(Ta & Ka).
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Pa.
pose proof(path_mapped _ _ _ _ M Pa)as Ma.
pose proof Stack as((_ & _ & _ & base & ht & cap & fp & sp & _ & _ & _ & _ & _ & _ & _ & Sp & Fp & Low & Ord & Parent) & _).
unfold active_child in A.
assert(Keys:forall name,List.In name [strlit "ev";strlit "scratch_ptr";strlit "frame_mem_ptr"] ->FLOOKUP(globals after)name=FLOOKUP(globals s)name).
{ pose proof(proj1 Gas)as Gs.
assert(Spe:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite(f_equal globals Init:globals en=globals y),Gs;exact Sp. }
intros name H;rewrite(f_equal globals Out:globals after=globals fin),
(nonce_keys_keep en fin sp rv Me Spe Nonce name ltac:(cbn in H |- *;tauto)),(f_equal globals Init:globals en=globals y),Gs;reflexivity. }
assert(Ea:FLOOKUP(globals after)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;tauto);exact A).
assert(Sa:FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Keys by(cbn;tauto);exact Sp).
assert(Fa:FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Keys by(cbn;tauto);exact Fp).
assert(Cla:has_word after(strlit "contract_address")ca)by(unfold has_word;rewrite Loc;exact Ca).
assert(Sna:has_word after(strlit "sender_address")sender)by(unfold has_word;rewrite Loc;exact Addr).
assert(Ja:FLOOKUP(globals after)(strlit "journal")=Some(ValWord log)).
{ rewrite(dispatch_journal input ctxt s0 k d _ after _ D Root (reached_trans _ _ _ _ _ _ Rd Pa)(proj1 journal_globals_fixed)),
<-(dispatch_journal input ctxt s0 k d _ en _ D Root Visit (proj1 journal_globals_fixed));exact Je. }
assert(Ra:readable_key bs tx msg fence first after sender).
{ destruct Read as[Sep|R];[now left|right].
exact(created_key_keep fin after _ _ _ _ _ _ (preserve_reservations_frame fin after _ _ _ _ _ Out)
(created_key_keep en fin _ _ _ _ _ _ Keep R)). }
rewrite creation_tail_shape in L3.
destruct(marker_reach after w(strlit "child_mark")(strlit "scratch_mark")(strlit "scratch_ptr")_ c(proj1 Ma)ltac:(vm_compute;reflexivity)L3 Here)as(v1 & Read1 & L4 & R4).
rewrite Sa in Read1;injection Read1 as <-.
lazymatch type of L4 with lreach _ ?z _ _=>set(a1:=z)in * end.
assert(M1:mapped a1)by exact Ma.
destruct(marker_reach a1 w(strlit "child_mem_mark")(strlit "frame_mem_mark")(strlit "frame_mem_ptr")_ c(proj1 M1)ltac:(vm_compute;reflexivity)L4 Here)as(v2 & Read2 & L5 & R5).
change(FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some v2)in Read2;rewrite Fa in Read2;injection Read2 as <-.
lazymatch type of L5 with lreach _ ?z _ _=>set(a2:=z)in * end.
assert(M2:mapped a2)by exact Ma.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(message_reach a2 w c ev sp fp ca sender M2 Ea Sa Fa Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)
ltac:(unfold a2,a1,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Cla)
ltac:(unfold a2,a1,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Sna)
ltac:(unfold a2,a1,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)
ltac:(unfold a2,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) L5 Here)
as(m & Visit2 & Cm & Cs & Ms & Fs & _ & Bound & Room & Gl & From & To & B1 & B2 & Outside).
assert(NextW:reached(nonce_tail false)after c w)by exact(reached_trans _ _ _ _ _ _ R4(reached_trans _ _ _ _ _ _ R5 Visit2)).
change(globals w=globals after |+ (strlit "scratch_ptr",ValWord m))in Gl.
change(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory w a=memory after a)in Outside.
assert(KeepW:preserves_reservations after w bs tx msg fence first).
{ intros owns R.
refine(runtime_tables_heap_frame after w bs tx msg fence first owns R (reached_domain _ _ _ _ NextW)
(reached_byte_order _ _ _ _ NextW) _ _).
- intros k0 In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj(creation_tables after w _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp NextW Ta Gl Low Outside)
(conj _(conj Floor(conj Cm(conj To(conj(created_key_keep after w _ _ _ _ _ _ KeepW Ka)_)))))).
{ rewrite Gl,FLOOKUP_UPDATE;exact Ja. }
refine(conj From(conj _(conj Ms(conj Fs(conj Room _))))).
- destruct Ra as[Sep|R];[now left|right;exact(created_key_keep after w _ _ _ _ _ _ KeepW R)].
- rewrite Gl,!FLOOKUP_UPDATE;auto.
Qed.
End Qz41b1.

Module Qz41b2.
Import Qz329d Qz3169 Qz31d4.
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
Import HostMemory.
Import extra.
Import Qz2e9 Qz2346 Qz22cc Qz241f Qz2448 Qz1a70 Qzd6e Qzd77 Qzd Qzb Qz1cc8 Qz2f92 Qz2f08 Qz2f6d Qz1f43 Qz2f64 Qz17d9 Qz200 Qz136 Qz24e Qzd6c Qz483 Qz1f46 Qz1e Qz95b Qz959 Qz2ef Qz7ca Qz30f Qz1d0 Qz130e Qza0 Qz2fa7 Qz31da Qz30c1 Qz31e1 Qz31e8 Qz2ffa Qz31cf Qz2ffb Qz1248 Qz1e3 Qzf Qz1197 Qz1029 Qz15 Qza01.
Import Qz31ce Qz31cd Qza12.
Import SourceSemantics.
Import Qz329e Qz418e Qz4100 Qz400a Qz403d Qz403f Qz40c8 Qz40d8.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma one_local f name (vs:list(panSem.v 64)) pc ls sh expected rt:
FLOOKUP guest_table f=Some([(name,One)],(expected,rt)) ->lookup_code guest_table f vs=Some(pc,(ls,sh)) ->
forall k,k<>name ->FLOOKUP ls k=None.
Proof.
intros D;unfold lookup_code;rewrite D;destruct(_ && _)%bool eqn:A;[|discriminate].
intros [= <- <- <-] k Other;apply Bool.andb_true_iff in A as [_ Shape];apply bool_decide_spec in Shape.
destruct vs as [|v [|v' vs]];try discriminate A.
- inversion Shape.
- change(FLOOKUP(FEMPTY |+ (name,v))k=None);rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity].
- inversion Shape as [|x y xs ys E Tail];subst x y xs ys;inversion Tail.
Qed.
(** The two calls of increment_nonce for the sender in generic_create, whatever the result of the dispatch. *)
Theorem sender_nonce_destroys {ow} sel ws kb input ctxt s0 k lower (a u en o e:S) ev rec bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a gc_body en ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->mapped en ->
frame_record ev ->w2n rec+104<=w2n ev ->
forall branch h root,(branch=gc_col /\root=gc_col \/branch=gc_rest2 /\root=before_mark sc_mark gc_rest2) ->
reached gc_body en branch h ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(exists child,contract_for h child msg) ->
forall site args,calls_here site(strlit "increment_nonce")args ->
forall x p ls rt,lreach root h site x ->
creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel x ->
Qz1d0.entry_call x(strlit "increment_nonce")args p ls rt ->
cheap_destroys p(set_locals ls(dec_clock x)).
Proof.
intros D start builder Work High Before After U P Site R DRun Low M Fr Gap branch h root Kind At Journal (child & Packet)
site args Here x p ls rt Route (Live & Bundle & Snap) Enter.
destruct(evaluate(p,set_locals ls(dec_clock x)))as[r z]eqn:Body.
destruct Live as(Bank & Quiet & Words & Ix & Pack).
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(reached_trans _ _ _ _ _ _ R At)as Rh.
pose proof(lreach_reached _ _ _ _ Route)as Reach.
pose proof(path_mapped _ _ _ _ Mh Reach)as Mx.
assert(Visit:reached frame_dispatch_call a p(set_locals ls(dec_clock x))).
{ destruct Kind as[(-> & ->)|(-> & ->)].
- exact(reached_child _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Rh Reach)
(call_site_child x site _ args p ls rt Here Enter)).
- exact(proj2(cut_invocation_anchor_cut a u h x z sc_mark gc_rest2 site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)). }
assert(Late:late_run lower p(set_locals ls(dec_clock x))).
{ intros r0 t0 Run;pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit DRun Run)as Bound;lia. }
assert(Hit:exists hit,lreach(nonce_part hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route. }
destruct Hit as(hit & L).
pose proof Packet as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Act & _).
destruct(nonce_site h x child hit site args Mh Act L Here)as(Gas & Names & ->).
destruct(contract_at_live x child bs pl rows n bo arr tx log builder msg fence first
(contract_gas_for h x child msg Packet Gas Names) Ix)as(Tables & Floor & sender & Sender & Key).
assert(J:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "journal")=Some(ValWord log)).
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj1 journal_globals_fixed));exact Journal. }
destruct Enter as(vs & Args & Lookup & _);
rewrite(proj1 Mx)in Lookup;
assert(Fn:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(function_body guestFn_increment_nonce,One)))by(vm_compute;reflexivity);
pose proof(one_local _ _ _ _ _ _ _ _ Fn Lookup)as Only;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Addr & ->);
cbn[Qz2346.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as <-.
set(c:=set_locals ls(dec_clock x))in *.
pose proof(indexed_transfer_tables_same_data x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc.
assert(Kc:Qz2448.readable_key bs tx msg fence first c sender).
{ destruct Key as[Sep|Created];[now left|right].
exact(created_key_keep x c _ _ _ _ _ _ (Qz1a70.preserve_reservations_frame x c _ _ _ _ _ eq_refl)Created). }
assert(Shaped:amount_shaped c).
{ split;[|split];intros v V.
- pose proof(Only(strlit "amount")ltac:(discriminate))as No;change(FLOOKUP ls(strlit "amount")=Some v)in V;congruence.
- pose proof(Only(strlit "h")ltac:(discriminate))as No;change(FLOOKUP ls(strlit "h")=Some v)in V;congruence.
- exact(code_hash_word input ctxt s0 k _ c D(reached_trans _ _ _ _ _ _ Site Visit)v V). }
exact(nonce_pinned_destroys cacheTag sel ws kb input ctxt s0 k a c sender lower bs pl rows n bo arr tx log buf msg fence first
D Work High Site Visit U P Mx Shaped Tc Addr Kc J Floor Late
(pinned_frame cacheTag x c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Bundle)).
Qed.
End TrackCache.
End Qz41b2.

Module Qz41b3.
Import Qz3169 Qz31d4.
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
Import HostMemory.
Import extra.
Import Qz22cc Qz21e1 Qz2e3 Qz143a Qzd77 Qz101e Qzdaa Qz17f3 Qze07 Qze05 Qzd Qzb Qz1cc8 Qz2e89 Qz2f92 Qz1f43 Qz2f0d Qz157f Qz45f Qz17d9 Qz200 Qz136 Qz24e Qz26 Qzd6c Qz483 Qz1c2d Qz487 Qz1d1 Qz1e Qz959 Qz2ef Qz7ca Qz7d9 Qz30f Qz1d0 Qz130e Qza0 Qza1 Qz30c3 Qz31e1 Qz329e Qz2fed Qz31cf Qz1248 Qz1e3 Qzf Qz1d85 Qz1029 Qz15 Qza01 Qz1c54 Qze06 Qz31cd Qza12 Qz329f.
Import Qz31e2 Qz3169 Qz31d3 Qzd80.
Import Ast HostMemory.
Import Qz505 Qz234b Qz2359 Qz2f1f Qz2f1d Qz2f1e Qze93 Qz45e Qz26 Qz11a8 Qz2ef2 Qz30bc Qz30b4 Qz31e4 Qz31e5 Qz31e6 Qz31d7 Qz1d85.

Import Qz329d Qz3169.
Import Qz2e9 Qz2346 Qz22cc Qz241f Qz2448 Qz1a70 Qzd6e Qzd77 Qzd Qz1cc8 Qz2f08 Qz2f6d Qz200 Qz136 Qzd6c Qz483 Qz1f46 Qz95b Qz959 Qz2ef Qz7ca Qz30f Qz1d0 Qz130e Qza0 Qz30c1 Qz31e8 Qz2ffa Qz1248 Qz1e3 Qzf Qz1197 Qz15 Qza01 Qz31ce Qza12 Qz329e.
Import Qz41b0 Qz41af Qz41ab Qz41ac Qz41a9 Qz41a4 Qz41ae Qz41ad Qz1bd7 Qz2fe9 Qz2e89 Qz2f0d Qz1f43 Qz31cd Qzb Qz1e Qz17d9 Qz24e Qz31e1 Qz31e7 Qz2fea Qz2fed Qz2ffb Qz2fa7 Qz2f64 Qz2f92 Qz240a Qz169b Qz169d Qz1029 Qz248 Qz419d Qz41b1 Qz41b2 Qz400a Qz403d Qz403f Qz40c8.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
(** * The calls of increment_nonce and start_child in generic_create, whatever the result of the dispatch *)
Fixpoint always_ends(p:prog 64):bool:=match p with
|panLang.Return _|Raise _ _=>true |Seq _ b=>always_ends b |Dec _ _ _ b|DecCall _ _ _ _ b=>always_ends b |If _ a b=>always_ends a && always_ends b |_=>false end.
Lemma always_ends_sound p:always_ends p=true ->forall(s t:S),evaluate(p,s)<>(None,t).
Proof.
induction p;intros K st t Run;cbn[always_ends]in K;try discriminate K;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
- destruct(eval st _)in Run;[|discriminate Run];destruct(bool_decide _)in Run;[|discriminate Run].
match type of Run with context[evaluate(p,?z)]=>destruct(evaluate(p,z))as[r z1]eqn:B end;injection Run as -> _;exact(IHp K _ _ B).
- destruct(evaluate(p1,st))as[[r|]z];[discriminate Run|exact(IHp2 K _ _ Run)].
- apply andb_true_iff in K as[K1 K2];destruct(eval st _)as[[[w]| |]|]in Run;try discriminate Run.
destruct(negb _)in Run;[exact(IHp1 K1 _ _ Run)|exact(IHp2 K2 _ _ Run)].
- destruct(OPT_MMAP _ _)in Run;[|discriminate Run];destruct(lookup_code _ _ _)as[[b[lx qx]]|]in Run;[|discriminate Run].
destruct(clock st=?0)in Run;[discriminate Run|];rewrite fix_clock_evaluate in Run;destruct(evaluate(b,_))as[[[| | | |v| |]|]z]in Run;try discriminate Run.
destruct(_ && _)%bool in Run;[|discriminate Run].
match type of Run with context[evaluate(p,?z)]=>destruct(evaluate(p,z))as[r z1]eqn:B end;injection Run as -> _;exact(IHp K _ _ B).
- repeat match type of Run with context[match ?c with _=>_ end]=>destruct c end;discriminate Run.
- destruct(eval st _)in Run;[|discriminate Run];repeat(match type of Run with context[if ?c then _ else _]=>destruct c|context[match ?c with _=>_ end]=>destruct c end;try discriminate Run).
Qed.
Lemma passed_skip c a(s t:S):always_ends a=true ->evaluate(If c a panLang.Skip,s)=(None,t) ->t=s.
Proof.
intros K Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s c)as[[[w]| |]|]in Run;try discriminate Run.
destruct(negb _)in Run;[exfalso;exact(always_ends_sound a K _ _ Run)|rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as <-;reflexivity].
Qed.
Local Abbreviation creation_calls:=(calls_one[strlit "increment_nonce";strlit "start_child"]).
Local Abbreviation nonce_only:=(calls_one[strlit "increment_nonce"]).
Local Abbreviation child_only:=(calls_one[strlit "start_child"]).
Local Abbreviation free m:=(excludes_site m(fun _=>true)).
Definition nonce_cut(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "increment_nonce")|_=>false end.
Example generic_shape:free creation_calls(before_mark gc_m1 gc_body)=true /\free creation_calls gc_rej1=true /\
free creation_calls(before_mark gc_m2 gc_rest1)=true /\free child_only gc_col=true /\free nonce_only(nonce_tail true)=true /\free nonce_only(nonce_tail false)=true /\
free child_only(before_mark sc_mark gc_rest2)=true /\free nonce_only(before_mark nonce_cut gc_rest2)=true /\
always_ends gc_rej1=true /\always_ends gc_col=true /\
prefix_target nonce_cut[]gc_rest2=Some(nonce_arm false) /\gc_col=nonce_arm true /\
checked_extra_effects reject_special(create_direct(fun _=>false))(before_mark nonce_cut gc_rest2)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma free_site(m:prog 64->bool)p(s:S)q x:free m p=true ->lreach p s q x ->m q=true ->False.
Proof. intros O L Q;pose proof(free_no m m q(free_reach m m p s q x O L));congruence. Qed.
Lemma lone_call o f a(s:S)q x:match o with Some(_,Some _)=>False|_=>True end ->lreach(panLang.Call o f a)s q x ->q=panLang.Call o f a /\x=s.
Proof.
intros Plain L;induction L as[|p v q u L IH Down];[auto|exfalso].
destruct(IH)as[-> ->];inversion Down;subst;exact Plain.
Qed.
Lemma nonce_first hit(s:S)c x args:lreach(nonce_arm hit)s c x ->calls_here c(strlit "increment_nonce")args ->c=nonce_call /\x=s.
Proof.
intros L Here;destruct(lreach_seq_inv _ _ _ _ _ L)as[(-> & _)|[In|(z & _ & In)]].
- contradiction Here.
- refine(lone_call _ _ _ _ _ _ _ In);exact Logic.I.
- exfalso;refine(free_site nonce_only _ _ _ _ _ In(calls_one_here[strlit "increment_nonce"] _ _ _ Here eq_refl)).
destruct generic_shape as(_ & _ & _ & _ & A & B & _);destruct hit;[exact A|exact B].
Qed.
End Qz41b3.

Module Qz41b4.
Import Qz3169 Qz31d4.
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
Import Basic.
Import Parameters SourceSemantics.
Import HostMemory.
Import extra.
Import Qz22cc Qz21e1 Qz2e3 Qz143a Qzd77 Qz101e Qzdaa Qz17f3 Qze07 Qze05 Qzd Qzb Qz1cc8 Qz2e89 Qz2f92 Qz1f43 Qz2f0d Qz157f Qz45f Qz17d9 Qz200 Qz136 Qz24e Qz26 Qzd6c Qz483 Qz1c2d Qz487 Qz1d1 Qz1e Qz959 Qz2ef Qz7ca Qz7d9 Qz30f Qz1d0 Qz130e Qza0 Qza1 Qz30c3 Qz31e1 Qz329e Qz2fed Qz31cf Qz1248 Qz1e3 Qzf Qz1d85 Qz1029 Qz15 Qza01 Qz1c54 Qze06 Qz31cd Qza12 Qz329f.
Import Qz31e2 Qz3169 Qz31d3 Qzd80.
Import Ast HostMemory.
Import Qz505 Qz234b Qz2359 Qz2f1f Qz2f1d Qz2f1e Qze93 Qz45e Qz26 Qz11a8 Qz2ef2 Qz30bc Qz30b4 Qz31e4 Qz31e5 Qz31e6 Qz31d7 Qz1d85.

Import Qz329d Qz3169.
Import Qz2e9 Qz2346 Qz22cc Qz241f Qz2448 Qz1a70 Qzd6e Qzd77 Qzd Qz1cc8 Qz2f08 Qz2f6d Qz200 Qz136 Qzd6c Qz483 Qz1f46 Qz95b Qz959 Qz2ef Qz7ca Qz30f Qz1d0 Qz130e Qza0 Qz30c1 Qz31e8 Qz2ffa Qz1248 Qz1e3 Qzf Qz1197 Qz15 Qza01 Qz31ce Qza12 Qz329e.
Import Qz41b0 Qz41af Qz41ab Qz41ac Qz41a9 Qz41a4 Qz41ae Qz41ad Qz1bd7 Qz2fe9 Qz2e89 Qz2f0d Qz1f43 Qz31cd Qzb Qz1e Qz17d9 Qz24e Qz31e1 Qz31e7 Qz2fea Qz2fed Qzd9f Qz2fa6 Qz2ffb Qz2fa7 Qz2f64 Qz2f92 Qz240a Qz169b Qz169d Qz1029 Qz248 Qz419d Qz41b1 Qz41b2 Qz400a Qz403d Qz403f Qz40c8.
Import Qz41b3.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
(** * The sites of increment_nonce and start_child in generic_create with their facts, whatever the result of the dispatch *)
Section TrackCache.
Context (cacheTag:storage_pin).
Local Abbreviation nonce_only:=(calls_one[strlit "increment_nonce"]).
Local Abbreviation child_only:=(calls_one[strlit "start_child"]).
Local Abbreviation creation_calls:=(calls_one[strlit "increment_nonce";strlit "start_child"]).
Section Round.
Context (sel:word 64->N->Prop)(ws kb:word 64)(ow:option(result 64)) (input:InputBlob)(ctxt:list (stcname * struct_info))(s0:S)(k lower:N) (a u en o e:S) (ev rec bs pl rows n bo arr tx log buf msg fence first ca:word 64).
Local Abbreviation start:=(set_clock k s0).
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis Work:witness_cache_after_workspaces start ws.
Hypothesis High:w2n(block_key_address bs)+64<=w2n log.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+journal_bytes<=w2n tx.
Hypothesis U:unpaired_releases_from Qz15.entry_call start lower.
Hypothesis P:saved_pair_words Qz15.entry_call start lower.
Hypothesis Site:reached Qz15.entry_call start frame_dispatch_call a.
Hypothesis R:reached frame_dispatch_call a gc_body en.
Hypothesis DRun:evaluate(frame_dispatch_call,a)=(ow,u).
Hypothesis Low:lower<=clock u.
Hypothesis M:mapped en.
Hypothesis Gap:w2n rec+104<=w2n ev.
Hypothesis Seed:named_indexed_sender a en ev bs tx msg fence first.
Hypothesis Arg:has_word en(strlit "contract_address")ca.
Hypothesis Key:created_key en bs tx msg fence first ca.
Hypothesis Link:linked_slot en msg 152.
Hypothesis Journal:FLOOKUP(globals a)(strlit "journal")=Some(ValWord log).
Local Abbreviation Q:=(creation_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel).
Hypothesis Init:Q en.
Lemma round_frame:frame_record ev.
Proof. destruct Seed as(? & ? & ? & ? & ? & ? & ? & ? & Fr & _);exact Fr. Qed.
Lemma round_sender:named_sender en ev bs tx msg fence first.
Proof.
destruct Seed as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & builder0 & sp & Fr & Ev & Emp & Idx & Target & Floor & Order & Sp & Lo & Hi & Aa & _).
exists pl0,rows0,n0,bo0,arr0,log0,builder0,sp;do 10 (split;[assumption|]);exact Aa.
Qed.
Lemma round_move (x z:S):memory_globals z=memory_globals x ->reached gc_body en gc_body z \/mapped z ->mapped x ->be x=be en ->be z=be en ->Q x ->Q z.
Proof.
intros G Mz Mx Bx Bz Qx.
assert(Mz':mapped z)by(destruct Mz as[Rz|Mz];[exact(path_mapped _ _ _ _ M Rz)|exact Mz]).
refine(creation_registered_data cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After x z round_frame Gap G _ _ Qx).
- rewrite(proj2 Mz'),(proj2 Mx);reflexivity.
- rewrite Bx,Bz;reflexivity.
Qed.
Lemma prefix_move p s (pre z:S)target:reached gc_body en p s ->evaluate(target,s)=(None,pre) ->memory_globals pre=memory_globals z ->reached gc_body en p s ->
(exists q,reached p s q z) ->Q pre ->Q z.
Proof.
intros Rs Run Same _ (q & Rz) Qp.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(round_move pre z(eq_sym Same)(or_intror(path_mapped _ _ _ _ Ms Rz))(mapped_preserved _ _ _ _ Run Ms) _ _ Qp).
- rewrite Byte;exact(reached_byte_order _ _ _ _ Rs).
- rewrite(reached_byte_order _ _ _ _ Rz);exact(reached_byte_order _ _ _ _ Rs).
Qed.
Lemma round_first c (x:S):lreach gc_body en c x ->creation_calls c=true ->
exists m,lreach gc_rest1 m c x /\reached gc_body en gc_rest1 m /\Q m.
Proof.
intros L Want.
destruct generic_shape as(F1 & Rej & _ & _ & _ & _ & _ & _ & End1 & _).
destruct gc_cut1 as(C1 & S1).
destruct(cut_state creation_calls gc_m1 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)gc_body gc_t1 en c x C1 F1 Want L)
as(v & pre & In & Path & Rv & Run & Same).
pose proof round_sender as(pl0 & rows0 & n0 & bo0 & arr0 & log0 & b0 & sp0 & Fr & _ & _ & _ & Target & Floor & Order & _).
assert(Qp:Q pre)by exact(creation_registered_prefix_cut cacheTag sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first pre None
D Work Before After U P Site R DRun Low M Fr Gap Target Floor Order Init Run Logic.I).
assert(Qv:Q v)by exact(prefix_move gc_body en pre v _(reached_root _ _)Run Same(reached_root _ _)(ex_intro _ _ Rv)Qp).
rewrite S1 in In,Rv.
destruct(lreach_seq_inv _ _ _ _ _ In)as[(-> & _)|[Bad|(m & Test & Tail)]].
- discriminate Want.
- exfalso;destruct(first_lchild _ _ _ _ Bad)as[(-> & _)|(b & w & Down & Later)];[discriminate Want|].
inversion Down;subst;destruct(negb _)in Later;[exact(free_site _ _ _ _ _ Rej Later Want)|].
exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want).
- pose proof(passed_skip _ _ _ _ End1 Test)as ->.
exists v;exact(conj Tail(conj(reached_child _ _ _ _ _ _ Rv(seq_right_run _ _ _ _ Test))Qv)).
Qed.
Lemma round_reads (m:S):reached gc_body en gc_rest1 m ->
forall site f args,create_reads f=true ->calls_here site f args ->preserves_lexical_invocation(before_mark gc_m2 gc_rest1)m Q site f args.
Proof.
intros At site f args Name Here.
pose proof round_frame as Fr.
pose proof(proj2(named_reads_from_sender_cut input ctxt s0 k lower a u en m ev bs tx msg fence first
D U P Site R DRun Low M round_sender At)ca Arg Key Link)as Named.
pose proof(path_mapped _ _ _ _ M At)as Mm.
pose proof(reached_trans _ _ _ _ _ _ R At)as Rm.
unfold create_reads in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
- apply bool_decide_spec in W;subst f.
destruct Named as(pl1 & rows1 & n1 & bo1 & arr1 & log1 & b1 & _ & _ & Lk & T & Ag & C & _).
exact(creation_warm_registered cacheTag sel ws kb a e o m ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
Before After Mm Fr Gap Lk T Ag C Here).
- apply bool_decide_spec in A;subst f.
exact(creation_alive_registered_cut cacheTag sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
D Work Before After U P Site Rm DRun Low Mm Fr Gap Named Here).
- apply bool_decide_spec in B;subst f.
exact(creation_deploy_registered_cut cacheTag sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args
D Work Before After U P Site Rm DRun Low Mm Fr Gap Named Here).
Qed.
Lemma round_second c (x:S):lreach gc_body en c x ->creation_calls c=true ->
exists m,Q m /\((lreach gc_col m c x /\reached gc_body en gc_col m) \/(lreach gc_rest2 m c x /\reached gc_body en gc_rest2 m)).
Proof.
intros L Want;destruct(round_first c x L Want)as(m & Lm & Rm & Qm).
pose proof(path_mapped _ _ _ _ M Rm)as Mm.
destruct generic_shape as(_ & _ & F2 & _ & _ & _ & _ & _ & _ & End2 & _).
destruct gc_cut2 as(C2 & S2).
destruct(cut_state creation_calls gc_m2 ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)gc_rest1 gc_t2 m c x C2 F2 Want Lm)
as(v & pre & In & Path & Rv & Run & Same).
assert(Qp:Q pre).
{ refine(creation_checked_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After m pre _ None create_reads
(proj1(proj2(proj2 creation_pointer_checks)))Mm round_frame Gap Qm _ Run Logic.I);exact(round_reads m Rm). }
assert(Qv:Q v)by exact(prefix_move gc_rest1 m pre v _ Rm Run Same Rm(ex_intro _ _ Rv)Qp).
rewrite S2 in In,Rv.
pose proof(reached_trans _ _ _ _ _ _ Rm Rv)as Rb.
exists v;split;[exact Qv|].
destruct(lreach_seq_inv _ _ _ _ _ In)as[(-> & _)|[Arm|(z & Test & Tail)]].
- discriminate Want.
- left;destruct(first_lchild _ _ _ _ Arm)as[(-> & _)|(b & w & Down & Later)];[discriminate Want|].
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Rb(seq_left_run _ _ _))(lchild_child _ _ _ _ Down))as Rw.
inversion Down;subst;destruct(negb _)in Later,Rw;[exact(conj Later Rw)|].
exfalso;exact(free_site creation_calls panLang.Skip _ _ _ eq_refl Later Want).
- right;pose proof(passed_skip _ _ _ _ End2 Test)as ->.
exact(conj Tail(reached_child _ _ _ _ _ _ Rb(seq_right_run _ _ _ _ Test))).
Qed.
Lemma round_contract branch (h:S):reached gc_body en branch h ->(branch=gc_col \/branch=gc_rest2) ->exists child,contract_for h child msg.
Proof.
intros At Kind;refine(receipt_nonce_path_cut msg input ctxt s0 k lower a u en h branch D U P Site R DRun Low M At Kind _).
intros w s Hit Warm.
refine(receipt_warmed_index msg a w s ev (path_mapped _ _ _ _ M Hit) _ Warm).
exact(proj2(receipt_from_sender_cut input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site R DRun Low M Seed Hit)ca Arg Key Link).
Qed.
Lemma nonce_path (m x:S):lreach gc_rest2 m nonce_call x ->Q m ->reached gc_body en gc_rest2 m ->
lreach(before_mark sc_mark gc_rest2)m nonce_call x /\Q x.
Proof.
intros L Qm Rm.
destruct generic_shape as(_ & _ & _ & _ & _ & _ & _ & F3 & _ & _ & Cut & _ & Plain).
destruct(cut_state nonce_only nonce_cut ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)gc_rest2 _ m nonce_call x Cut F3 eq_refl L)
as(v & pre & In & Path & Rv & Run & Same).
pose proof(path_mapped _ _ _ _ M Rm)as Mm.
destruct(nonce_first false v nonce_call x _ In(conj eq_refl eq_refl))as(_ & ->).
split.
- set(slot:=match gc_rest2 with Dec _ _ e _=>e|_=>panLang.Const(n2w 0) end).
set(store:=match gc_rest2 with Dec _ _ _ (Seq p _)=>p|_=>panLang.Skip end).
change(caller_path nonce_cut(nonce_arm false)v(Dec(strlit "reservoir")One slot(Seq store(nonce_arm false)))m)in Path.
inversion Path as[|k1 sh1 e1 b1 s1 v1 Off1 V1 Sh1 P1| |];subst.
inversion P1 as[Bad| |a2 b2 s2 z2 Off2 Run2 P2|];subst;try discriminate Bad.
inversion P2 as[| |a3 b3 s3 z3 Off3 Run3 P3|];subst;try discriminate Off3.
change(lreach(Dec(strlit "reservoir")One slot(Seq store(Seq nonce_call(before_mark sc_mark(nonce_tail false)))))m nonce_call z2).
eapply lrs;[eapply lrs;[eapply lrs;[apply lr0|apply l_dec;[exact V1|exact Sh1]]|apply l_seqr;exact Run2]|apply l_seql].
- refine(prefix_move gc_rest2 m pre v _ Rm Run Same Rm(ex_intro _ _ Rv) _).
refine(creation_checked_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After m pre _ None(fun _=>false)
Plain Mm round_frame Gap Qm _ Run Logic.I).
intros site f args Bad;discriminate Bad.
Qed.
Theorem creation_nonce_site c (x:S)args p ls rt:lreach gc_body en c x ->calls_here c(strlit "increment_nonce")args ->
Qz1d0.entry_call x(strlit "increment_nonce")args p ls rt ->cheap_destroys p(set_locals ls(dec_clock x)).
Proof.
intros L Here Enter.
pose proof round_frame as Fr.
pose proof(sender_nonce_destroys cacheTag sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first
D Work High Before After U P Site R DRun Low M Fr Gap)as Nonce.
destruct(round_second c x L(calls_one_here[strlit "increment_nonce";strlit "start_child"] _ _ _ Here eq_refl))as(m & Qm & [(In & Rm)|(In & Rm)]).
- destruct generic_shape as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Col & _).
pose proof In as In2;rewrite Col in In2.
destruct(nonce_first true m c x args In2 Here)as(-> & ->).
exact(Nonce gc_col m gc_col(or_introl(conj eq_refl eq_refl))Rm Journal(round_contract _ _ Rm(or_introl eq_refl))nonce_call args Here m p ls rt In Qm Enter).
- assert(c=nonce_call)as ->.
{ destruct generic_shape as(_ & _ & _ & _ & _ & _ & _ & F3 & _ & _ & Cut & _).
destruct(cut_state nonce_only nonce_cut ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)gc_rest2 _ m c x Cut F3(calls_one_here[strlit "increment_nonce"] _ _ _ Here eq_refl)In)
as(v & pre & Arm & _).
exact(proj1(nonce_first false v c x args Arm Here)). }
destruct(nonce_path m x In Qm Rm)as(Route & Qx).
exact(Nonce gc_rest2 m _(or_intror(conj eq_refl eq_refl))Rm Journal(round_contract _ _ Rm(or_intror eq_refl))nonce_call args Here x p ls rt Route Qx Enter).
Qed.
Theorem creation_child_site c (x:S)args:lreach gc_body en c x ->calls_here c(strlit "start_child")args ->
c=sc_call /\Q x /\launch_for x msg /\reached gc_body en sc_call x.
Proof.
intros L Here.
pose proof round_frame as Fr.
pose proof(calls_one_here[strlit "start_child"] _ _ _ Here eq_refl)as Want.
destruct(round_second c x L(calls_one_here[strlit "increment_nonce";strlit "start_child"] _ _ _ Here eq_refl))as(m & Qm & [(In & Rm)|(In & Rm)]).
{ exfalso;destruct generic_shape as(_ & _ & _ & Fc & _);exact(free_site child_only _ _ _ _ Fc In Want). }
pose proof(path_mapped _ _ _ _ M Rm)as Mm.
destruct(round_contract _ _ Rm(or_intror eq_refl))as(child & Packet).
assert(Facts:exists child,contract_for m child msg)by(exists child;exact Packet).
pose proof(creation_nonce_registered_cut cacheTag sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first
D Work High Before After U P Site R DRun Low M Fr Gap gc_rest2 m _(or_intror(conj eq_refl eq_refl))Rm Journal Facts)as Inc.
destruct generic_shape as(_ & _ & _ & _ & _ & _ & F4 & _).
destruct(cut_state child_only sc_mark ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)gc_rest2 _ m c x sc_cut F4 Want In)
as(v & pre & Arm & Path & Rv & Run & Same).
assert(Qp:Q pre).
{ refine(creation_checked_registered cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After m pre _ None tail_effect
tail_pointer_check Mm Fr Gap Qm _ Run Logic.I).
intros site f ar Name Hc;unfold tail_effect,create_inc in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc site ar Hc).
- exact(creation_child_registered_cut cacheTag sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first sc_mark gc_rest2 site ar
D Before After U P Site (reached_trans _ _ _ _ _ _ R Rm)DRun Low Fr Gap Hc). }
assert(Qv:Q v)by exact(prefix_move gc_rest2 m pre v _ Rm Run Same Rm(ex_intro _ _ Rv)Qp).
assert(Eq:c=sc_call /\x=v).
{ destruct(lreach_seq_inv _ _ _ _ _ Arm)as[(-> & _)|[Go|(z & _ & Bad)]].
- contradiction Here.
- refine(lone_call _ _ _ _ _ _ _ Go);exact Logic.I.
- exfalso;exact(free_site child_only(panLang.Return(panLang.Const(n2w 1))) _ _ _ eq_refl Bad Want). }
destruct Eq as(-> & ->).
assert(args=sc_args)as -> by exact(eq_sym(proj2 Here)).
split;[reflexivity|split;[exact Qv|split]].
- pose proof Packet as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Named & _).
pose proof(proj1(proj1(proj1(proj1 Qm))))as St.
pose proof(proj1(proj1 St))as Active.
unfold active_child in Named,Active;rewrite Active in Named;injection Named as <-.
assert(Late:late_run lower frame_dispatch_call a)by(intros r0 t0 E;rewrite DRun in E;injection E as _ <-;exact Low).
exact(site_contract_for msg input ctxt s0 k lower a m v ev rec sc_call D U P Site(reached_trans _ _ _ _ _ _ R Rm)Late Packet St In(conj eq_refl eq_refl)).
- exact(reached_trans _ _ _ _ _ _ Rm(lreach_reached _ _ _ _ In)).
Qed.
End Round.
End TrackCache.
End Qz41b4.

Module Qz41b5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2414 Qzc4 Qz99.
Import Qz2425 Qz1d8 Qz2d4 Qzd Qzb Qz2f12 Qz2f14 Qz1f43 Qz13e3 Qz2ff2 Qz27d Qz37e Qzf70 Qz1d0 Qza0 Qza1 Qz822 Qz1e3 Qzf Qzf05.
Import Qz2f85 Qz2448 Qz22cc Qz1a70.
Import lemmas.
Import Ast.
Import extra.
Import alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Qz2435 Qz2436 Qz12c Qzd Qzb Qz18e Qz1e Qzf70 Qza0 Qza1 Qzf.
Import Qz9c Qz9d Qzc4 Qz2d2 Qz822 Qz1029 Qz169b Qz248 Qz169d Qz30f Qz375 Qz1d8 Qz27d Qzf02 Qz2d4 Qz258 Qz789 Qz1d0 Qz2d5 Qzb4 Qz419d Qz41b3.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
(** * The way from the entry of start_child to the entry of frame_prologue, whatever happens after it; for every kind *)
Local Abbreviation root:=(function_body guestFn_start_child).
Definition start_calls:=calls_one(List.map strlit["destroy_storage";"increment_nonce";"frame_start"]).
Example start_shape:root=Dec(strlit "csnap")One(panLang.Const(n2w 0))(Seq child_prelude(Seq(match root with Dec _ _ _(Seq _(Seq g _))=>g|_=>panLang.Skip end)(Seq panLang.Skip open_target))) /\
excludes_site start_calls(fun _=>true)(match root with Dec _ _ _(Seq _(Seq g _))=>g|_=>panLang.Skip end)=true /\
open_target=Seq(panLang.Call(Some(None,None))(strlit "frame_open")open_arguments)after_open.
Proof. split;[|split];[reflexivity|vm_compute;reflexivity|reflexivity]. Qed.
Lemma guard_passed {F}(s t:state 64 F):evaluate(match root with Dec _ _ _(Seq _(Seq g _))=>g|_=>panLang.Skip end,s)=(None,t) ->t=s.
Proof.
intros Run;cbn[function_body guestFn_start_child body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[eval s ?c]=>destruct(eval s c)as[[[w]| |]|]in Run;try discriminate Run end.
destruct(negb _)in Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;repeat match type of Run with context[match ?c with _=>_ end]=>destruct c end;discriminate Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as <-;reflexivity.
Qed.
Lemma skipped {F}(s t:state 64 F):evaluate(panLang.Skip,s)=(None,t) ->t=s.
Proof. intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as <-;reflexivity. Qed.
Theorem start_walk {F}(e x:state 64 F)c:lreach root e c x ->start_calls c=true ->
(lreach child_prelude(ordinary_entry e)c x /\reached root e child_prelude(ordinary_entry e)) \/
exists z,evaluate(child_prelude,ordinary_entry e)=(None,z) /\reached root e child_prelude(ordinary_entry e) /\reached root e open_target z /\lreach open_target z c x.
Proof.
intros L Want;destruct start_shape as(Shape & Guard & _).
assert(P:reached root e child_prelude(ordinary_entry e)).
{ rewrite Shape at 1;eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|apply seq_left_run]. }
assert(B:reached root e(Seq child_prelude(Seq(match root with Dec _ _ _(Seq _(Seq g _))=>g|_=>panLang.Skip end)(Seq panLang.Skip open_target)))(ordinary_entry e)).
{ rewrite Shape at 1;eapply reached_child;[apply reached_root|apply dec_run;reflexivity]. }
rewrite Shape in L at 1.
destruct(lreach_dec_inv _ _ _ _ _ _ _ L)as[(-> & _)|(v & V & _ & L1)];[discriminate Want|].
injection V as <-;change(set_var(strlit "csnap")(ValWord(n2w 0))e)with(ordinary_entry e)in L1.
destruct(lreach_seq_inv _ _ _ _ _ L1)as[(-> & _)|[In|(z & Run & L2)]];[discriminate Want|left;exact(conj In P)|right].
pose proof(reached_child _ _ _ _ _ _ B(seq_right_run _ _ _ _ Run))as R2.
exists z;split;[exact Run|split;[exact P|]].
destruct(lreach_seq_inv _ _ _ _ _ L2)as[(-> & _)|[Bad|(z1 & Run1 & L3)]];[discriminate Want| |].
{ exfalso;pose proof(free_no start_calls start_calls c(free_reach start_calls start_calls _ _ c x Guard Bad));congruence. }
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Run1))as R3.
pose proof(guard_passed _ _ Run1)as ->.
destruct(lreach_seq_inv _ _ _ _ _ L3)as[(-> & _)|[Bad|(z2 & Run2 & L4)]];[discriminate Want| |].
{ exfalso;pose proof(free_no start_calls start_calls c(free_reach start_calls start_calls panLang.Skip _ c x eq_refl Bad));congruence. }
pose proof(reached_child _ _ _ _ _ _ R3(seq_right_run _ _ _ _ Run2))as R4.
pose proof(skipped _ _ Run2)as ->.
exact(conj R4 L4).
Qed.
Lemma plain_call {F} o f a(s:state 64 F)q x:match o with Some(_,Some _)=>False|_=>True end ->lreach(panLang.Call o f a)s q x ->q=panLang.Call o f a /\x=s.
Proof.
intros Plain L;induction L as[|p v q u L IH Down];[auto|exfalso].
destruct(IH)as[-> ->];inversion Down;subst;exact Plain.
Qed.
Lemma fill_walk {F} fields:forall(s x:state 64 F)c args rec,mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
(forall off key,List.In(off,key)fields ->off<104 /\exists w,has_word s key w) ->
lreach(fill_resume fields)s c x ->calls_here c(strlit "frame_start")args ->
mapped x /\globals x=globals s /\args=[] /\(forall a,~resume_record_cells rec a ->memory x a=memory s a) /\
stored_fields fields s x rec.
Proof.
induction fields as[|[off key]rest IH];intros s x c args rec M Rec Keys L Here.
- change(lreach(Seq(Call(Some(None,None))(strlit "frame_start")[])(panLang.Return(panLang.Const(n2w 0))))s c x)in L.
destruct(lreach_seq_inv _ _ _ _ _ L)as[(-> & _)|[In|(u & _ & Bad)]];[contradiction Here| |exfalso;exact(no_call_reach _ _ _ _ _ _ Bad Here eq_refl)].
assert(E:c=Call(Some(None,None))(strlit "frame_start")[] /\x=s)by(refine(plain_call _ _ _ _ _ _ _ In);exact Logic.I).
destruct E as(-> & ->);destruct Here as[_ Ar];split;[exact M|split;[reflexivity|split;[exact(eq_sym Ar)|split;[reflexivity|intros slot H;reflexivity]]]].
- destruct(Keys off key(or_introl eq_refl))as(Bound & w & W).
change(lreach(Seq(Store(gas_addr(strlit "cur_cont")off)(Var Local key))(fill_resume rest))s c x)in L.
destruct(lreach_seq_inv _ _ _ _ _ L)as[(-> & _)|[Bad|(u & Put & Tail)]];[contradiction Here|exfalso;exact(no_call_reach _ _ _ _ _ _ Bad Here eq_refl)|].
destruct(stored_word s u _(Var Local key)_ w(gas_address_eval _ _ _ _ Rec)W Put)as(_ & Cell & Other).
destruct(store_keeps_bindings _ _ _ _ Put)as(Lu & Gu).
destruct(IH u x c args rec(mapped_preserved _ _ _ _ Put M)ltac:(rewrite Gu;exact Rec))as(Mx & Gx & Ar & Upper & Fields).
+ intros i k H;destruct(Keys i k(or_intror H))as(Rb & y & X);split;[exact Rb|exists y;unfold has_word;rewrite Lu;exact X].
+ exact Tail.
+ exact Here.
+ split;[exact Mx|split;[exact(eq_trans Gx Gu)|split;[exact Ar|split]]].
* intros a Apart;rewrite Upper by exact Apart;apply Other;intro Eq;apply Apart;exists off;auto.
* intros slot S;specialize(Fields slot S);cbn[saved_key];destruct(saved_key rest slot)as[k|]eqn:Which.
-- intros v V;apply Fields;unfold has_word;rewrite Lu;exact V.
-- destruct(N.eqb_spec off slot)as[->|Diff].
++ intros v V;rewrite Fields;unfold has_word in V,W;rewrite V in W;injection W as <-;exact Cell.
++ rewrite Fields;apply Other;intro Eq;assert(D:104<dimword 64)by(vm_compute;reflexivity);apply(proj1(offset_equal rec slot off ltac:(lia)ltac:(lia)))in Eq;congruence.
Qed.
(** frame_start is called with the saved record only: globals of the opened frame, memory outside the record, and the link cells are kept. *)
Theorem resume_walk {F}(s x:state 64 F)c args rec:mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scalar_locals s(strlit "csnap"::resume_args) ->lreach after_open s c x ->calls_here c(strlit "frame_start")args ->
mapped x /\globals x=globals s /\args=[] /\(forall a,~resume_record_cells rec a ->memory x a=memory s a) /\
(forall k,k=0 \/k=8 \/k=16 \/k=40 ->gas_cell x rec k=gas_cell s rec k).
Proof.
intros Map Rec Keys L Here;pose proof(proj1 Map)as C.
change(lreach(Seq panLang.Skip(Seq panLang.Skip resume_setup))s c x)in L.
destruct(lreach_seq_inv _ _ _ _ _ L)as[(-> & _)|[Bad|(s1 & Run1 & L1)]];[contradiction Here|exfalso;exact(no_call_reach _ _ _ _ _ _ Bad Here eq_refl)|].
pose proof(skipped _ _ Run1)as ->.
destruct(lreach_seq_inv _ _ _ _ _ L1)as[(-> & _)|[Bad|(s2 & Run2 & L2)]];[contradiction Here|exfalso;exact(no_call_reach _ _ _ _ _ _ Bad Here eq_refl)|].
pose proof(skipped _ _ Run2)as ->.
change(lreach(DecCall(strlit "snapshot")One(strlit "state_snapshot")[](fill_resume resume_fields))s c x)in L2.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L2)as[(-> & _)|(b & ls & rt & v & z & Entry & Run & Shape & Ty & Tail)].
{ cbn in Here;destruct Here as[E _];discriminate E. }
assert(Fn:FLOOKUP guest_table(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
destruct Entry as(vs & Args & Look & _);injection Args as <-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(FLOOKUP _ _)eqn:J in Run;try discriminate Run.
destruct(_<=?_)in Run;[injection Run as <- <-|discriminate Run].
destruct v0 as[[w]|fs|ty fs];try discriminate Ty.
lazymatch type of Tail with lreach _ ?y _ _=>set(u:=y)in * end.
assert(Ks:forall off key,List.In(off,key)resume_fields ->off<104 /\exists y,has_word u key y).
{ intros off key In;cbn[resume_fields List.In]in In.
repeat destruct In as[Eq|In];try contradiction;injection Eq as <- <-;split;try(vm_compute;reflexivity).
all:try solve[exists w;unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all:lazymatch goal with |-exists _,has_word _ ?k _=>destruct(Keys k ltac:(cbn[resume_args List.map List.In];clear;repeat(first[left;reflexivity|right])))as(y & X);exists y end;
unfold u,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
destruct(fill_walk resume_fields u x c args rec Map Rec Ks Tail Here)as(Mx & Gx & Ar & Upper & Fields).
refine(conj Mx(conj Gx(conj Ar(conj Upper _)))).
intros k[->|[->|[->| ->]]];[exact(Fields 0 ltac:(lia))|exact(Fields 8 ltac:(lia))|exact(Fields 16 ltac:(lia))|exact(Fields 40 ltac:(lia))].
Qed.
(** From the call of frame_open to the call of frame_start. *)
Theorem open_walk {F}(z x:state 64 F)m kd ev rec c args:mapped z ->has_word z(strlit "cm")m ->has_word z(strlit "kind")kd ->
scalar_locals z(strlit "csnap"::resume_args) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
lreach open_target z c x ->calls_here c(strlit "frame_start")args ->
exists en opened child cr,reached open_target z(function_body guestFn_frame_open)en /\state_frame en=state_frame z /\
has_word en(strlit "msg")m /\has_word en(strlit "kind")kd /\
evaluate(function_body guestFn_frame_open,en)=(Some(panSem.Return(ValWord child)),opened) /\
mapped x /\globals x=globals opened /\args=[] /\
FLOOKUP(globals x)(strlit "ev")=Some(ValWord child) /\FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord cr) /\
w2n cr+104<=w2n child /\frame_link x cr ev rec kd m /\(forall a,~resume_record_cells cr a ->memory x a=memory opened a).
Proof.
intros M Cm Kind Sc Ev Cur L Here.
rewrite(proj2(proj2 start_shape))in L|-*.
destruct(lreach_seq_inv _ _ _ _ _ L)as[(-> & _)|[Bad|(ready & Run & Rest)]];[contradiction Here|exfalso;exact(no_call_reach _ _ _ _ _ _ Bad Here eq_refl)|].
destruct(returning_local_call z ready None _ _ Run)as(p & ls & sh & frame & opened & Enter & Open & B & Lr).
change(locals ready=locals z)in Lr.
assert(Path:reached(Seq(panLang.Call(Some(None,None))(strlit "frame_open")open_arguments)after_open)z p(set_locals ls(dec_clock z)))by
exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter)).
destruct Enter as(vs & Args & Look & _).
cbn[open_arguments extra.OPT_MMAP eval]in Args;rewrite Cm,Kind in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),frame_open_lookup in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Open with evaluate(_,?y)=_=>set(en:=y)in * end.
assert(Me:mapped en)by exact M.
assert(Msg:has_word en(strlit "msg")m)by reflexivity.
assert(Tag:has_word en(strlit "kind")kd)by reflexivity.
destruct(frame_open_saved_link en opened ev rec kd m frame(proj1 Me)Ev Cur Tag Msg Open)as(child & cr & -> & Act & C & (Parent & Prev & K & Ptr)).
destruct(frame_open_record_cells en opened ev kd m _ Me Ev(ex_intro _ rec Cur)Tag Msg Open)as(c1 & r & [= <-] & _ & Cr & Gap & _).
rewrite C in Cr;injection Cr as <-.
pose proof(f_equal globals B:globals ready=globals opened)as G.
pose proof(f_equal memory B:memory ready=memory opened)as W.
assert(Mr:mapped ready)by(change(mapped(state_frame ready));rewrite B;exact(mapped_preserved _ _ _ _ Open Me)).
assert(Sr:scalar_locals ready(strlit "csnap"::resume_args))by(unfold scalar_locals,has_word;rewrite Lr;exact Sc).
destruct(resume_walk ready x c args cr Mr ltac:(rewrite G;exact C)Sr Rest Here)as(Mx & Gx & Ar & Upper & Links).
rewrite G in Gx.
exists en,opened,child,cr.
refine(conj Path(conj eq_refl(conj Msg(conj Tag(conj Open(conj Mx(conj Gx(conj Ar _)))))))).
rewrite Gx;refine(conj Act(conj C(conj Gap(conj _ _)))).
- unfold frame_link.
assert(Cells:forall j,j=0 \/j=8 \/j=16 \/j=40 ->gas_cell x cr j=gas_cell opened cr j).
{ intros j J;rewrite(Links j J);unfold gas_cell;now rewrite W. }
pose proof(Cells 0(or_introl eq_refl))as Z;unfold gas_cell in Z;rewrite !(proj1 WORD_ADD_0)in Z.
rewrite Z,(Cells 8 ltac:(auto)),(Cells 16 ltac:(auto)),(Cells 40 ltac:(auto));auto.
- intros a H;rewrite(Upper a H);now rewrite W.
Qed.
Lemma prologue_walk {F}(s x:state 64 F)c args:lreach(function_body guestFn_frame_start)s c x ->calls_here c(strlit "frame_prologue")args ->
state_frame x=state_frame s /\args=[].
Proof.
intros L Here;cbn[function_body guestFn_frame_start body]in L.
destruct(lreach_dec_inv _ _ _ _ _ _ _ L)as[(-> & _)|(v & _ & _ & L1)];[contradiction Here|].
destruct(lreach_dec_inv _ _ _ _ _ _ _ L1)as[(-> & _)|(v1 & _ & _ & L2)];[contradiction Here|].
destruct(lreach_seq_inv _ _ _ _ _ L2)as[(-> & _)|[In|(z & _ & Bad)]];[contradiction Here| |exfalso;exact(no_call_reach _ _ _ _ _ _ Bad Here ltac:(vm_compute;reflexivity))].
destruct(first_lchild _ _ _ _ In)as[(-> & ->)|(a & y & Down & Later)].
- split;[reflexivity|exact(eq_sym(proj2 Here))].
- exfalso;inversion Down;subst;exact(no_call_reach _ _ _ _ _ _ Later Here ltac:(vm_compute;reflexivity)).
Qed.
End Qz41b5.

Module Qz41b6.
Import Qz329d Qz3169 Qz31d4.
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
Import HostMemory.
Import extra.
Import Qz2e9 Qz2346 Qz22cc Qz241f Qz2448 Qz1a70 Qzd6e Qzd77 Qzd Qzb Qz1cc8 Qz2f92 Qz2f08 Qz2f6d Qz1f43 Qz2f64 Qz17d9 Qz200 Qz136 Qz24e Qzd6c Qz483 Qz1f46 Qz1e Qz95b Qz959 Qz2ef Qz7ca Qz30f Qz1d0 Qz130e Qza0 Qz2fa7 Qz31da Qz30c1 Qz31e1 Qz31e8 Qz2ffa Qz31cf Qz2ffb Qz1248 Qz1e3 Qzf Qz1197 Qz1029 Qz15 Qza01.
Import Qz31ce Qz31cd Qza12.
Import SourceSemantics.
Import Qz329e Qz418e Qz4100 Qz400a Qz403d Qz403f Qz40c8 Qz40d8.
Import Qz329d Qz32a9 Qz3169.
Import Parameters SourceSemantics.
Import Qz22cc Qz241f Qz2431 Qzd6e Qzd77 Qz1d8 Qz12c Qz2eff Qz2f12 Qz2f0a Qz45e Qz200 Qz1e Qz95b Qz2ef Qz7ca Qz1d0 Qz130e Qz1e3 Qzf Qz1197 Qz15 Qza01 Qz31ce Qz31cd Qz32aa.
Import Qz2413 Qz242e Qz2448 Qz1a70 Qz2f08 Qz1029 Qz169b Qz169d Qz30f Qz419d Qz41b3 Qz41b2 Qz4100 Qz400a Qz403d Qz403f Qz40c8 Qz40d8 Qz1f46 Qz1dd Qz327 Qza0 Qzb Qz2efe.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
(** * increment_nonce of the new account, before the child frame of a creation starts *)
Example init_shape:child_prelude=If(match child_prelude with If g _ _=>g|_=>panLang.Const(n2w 0)end)create_init panLang.Skip /\
create_init=Seq creation_snapshot(Dec(strlit "target")One(panLang.Load One(increment(strlit "cm")(n2w 32)))creation_writes).
Proof. split;reflexivity. Qed.
(** The states on the way to the call of increment_nonce, without a run of the call itself. *)
Theorem new_nonce_path(s x:S)c m ca args:code s=guest_table ->has_word s(strlit "cm")m ->has_word s(strlit "kind")(n2w 2) ->
gas_cell s m 32=panSem.Word ca ->lreach child_prelude s c x ->calls_here c(strlit "increment_nonce")args ->
exists a b c0 v,state_frame a=state_frame s /\prelude_invocation s ca(function_body guestFn_destroy_storage)a b /\
state_frame c0=state_frame b /\prelude_invocation s ca(function_body guestFn_mark_account_created)c0 v /\
state_frame x=state_frame v /\has_word x(strlit "target")ca /\args=[Var Local(strlit "target")].
Proof.
intros C Cm Kind Cell L Here.
assert(Site:reached child_prelude s create_init s).
{ eapply reached_child;[apply reached_root|].
unfold child_prelude;cbn[function_body guestFn_start_child body].
lazymatch goal with |-child_run(If ?g ?a ?b)_ _ _ =>
exact(branch_run g a b s (n2w 1) ltac:(cbn[eval];rewrite Kind;reflexivity)) end. }
rewrite(proj1 init_shape)in L.
destruct(lreach_if_inv _ _ _ _ _ _ L)as[(-> & _)|(g & _ & L1)];[contradiction Here|].
destruct(negb _)in L1;[|exfalso;exact(no_call_reach _ _ _ _ _ _ L1 Here ltac:(vm_compute;reflexivity))].
rewrite(proj2 init_shape)in L1.
destruct(lreach_seq_inv _ _ _ _ _ L1)as[(-> & _)|[Bad|(u & Snap & L2)]];[contradiction Here|exfalso;exact(no_call_reach _ _ _ _ _ _ Bad Here ltac:(vm_compute;reflexivity))|].
destruct(creation_snapshot_frame _ _ _ C Cm Snap)as(Eq & M).
destruct(lreach_dec_inv _ _ _ _ _ _ _ L2)as[(-> & _)|(v0 & Arg & Sh & L3)];[contradiction Here|].
assert(v0=ValWord ca)as ->.
{ destruct(load_scalar_word _ _ _ _(increment_eval _ _ _(n2w 32)M)Arg)as(w & -> & Mem).
rewrite(f_equal memory Eq:memory u=memory s)in Mem;unfold gas_cell in Cell;congruence. }
set(y0:=set_var(strlit "target")(ValWord ca)u)in L3.
assert(Target:has_word y0(strlit "target")ca)by(unfold y0,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(W:reached child_prelude s creation_writes y0).
{ refine(reached_trans _ _ _ _ _ _ Site _);rewrite(proj2 init_shape).
refine(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ _ _ _ Snap))(dec_run _ _ _ _ _ _ Arg Sh)). }
destruct(lreach_seq_inv _ _ _ _ _ L3)as[(-> & _)|[Bad|(y & Delete & L4)]];[contradiction Here|exfalso;exact(no_call_reach _ _ _ _ _ _ Bad Here ltac:(vm_compute;reflexivity))|].
pose proof(reached_child _ _ _ _ _ _ W(seq_right_run _ _ _ _ Delete))as Y.
destruct(lreach_seq_inv _ _ _ _ _ L4)as[(-> & _)|[Bad|(w & Mark & L5)]];[contradiction Here|exfalso;exact(no_call_reach _ _ _ _ _ _ Bad Here ltac:(vm_compute;reflexivity))|].
destruct(target_callee y0 y (strlit "destroy_storage")(strlit "addr")(function_body guestFn_destroy_storage)ca
(path_code _ _ C _ _ W) ltac:(vm_compute;reflexivity) Target Delete)as(a & b & v & P & A & Addr & Del & B & Ty).
destruct(target_callee y w (strlit "mark_account_created")(strlit "addr")(function_body guestFn_mark_account_created)ca
(path_code _ _ C _ _ Y) ltac:(vm_compute;reflexivity) Ty Mark)as(c0 & d & v' & Q & E & Adr & Mk & F & Tw).
assert(Last:c=target_call(strlit "increment_nonce") /\x=w)by(refine(lone_call _ _ _ _ _ _ _ L5);exact Logic.I).
destruct Last as(-> & ->).
exists a,b,c0,d;split;[exact(eq_trans A Eq)|split;[|split;[exact(eq_trans E B)|split;[|split;[exact F|split;[exact Tw|]]]]]].
- split;[eapply reached_trans;[eapply reached_child;[exact W|apply seq_left_run]|exact P]|split;[exact Addr|now exists v]].
- split;[eapply reached_trans;[eapply reached_child;[exact Y|apply seq_left_run]|exact Q]|split;[exact Adr|now exists v']].
- cbn in Here;destruct Here as[_ H];congruence.
Qed.
Section TrackCache.
Context (cacheTag:storage_pin).
Theorem new_account_nonce {ow} sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower (d u s:S) c x args p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d child_prelude s ->
evaluate(frame_dispatch_call,d)=(ow,u) ->lower<=clock u ->
mapped s ->indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n sponge_frontier<=w2n bs ->
has_word s(strlit "cm")m ->gas_cell s m 32=panSem.Word ca ->created_key s bs tx msg fence first ca ->
has_word s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
lreach child_prelude s c x ->calls_here c(strlit "increment_nonce")args ->Qz1d0.entry_call x(strlit "increment_nonce")args p ls rt ->
cheap_destroys p(set_locals ls(dec_clock x)).
Proof.
intros D start builder Work HighLog U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Seed L Here Enter.
destruct(dispatch_table_bounds input ctxt s0 k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 T)J)
as(_ & _ & Before & After & _).
destruct(new_nonce_path s x c m ca args(proj1 M)Cm Kind Cell L Here)as
(a & b & c0 & v & A & (At & _ & ret & Del) & B & (Ct & Addr & rv & Mark) & E & Target & ->).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Ra.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Visit:reached frame_dispatch_call d p(set_locals ls(dec_clock x))).
{ exact(reached_trans _ _ _ _ _ _ Rd(reached_child _ _ _ _ _ _(lreach_reached _ _ _ _ L)(call_site_child x c _ _ p ls rt Here Enter))). }
assert(Late:late_run lower p(set_locals ls(dec_clock x))).
{ intros r0 t0 Run;pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Visit DRun Run)as Bound;lia. }
pose proof(path_mapped _ _ _ _ M(lreach_reached _ _ _ _ L))as Mx.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite <-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd (proj1 journal_globals_fixed));exact J. }
destruct(prelude_frame_tables s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta & Ka).
destruct(child_indexed_destroy input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret
D Root Ra Ma Ta Ka (eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra (proj1 journal_globals_fixed))Jd) Del)
as(Tb & Kb & Step & High & DelKeep).
destruct(prelude_frame_tables b c0 bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc & Kc).
destruct(resident_mark_created c0 v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)
as(Tv & Keep & Hi & MarkKeep).
pose proof(created_key_keep c0 v bs tx msg fence first ca Keep Kc)as Kv.
destruct(creation_clear_snapshot cacheTag input ctxt s0 k d a b bs pl rows n bo arr tx log buf msg fence first ca ret ws kb sel
D Root Ra HighLog Ta Ka (eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra (proj1 journal_globals_fixed))Jd) Del
(pinned_frame cacheTag s a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After A Seed))as(Pb & _).
destruct(creation_mark_snapshot cacheTag c0 v bs pl rows n bo arr tx log buf msg fence first ca rv ws kb sel Mc Before After Tc Addr Kc Mark
(pinned_frame cacheTag b c0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After B Pb))as(Pv & _).
destruct Enter as(vs & Args & Lookup & _).
rewrite(proj1 Mx)in Lookup.
assert(Fn:FLOOKUP guest_table(strlit "increment_nonce")=Some([(strlit "addr",One)],(function_body guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
pose proof(one_local _ _ _ _ _ _ _ _ Fn Lookup)as Only;destruct(unary_entry_value _ _ _ _ _ _ _ _ Fn Lookup)as(q & -> & Arg & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Target in Args;injection Args as <-.
set(e:=set_locals ls(dec_clock x))in *.
assert(Ev:state_frame e=state_frame v)by exact E.
destruct(prelude_frame_tables v e bs pl rows n bo arr tx log builder msg fence first ca Ev Tv Kv)as(Te & Ke).
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Visit (proj1 journal_globals_fixed))Jd).
assert(Shaped:amount_shaped e).
{ split;[|split];intros v1 V.
- pose proof(Only(strlit "amount")ltac:(discriminate))as No;change(FLOOKUP ls(strlit "amount")=Some v1)in V;congruence.
- pose proof(Only(strlit "h")ltac:(discriminate))as No;change(FLOOKUP ls(strlit "h")=Some v1)in V;congruence.
- exact(code_hash_word input ctxt s0 k _ e D(reached_trans _ _ _ _ _ _ Root Visit)v1 V). }
exact(nonce_pinned_destroys cacheTag sel ws kb input ctxt s0 k d e ca lower bs pl rows n bo arr tx log buf msg fence first
D Work HighLog Root Visit U P Mx Shaped Te Arg(or_intror Ke)Je Floor Late
(pinned_frame cacheTag v e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ev Pv)).
Qed.
End TrackCache.
End Qz41b6.

Module Qz41b7.
(* ReceiptCreationPreludeBundle for any result of the dispatch, copied by a script. *)
Import Qz329d Qz32a9 Qz3169.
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
Import SourceSemantics.
Import Qz22cc Qz241f Qz2431 Qzd6e Qzd77 Qz1d8 Qz12c Qzb Qz2eff Qz2efe Qz2f12 Qz2f0a Qz45e Qz200 Qz95b Qz2ef Qz7ca Qz1d0 Qz130e Qz1e3 Qzf Qz1197 Qz15 Qza01 Qz32aa.
Import Qz2413 Qz242e Qz1029 Qz169b Qz169d Qz1c45 Qz31ce Qz31cd Qz1e.

Import Qz30f.
Import Qza0.
Import Qz403f.
Open Scope N_scope.
(** * The destroy_storage of a new account: the entry has the globals and the memory of the start of the prelude *)
Section TrackCache.
Context (cacheTag:storage_pin).
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma prelude_destroy_frame (s:S)m c x args:code s=guest_table ->has_word s(strlit "cm")m ->
lreach child_prelude s c x ->calls_here c(strlit "destroy_storage")args ->state_frame x=state_frame s.
Proof.
intros C Cm L Here.
assert(In:lreach create_init s c x).
{ change child_prelude with(If(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))create_init panLang.Skip)in L.
destruct(lreach_first_step _ _ _ _ L)as[(-> & _)|(q & y & Dn & More)];[contradiction Here|].
inversion Dn;subst.
match type of More with lreach(if ?t then _ else _)_ _ _=>destruct t end;[exact More|exfalso;exact(no_call_reach _ _ _ _ _ _ More Here ltac:(vm_compute;reflexivity))]. }
change(create_init)with(Seq creation_snapshot(Dec(strlit "target")One(panLang.Load One(increment(strlit "cm")(n2w 32)))creation_writes))in In.
destruct(lreach_seq_inv _ _ _ _ _ In)as[(-> & _)|[Bad|(u & Snap & L2)]];[contradiction Here|exfalso;exact(no_call_reach _ _ _ _ _ _ Bad Here ltac:(vm_compute;reflexivity))|].
destruct(creation_snapshot_frame _ _ _ C Cm Snap)as(Eq & _).
destruct(lreach_dec_inv _ _ _ _ _ _ _ L2)as[(-> & _)|(v & _ & _ & L3)];[contradiction Here|].
change(lreach(Seq(target_call(strlit "destroy_storage"))(Seq(target_call(strlit "mark_account_created"))(target_call(strlit "increment_nonce"))))(set_var(strlit "target")v u)c x)in L3.
destruct(lreach_seq_inv _ _ _ _ _ L3)as[(-> & _)|[Now|(z & _ & L4)]];[contradiction Here| |exfalso;exact(no_call_reach _ _ _ _ _ _ L4 Here ltac:(vm_compute;reflexivity))].
destruct(lreach_first_step _ _ _ _ Now)as[(_ & ->)|(q & y & Dn & _)];[exact Eq|exfalso;inversion Dn].
Qed.
Theorem new_account_destroy {ow} sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower (d u s:S) c x args p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d child_prelude s ->
evaluate(frame_dispatch_call,d)=(ow,u) ->lower<=clock u ->
mapped s ->indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n sponge_frontier<=w2n bs ->
has_word s(strlit "cm")m ->gas_cell s m 32=panSem.Word ca ->created_key s bs tx msg fence first ca ->
has_word s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
lreach child_prelude s c x ->calls_here c(strlit "destroy_storage")args ->Qz1d0.entry_call x(strlit "destroy_storage")args p ls rt ->
cheap_destroys p(set_locals ls(dec_clock x)).
Proof.
intros D start builder Work HighLog U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Seed L Here En e In.
destruct(dispatch_table_bounds input ctxt s0 k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 T)J)
as(_ & _ & Before & After & _).
pose proof(prelude_destroy_frame s m c x args(proj1 M)Cm L Here)as Fr.
pose proof(lreach_reached _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(destroy_binds x args p ls rt(proj1 Mx)En)as(-> & a & A).
destruct(Qz3bd6.destroy_entry_only(set_locals ls(dec_clock x))_ e(proj1 Mx)In ltac:(vm_compute;reflexivity))as(_ & ->).
destruct(Qz31ce.pinned_frame cacheTag s(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Fr Seed)as(_ & item & address & inner & _ & _ & _ & _ & Rows & _).
assert(My:mapped(set_locals ls(dec_clock x)))by exact Mx.
exact(rows_destroy_work(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a My Rows A).
Qed.
End TrackCache.
End Qz41b7.

Module Qz41b8.
Import lemmas.
Import asm.
Import HostMemory.
Import Qz1d87 Qz2452 Qz2285 Qz24d8 Qz2448 Qz10bb Qzb Qz45e Qza1 Qz31e6 Qz3270.
Import Qz1029 Qza0 Qz2241 Qz3269 Qz327d Qz319a Qz1248 Qza14 Qz1974 Qz785 Qz248.
Import Qz487 Qz505 Qz3169.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz1e81 Qz1f62 Qz22cc Qz2585 Qz1f63 Qz1a70 Qz228d Qz1518 Qzd6e Qzd77.
Import Qz12c Qzd Qz257 Qz45f Qz12dc Qz200 Qz136 Qze0d Qz342 Qzd9f Qz26 Qz9af.
Import Qz1eda Qzd6c Qzd1b Qzd02 Qz9b0 Qz483 Qz1e Qz95b Qze13.
Import Qz2ef Qz7ca Qz36b Qz9fa Qz95a Qz375 Qz1ee3 Qz1dd Qz30f Qz1dcb Qz1d0.
Import Qz130e Qz30e6 Qz31ca Qz327b Qz1e3 Qzf20 Qzf Qz819 Qz1197 Qz15 Qza01.
Import Qz84f Qz31ce Qz31cd Qza12 Qz31d4 Qz2586 Qz2587 Qzee1 Qz2e0e Qz3bd6.
Import Qz403e.
Import Qz40c6 Qz403f Qz40c7 Qz4126 Qz40c8 Qz40f9 Qz40fa.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation move := (function_body guestFn_move_ether).
(** * destroy_storage under frame_prologue, whatever the result of the run
    Only a call of move_ether reaches it. *)
(* Every function that can reach destroy_storage, except move_ether *)
Definition prologue_users:list funname:=[strlit "attempt_l1"; strlit "attempt_l2"; strlit "attempt_l3"; strlit "attempt_l4"; strlit "attempt_l5"; strlit "attempt_l6"; strlit "attempt_l7"; strlit "clear_account_preserving_balance"; strlit "create_ether"; strlit "create_finish"; strlit "depth0_prepare"; strlit "destroy_account"; strlit "destroy_storage"; strlit "execute_block"; strlit "frame_start"; strlit "generic_call"; strlit "generic_create"; strlit "increment_nonce"; strlit "main"; strlit "modify_state_commit"; strlit "process_checked_system_transaction"; strlit "process_create_message"; strlit "process_general_purpose_requests"; strlit "process_message"; strlit "process_message_call"; strlit "process_transaction"; strlit "process_unchecked_system_transaction"; strlit "process_withdrawals"; strlit "run_attempt"; strlit "set_account_balance"; strlit "set_code"; strlit "set_delegation"; strlit "start_child"; strlit "verify_stateless_new_payload"].
Definition prologue_family:=Eval vm_compute in family_of prologue.
Definition prologue_reach f:=in_list prologue_family f &&negb(in_list prologue_users f).
Example prologue_destroy_table:forallb(through_entry [strlit "move_ether"] destroy_mark prologue_reach)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example prologue_destroy_root:Qz248.excludes_site destroy_mark prologue_reach prologue=true.
Proof. vm_compute;reflexivity. Qed.
Theorem quiet_prologue_destroys {F}(en:state 64 F) ev msg:
code en=guest_table ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
memaddrs en(ev+n2w 112)%w ->gas_cell en ev 112=panSem.Word msg ->
memaddrs en(msg+n2w 136)%w ->quiet_transfer en msg ->cheap_destroys prologue en.
Proof.
intros C Ev D Cell Dm Quiet.
refine(cheap_through [strlit "move_ether"] prologue_reach prologue en prologue_destroy_table prologue_destroy_root C _).
intros f site s args body ls rt N0 Visit Here Enter.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
exfalso;exact(quiet_excludes_move_ether en s site args ev msg C Ev D Cell Dm Quiet Visit Here).
Qed.
Section TrackCache.
Context (cacheTag:storage_pin).
(** The premises at the entry are those of [transfer_switch_reserved] without the run. *)
Theorem prologue_destroys buf ws X kb input ctxt s0 k lower en ev msg
bs pl rows n bo arr tx log anchor fence first sender recipient:
let builder:=BuilderKeyBuffer buf in
let Step:=fun y=>pinned_bundle cacheTag y bs pl rows n bo arr tx log buf anchor fence first ws kb X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start prologue en ->
witness_cache_after_workspaces start ws ->Step en ->
late_run lower prologue en ->
active_child en ev ->frame_record ev ->gas_cell en ev 112=panSem.Word msg ->
indexed_transfer_tables en bs pl rows n bo arr tx log builder anchor fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
gas_cell en msg 16=panSem.Word sender ->gas_cell en msg 32=panSem.Word recipient ->
(separated_block_account_key bs sender \/reserved_address_key en bs tx anchor fence first sender) ->
(separated_block_account_key bs recipient \/reserved_address_key en bs tx anchor fence first recipient) ->
cheap_destroys prologue en.
Proof.
intros builder Step D start U P Pro Layout Old Late Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct ProofBatch0086.Qz1dcb.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good Qz1f62.prologue_requires_initialization Pro)as(q & st & Q & Init & Path).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(path_code _ _ (proj1 M) _ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(tail_transaction_floor input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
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
refine(cheap_through [strlit "move_ether"] prologue_reach prologue en prologue_destroy_table prologue_destroy_root (path_code _ _ (proj1 M) _ _ Pro) _).
intros f site s args body ls rt N0 Visit Here Enter.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0089.Qz1f63.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(prologue_transfer_addresses en s site args body ls rt ev msg sender recipient Me Visit Here Ev
(scalar_frame_access en ev 112 Me Fr ltac:(lia) eq_refl)Msg Ds From Dr To Enter)as(-> & Same & Sender & Recipient).
set(m:=set_locals ls(dec_clock s))in *.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(indexed_transfer_tables_same_data en m block pl rows n bo arr tx j builder anchor fence first Same Dom
(reached_byte_order _ _ _ _ Visit) Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
pose proof(transfer_data en m block tx anchor fence first Same Dom (reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:preserves_reservations en m block tx anchor fence first)by(intros O V;exact(proj1(proj2 Pre O V))).
assert(Lift:forall key,separated_block_account_key block key \/reserved_address_key en block tx anchor fence first key ->
separated_block_account_key block key \/reserved_address_key m block tx anchor fence first key).
{ intros key [K|K];[now left|right;exact(reserved_address_key_keep en m _ _ _ _ _ _ Preserve K)]. }

assert(Input:pinned_bundle cacheTag m block pl rows n bo arr tx j buf anchor fence first ws kb X).
{ apply(pinned_operand cacheTag en m block pl rows n bo arr tx j buf anchor fence first ws kb X Before BeforeTx);[|exact Old].
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))). }
destruct Input as(_ & item & address & inner & Place & Gap0 & JGap & High & Rows & Sep).
assert(Gap:journal_cache_gap j inner item).
{ intros b0 len c size [(-> & ->)|(q0 & I & Seg)] Cell.
- exact(JGap c size Cell).
- pose proof(proj1 Sep q0 I c size b0 len (or_intror(or_intror Cell))Seg)as Away.
unfold segment_apart in *;tauto. }
exact(transfer_destroys_any input ctxt s0 k ws item inner m lower buf address (pin_floor tx cacheTag) kb block pl rows n bo arr tx j anchor fence first sender recipient
D At Layout Gap AfterKey (conj Rows Place) Initial U P (late_reached _ _ _ _ _ Late Move) Sponge Sender Recipient
(Lift _ SR) (Lift _ RR) Order ltac:(rewrite G;exact Buf) Before BeforeTx
ltac:(rewrite G;exact Log) ltac:(rewrite G;exact Cap0)).
Qed.
End TrackCache.
End Qz41b8.

Module Qz41b9.
(* CreateIndexedPrelude for any result of the dispatch, copied by a script. *)
Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import SourceAllocation.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qz22cc Qz241f Qz2416 Qz1a70 Qz2431 Qzd6e Qz1d8 Qz12c Qzb Qz2eff Qz2f09 Qz2f0a Qz45e Qz200 Qz136 Qz1f45 Qz1f41 Qz1f44 Qz1e Qz95b Qz2ef Qz7ca Qz1d0 Qza0 Qza1 Qz1e3 Qzf Qz1d85 Qz1197 Qz15 Qz9b Qz2f11 Qz2f10 Qz2f12.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem indexed_prelude_parent_cut {ow} input ctxt s0 k lower (d u s z o:S) ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d child_prelude s ->
evaluate(frame_dispatch_call,d)=(ow,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->mapped s ->prelude_indexed s ->qbb o ev rec s ->
evaluate(child_prelude,s)=(None,z) ->qbb o ev rec z /\gas_cell z ev 112=gas_cell s ev 112.
Proof.
intros D start U P Root Rd DRun Cut Fe Gap M
(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & m & ca & T & J & Floor & Cm & Kind & Cell & K) I Pre.
destruct(prelude_trace_run s z m ca (proj1 M) Cm Kind Cell Pre)as
(a & b & c & v & e & f & A & (At & _ & ret & Del) & B & (Ct & Addr & rv & Mark) & E & (Et & Arg & r & Inc) & F).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Ra.
pose proof(reached_trans _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite <-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd (proj1 journal_globals_fixed));exact J.
}
destruct(prelude_frame_tables s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta & Ka).
destruct(child_indexed_destroy input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret
D Root Ra Ma Ta Ka (eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra (proj1 journal_globals_fixed))Jd) Del)
as(Tb & Kb & _ & High & _).
destruct(prelude_frame_tables b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc & Kc).
destruct(resident_mark_created c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)
as(Tv & Keep & Hi & _).
pose proof(created_key_keep c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(prelude_frame_tables v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te & Ke).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
assert(Seed:nonce_seed e).
{ right.
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
exact(conj Te(conj Arg(conj(or_intror Ke)(conj(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re
(proj1 journal_globals_fixed))Jd) Floor)))).
}
destruct(executing_scratch_ptr s ev rec(proj1(proj1 I)))as(sp & _ & Bound & Cap).
assert(Preserve:forall x,w2n rec<=w2n x ->memory e x=memory s x).
{ intros x H;change(w2n heap_limit)with scratchStart in Hi;rewrite(f_equal memory E:memory e=memory v),Hi,(f_equal memory B:memory c=memory b),
High,(f_equal memory A:memory a=memory s);[reflexivity|lia|lia].
}
assert(Ie:qbb o ev rec e).
{ refine(high_keys_banks o s e ev rec Fe Gap _ Preserve (proj1 I)(proj2 I)).
+ intros key In.
rewrite(f_equal globals E:globals e=globals v),
(creation_writer_keys c v guestFn_mark_account_created rv (proj1 Mc) (or_intror(or_introl eq_refl)) Mark key In),
(f_equal globals B:globals c=globals b),
(creation_writer_keys a b guestFn_destroy_storage ret (proj1 Ma) (or_introl eq_refl) Del key In),
(f_equal globals A:globals a=globals s);reflexivity.
}
split.
- exact(qbb_frame o f z ev rec F(nonce_light input ctxt s0 k d e f o ev rec r lower D Root Re U P Inc ltac:(lia) Fe Gap Seed Ie)).
- rewrite(f_equal (fun state=>gas_cell state ev 112) F:gas_cell z ev 112=gas_cell f ev 112).
refine(nonce_room (Some s) input ctxt s0 k d e f o ev rec r lower D Root Re U P Inc ltac:(lia) Fe Gap Seed Ie _).
refine(watched_high (Some s) s e ev Fe eq_refl _).
intros x H;apply Preserve;lia.
Qed.
End Qz41b9.

Module Qz41ba.
(* ReceiptCreatePreludePacket for any result of the dispatch, copied by a script. *)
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
Import Qz22cc Qz241f Qz29e4 Qz29c2 Qz223d Qz2431 Qzd6e Qz1d8 Qz12c Qzb Qz2eff Qz2f12 Qz2f0a Qz45e Qz200 Qz1e Qz95b Qz2ef Qz7ca Qz1d0 Qz30b2 Qz1e3 Qzf Qz1197 Qz15 Qz30b3.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_prelude_packet_cut {ow} bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower (d u s z:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d child_prelude s ->
evaluate(frame_dispatch_call,d)=(ow,u) ->lower<=clock u ->
mapped s ->indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n sponge_frontier<=w2n bs ->
has_word s(strlit "cm")m ->gas_cell s m 32=panSem.Word ca ->created_key s bs tx msg fence first ca ->
has_word s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
evaluate(child_prelude,s)=(None,z) ->
packet_reservations s z bs tx msg fence first (fun _ _=>True).
Proof.
intros D start U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre.
destruct(prelude_trace_run s z m ca (proj1 M) Cm Kind Cell Pre)as
(a & b & c & v & e & f & A & (At & _ & ret & Del) & B & (Ct & Addr & rv & Mark) & E & (Et & Arg & r & Inc) & F).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Ra.
pose proof(reached_trans _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite <-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd (proj1 journal_globals_fixed));exact J.
}
destruct(prelude_frame_tables s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta & Ka).
destruct(child_indexed_destroy input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret
D Root Ra Ma Ta Ka (eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra (proj1 journal_globals_fixed))Jd) Del)
as(Tb & Kb & Step & High & DelKeep).
destruct(prelude_frame_tables b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc & Kc).
destruct(resident_mark_created c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)
as(Tv & Keep & Hi & MarkKeep).
pose proof(created_key_keep c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(prelude_frame_tables v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te & Ke).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re (proj1 journal_globals_fixed))Jd).
pose proof(launch_created_mark c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as Marked.
pose proof(indexed_nonce_packet input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r
D Root Re U P Me Te Arg (or_intror Ke) Je Floor Inc ltac:(lia))as Nonce.
refine(packet_reservations_trans s e z _ _ _ _ _ _ _
(packet_reservations_trans e f z _ _ _ _ _ _ Nonce (packet_reservations_frame f z _ _ _ _ _ _ F))).
assert(Move:relocation_step s e bs tx msg fence first).
{ refine(relocation_trans s a e _ _ _ _ _ (relocation_frame s a _ _ _ _ _ A) _).
refine(relocation_trans a b e _ _ _ _ _ (proj2 Step) _).
refine(relocation_trans b c e _ _ _ _ _ (relocation_frame b c _ _ _ _ _ B) _).
exact(relocation_trans c v e _ _ _ _ _ Marked (relocation_frame v e _ _ _ _ _ E)).
}
intros X Rx;destruct(Move X Rx)as(Re' & W);split;[exact Re'|].
intros ptr len q Part _ H Loc;exact(W ptr len Part H q Loc).
Qed.
End Qz41ba.

Module Qz41bb.
(* ReceiptCreationPreludeBundle for any result of the dispatch, copied by a script. *)
Import Qz329d Qz32a9 Qz3169.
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
Import Qz22cc Qz241f Qz2431 Qzd6e Qzd77 Qz1d8 Qz12c Qzb Qz2eff Qz2efe Qz2f12 Qz2f0a Qz45e Qz200 Qz1e Qz95b Qz2ef Qz7ca Qz1d0 Qz130e Qz1e3 Qzf Qz1197 Qz15 Qza01 Qz31ce Qz31cd Qz32aa.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_prelude_bundle_cut {ow} sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower (d u s z:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d child_prelude s ->
evaluate(frame_dispatch_call,d)=(ow,u) ->lower<=clock u ->
mapped s ->indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n sponge_frontier<=w2n bs ->
has_word s(strlit "cm")m ->gas_cell s m 32=panSem.Word ca ->created_key s bs tx msg fence first ca ->
has_word s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
evaluate(child_prelude,s)=(None,z) ->
pinned_bundle cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
pinned_bundle cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel /\account_snapshot s z bs tx.
Proof.
intros D start builder Work HighLog U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre Seed.
destruct(dispatch_table_bounds input ctxt s0 k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 T)J)
as(_ & _ & Before & After & _).
destruct(prelude_trace_run s z m ca (proj1 M) Cm Kind Cell Pre)as
(a & b & c & v & e & f & A & (At & _ & ret & Del) & B & (Ct & Addr & rv & Mark) & E & (Et & Arg & r & Inc) & F).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Ra.
pose proof(reached_trans _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite <-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd (proj1 journal_globals_fixed));exact J.
}
destruct(prelude_frame_tables s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta & Ka).
destruct(child_indexed_destroy input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret
D Root Ra Ma Ta Ka (eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra (proj1 journal_globals_fixed))Jd) Del)
as(Tb & Kb & Step & High & DelKeep).
destruct(prelude_frame_tables b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc & Kc).
destruct(resident_mark_created c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)
as(Tv & Keep & Hi & MarkKeep).
pose proof(created_key_keep c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(prelude_frame_tables v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te & Ke).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re (proj1 journal_globals_fixed))Jd).
destruct(creation_clear_snapshot cacheTag input ctxt s0 k d a b bs pl rows n bo arr tx log buf msg fence first ca ret ws kb sel
D Root Ra HighLog Ta Ka (eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra (proj1 journal_globals_fixed))Jd) Del
(pinned_frame cacheTag s a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After A Seed))as(Pb & Ab).
destruct(creation_mark_snapshot cacheTag c v bs pl rows n bo arr tx log buf msg fence first ca rv ws kb sel Mc Before After Tc Addr Kc Mark
(pinned_frame cacheTag b c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After B Pb))as(Pv & Av).
destruct(indexed_nonce_snapshot cacheTag sel ws kb input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log buf msg fence first r
D Work HighLog Root Re U P Me Te Arg (or_intror Ke) Je Floor Inc ltac:(lia)
(pinned_frame cacheTag v e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Pv))as(Pf & Af).
split;[exact(pinned_frame cacheTag f z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After F Pf)|].
pose proof(account_snapshot_trans s a b bs tx (account_snapshot_frame s s a bs tx A(account_snapshot_start s bs tx)) Ab)as Sb.
pose proof(account_snapshot_trans s c v bs tx (account_snapshot_frame s b c bs tx B Sb) Av)as Sv.
exact(account_snapshot_frame s f z bs tx F(account_snapshot_trans s e f bs tx (account_snapshot_frame s v e bs tx E Sv) Af)).
Qed.
End TrackCache.
End Qz41bb.

Module Qz41bc.
(* ReceiptPreludeRows for any result of the dispatch, copied by a script. *)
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
Import Qz22cc Qz241f Qz2416 Qz2448 Qz1a70 Qz2431 Qzd6e Qz1d8 Qz12c Qz2d4 Qzb Qz2eff Qz2f01 Qz2f12 Qz2f08 Qz2f0a Qz2f83 Qz45e Qz200 Qz96 Qz136 Qz1f41 Qz1e Qz95b Qz2f85 Qz2ef Qz7ca Qz2f0f Qzf70 Qz1d0 Qz2fa5 Qz980 Qz1e3 Qzf Qz1d85 Qz1197 Qz15 Qz9b Qz819 Qz2fa6.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem prelude_rows_words_cut {ow} bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower (d u s z:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call d ->reached frame_dispatch_call d child_prelude s ->
evaluate(frame_dispatch_call,d)=(ow,u) ->lower<=clock u ->
mapped s ->indexed_transfer_tables s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n sponge_frontier<=w2n bs ->
has_word s(strlit "cm")m ->gas_cell s m 32=panSem.Word ca ->created_key s bs tx msg fence first ca ->
has_word s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
evaluate(child_prelude,s)=(None,z) ->
(forall a,contained_word msg 176 a ->memory z a=memory s a) /\
indexed_transfer_tables z bs pl rows n bo arr tx log builder msg fence first /\
created_key z bs tx msg fence first ca /\preserves_reservations s z bs tx msg fence first /\
creation_keys s z /\(forall a,scratchStart<=w2n a ->w2n m<=w2n a ->memory z a=memory s a).
Proof.
intros D start U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre.
destruct(prelude_trace_run s z m ca (proj1 M) Cm Kind Cell Pre)as
(a & b & c & v & e & f & A & (At & _ & ret & Del) & B & (Ct & Addr & rv & Mark) & E & (Et & Arg & r & Inc) & F).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Ra.
pose proof(reached_trans _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite <-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd (proj1 journal_globals_fixed));exact J.
}
destruct(prelude_frame_tables s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta & Ka).
destruct(child_indexed_destroy input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret
D Root Ra Ma Ta Ka (eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra (proj1 journal_globals_fixed))Jd) Del)
as(Tb & Kb & Step & High & DelKeep).
destruct(prelude_frame_tables b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc & Kc).
destruct(resident_mark_created c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)
as(Tv & Keep & Hi & MarkKeep).
pose proof(created_key_keep c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(prelude_frame_tables v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te & Ke).
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Close:creation_keys s e).
{ intros key In.
rewrite(f_equal globals E:globals e=globals v),
(creation_writer_keys c v guestFn_mark_account_created rv (proj1 Mc) (or_intror(or_introl eq_refl)) Mark key In),
(f_equal globals B:globals c=globals b),
(creation_writer_keys a b guestFn_destroy_storage ret (proj1 Ma) (or_introl eq_refl) Del key In),
(f_equal globals A:globals a=globals s);reflexivity.
}
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re (proj1 journal_globals_fixed))Jd).
assert(Se:FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(indexed_nonce_words input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r
D Root Re U P Me Te Arg (or_intror Ke) Je Floor Inc ltac:(lia))as(NonceKeep & Tf & N).
pose proof(proj2(indexed_nonce_high input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r m
D Root Re U P Me Te Arg (or_intror Ke) Je Se Floor Inc ltac:(lia)))as Above.
destruct(prelude_frame_tables f z bs pl rows n bo arr tx log builder msg fence first ca F Tf
(created_key_keep e f _ _ _ _ _ _ N Ke))as(Tz & Kz).
assert(All:preserves_reservations s z bs tx msg fence first).
{ intros owns R.
apply(preserve_reservations_frame f z _ _ _ _ _ F),N,(preserve_reservations_frame v e _ _ _ _ _ E),Keep,
(preserve_reservations_frame b c _ _ _ _ _ B).
exact(proj1(proj2 Step owns(preserve_reservations_frame s a _ _ _ _ _ A owns R))).
}
refine(conj _(conj Tz(conj Kz(conj All(conj _ _))))).
- intros addr C;rewrite(f_equal memory F:memory z=memory f),(NonceKeep addr C),
(f_equal memory E:memory e=memory v),(MarkKeep addr C),
(f_equal memory B:memory c=memory b),(DelKeep addr C),(f_equal memory A:memory a=memory s);reflexivity.
- intros key In;rewrite(f_equal globals F:globals z=globals f),
(nonce_keys_keep e f m r Me Se Inc key In);exact(Close key In).
- intros addr Lo Cap;change(w2n heap_limit)with scratchStart in Hi.
rewrite(f_equal memory F:memory z=memory f),(Above addr Lo Cap),(f_equal memory E:memory e=memory v),
(Hi addr Lo),(f_equal memory B:memory c=memory b),(High addr Lo),(f_equal memory A:memory a=memory s);reflexivity.
Qed.
End Qz41bc.

Module Qz41bd.
(* ReceiptCreationOpenBundle for any result of the dispatch, copied by a script. *)
Import Qz3169 Qz31d4.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz22cc Qz241f Qz2439 Qz29c2 Qzd6e Qzd77 Qz12c Qz2d4 Qzb Qz2efe Qz2f12 Qz2f14 Qz1f43 Qz200 Qz96 Qz136 Qz26 Qzd6c Qz1f44 Qz2ef2 Qz1e Qz2ff3 Qz2ef Qz7ca Qzf70 Qz1d0 Qz130e Qza0 Qz30b1 Qz30b2 Qz30b3 Qz31e1 Qz30af Qz32aa Qz2ff4 Qz2fa6 Qz1e3 Qzf Qz1d85 Qz15 Qzf05 Qza01 Qzaf Qz31ce Qz31cd Qza12 Qz32ab. Import Qz41b9 Qz41ba Qz41bb Qz41bc.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).


End TrackCache.
End Qz41bd.

Module Qz41be.
(** start_child of a creation *)
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import lemmas.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import Qzc4 Qz99.
Import Qz2425 Qz1d8 Qz13e3 Qz2ff2 Qz27d Qz37e Qza1 Qz822.
Import Qz2f85.

Import Qz23ba Qz2438 Qz2440 Qz243a Qz29db Qz23fd Qz2448 Qz1a70 Qz1f5e Qzd Qz257 Qz788 Qz125c Qz13c3 Qz45e Qz2d0 Qze0d Qzd9f Qz377 Qz95b Qz1ee4 Qz1dd Qz30ca Qz31cf Qz32a4 Qz32a5 Qz32a6 Qz32a7 Qz30e6 Qz31ca Qz1197 Qz1a0 Qz209 Qz89e.

Import Qz3169 Qz31d4.
Import Qz22cc Qz241f Qz2439 Qz29c2 Qzd6e Qzd77 Qz12c Qz2d4 Qzb Qz2efe Qz2f12 Qz2f14 Qz1f43 Qz200 Qz96 Qz136 Qz26 Qzd6c Qz1f44 Qz2ef2 Qz1e Qz2ff3 Qz2ef Qz7ca Qzf70 Qz1d0 Qz130e Qza0 Qz30b1 Qz30b2 Qz30b3 Qz31e1 Qz30af Qz32aa Qz2ff4 Qz2fa6 Qz1e3 Qzf Qz1d85 Qz15 Qzf05 Qza01 Qzaf Qz31ce Qz31cd Qza12 Qz32ab.
Import Qz2413 Qz2414 Qz1029 Qz169b Qz169d Qz248 Qz30f Qz375 Qz1f46 Qz419d Qz41b3 Qz41b5 Qz41b6 Qz41b7 Qz41b8 Qz41b9 Qz41ba Qz41bb Qz41bc Qz41bd Qz400a Qz403d Qz403f Qz40c8 Qz3bd6 Qz2587 Qz12dc Qz2452 Qz31d6 Qz290b.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
(** * start_child of a creation only runs cheap destroys, whatever the results *)
Local Abbreviation root:=(function_body guestFn_start_child).
Definition body_names:=List.map strlit["destroy_storage";"increment_nonce";"frame_start"].
Definition body_reach:=Eval vm_compute in List.map strlit["state_snapshot";"mark_account_created";"frame_open"]++family_of(function_body guestFn_mark_account_created)++family_of(function_body guestFn_frame_open).
Definition frame_reach:=Eval vm_compute in strlit "frame_exception"::family_of(function_body guestFn_frame_exception).
Example body_closed:forallb(excluded_entry destroy_mark(in_list body_reach))(functions guestAst)=true /\
excludes_site destroy_mark(fun f=>in_list body_names f||in_list body_reach f)root=true.
Proof. vm_compute;split;reflexivity. Qed.
Example frame_closed:forallb(excluded_entry destroy_mark(in_list frame_reach))(functions guestAst)=true /\
excludes_site destroy_mark(fun f=>in_list[strlit "frame_prologue"]f||in_list frame_reach f)(function_body guestFn_frame_start)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma named_one names f:in_list names f=true ->List.In f names.
Proof. unfold in_list;intros H;apply existsb_exists in H as(g & I & E);apply bool_decide_spec in E;now subst f. Qed.
Section TrackCache.
Context (cacheTag:storage_pin).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
(** frame_start of the opened frame: only frame_prologue destroys. *)
Theorem frame_start_destroys(entry:S):code entry=guest_table ->
(forall en,reached(function_body guestFn_frame_start)entry prologue en ->state_frame en=state_frame entry ->cheap_destroys prologue en) ->
cheap_destroys(function_body guestFn_frame_start)entry.
Proof.
intros C Step d At.
destruct(first_named_call destroy_mark(in_list[strlit "frame_prologue"])(in_list frame_reach)(proj1 frame_closed)(function_body guestFn_frame_start)entry _ d
C(proj2 frame_closed)At ltac:(vm_compute;reflexivity))as(f & c & x & args & b & ls & rt & N & L & Here & En & In).
destruct(named_one _ _ N)as[<-|[]].
destruct(prologue_walk entry x c args L Here)as(E & ->).
pose proof(lreach_reached _ _ _ _ L)as Rx.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(b=prologue)as ->.
{ rewrite(Qz125c.entry_body x _ _ _ _ _(path_code _ _ C _ _ Rx)En);reflexivity. }
exact(Step _ Ry E d In).
Qed.
Theorem start_child_destroys {ow} sel ws kb input ctxt s0 k lower (a u w e:S) ev rec bs pl rows n bo arr tx log buf msg fence first p ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a sc_call w ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
creation_registered cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->
launch_for w msg ->Qz1d0.entry_call w(strlit "start_child")sc_args p ls rt ->
cheap_destroys p(set_locals ls(dec_clock w)).
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Fr Gap Journal ((Bank & Quiet & Words & Ix & Pack) & SeedB & Previous) Launch Entry.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
set(en0:=set_locals ls(dec_clock w)).
assert(At0:reached sc_call w p en0).
{ eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]. }
pose proof Launch as(b0 & q0 & rows0 & n0 & bo0 & arr0 & t0 & log0 & bu0 & f0 & i0 & m0 & ca0 & sender0 & sp0 & fp0 & _ & _ & _ & Cm0 & _ & _ & _ & _ & Ms0 & Fs0 & _ & _ & _).
destruct Entry as(vs & A & L & _).
pose proof(start_scalar_inputs w vs p ls rt(proj1 Mw)L)as Sc.
change(extra.OPT_MMAP(eval w)Qz2425.create_args=Some vs)in A.
cbn[Qz2425.create_args extra.OPT_MMAP eval]in A;rewrite Cm0,Ms0,Fs0 in A.
destruct(FLOOKUP(locals w)(strlit "new_account_charged"))in A;[|discriminate A].
destruct(FLOOKUP(locals w)(strlit "contract_address"))in A;[|discriminate A].
injection A as <-.
unfold lookup_code in L;rewrite(proj1 Mw)in L.
assert(Fn:FLOOKUP guest_table(strlit "start_child")=Some(List.map(fun key=>(strlit key,One))
["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(function_body guestFn_start_child,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- Hls _|discriminate L].
assert(Cme:has_word en0(strlit "cm")m0)by(unfold en0;rewrite <-Hls;reflexivity).
assert(Kie:has_word en0(strlit "kind")(n2w 2))by(unfold en0;rewrite <-Hls;reflexivity).
assert(Mse:has_word en0(strlit "child_mark")sp0)by(unfold en0;rewrite <-Hls;reflexivity).
assert(Fse:has_word en0(strlit "child_mem_mark")fp0)by(unfold en0;rewrite <-Hls;reflexivity).
clear Hls.
set(s:=ordinary_entry en0).
assert(Frame:state_frame s=state_frame w)by reflexivity.
assert(Seed:launch_index s).
{ destruct Launch as(b1 & q1 & rows1 & n1 & bo1 & arr1 & t1 & log1 & bu1 & f1 & i1 & m1 & ca1 & sender1 & sp1 & fp1 & T1 & J1 & Floor1 & Cm1 & Cell1 & K1 & From1 & Read1 & Ms1 & Fs1 & Room1 & Sp1 & Fp1).
assert(m1=m0)as -> by(pose proof(eq_trans(eq_sym Cm0)Cm1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(sp1=sp0)as -> by(pose proof(eq_trans(eq_sym Ms0)Ms1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
assert(fp1=fp0)as -> by(pose proof(eq_trans(eq_sym Fs0)Fs1)as Q0;injection Q0 as Q0;exact(eq_sym Q0)).
exists b1,q1,rows1,n1,bo1,arr1,t1,log1,bu1,msg,f1,i1,m0,ca1,sender1,sp0,fp0.
destruct(prelude_frame_tables w s b1 q1 rows1 n1 bo1 arr1 t1 log1 bu1 msg f1 i1 ca1 Frame T1 K1)as(Ts & Ks).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals s)key=FLOOKUP(locals en0)key).
{ intros key Ne;unfold s,ordinary_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity]. }
refine(conj Ts(conj J1(conj Floor1(conj _(conj Cell1(conj Ks(conj From1(conj _(conj _(conj _(conj Room1(conj Sp1 Fp1)))))))))))).
- unfold has_word;rewrite Loc by discriminate;exact Cme.
- destruct Read1 as[Sep|R];[now left|right;exact(created_key_keep w s _ _ _ _ _ _(preserve_reservations_frame w s b1 t1 msg f1 i1 Frame)R)].
- unfold has_word;rewrite Loc by discriminate;exact Mse.
- unfold has_word;rewrite Loc by discriminate;exact Fse. }
assert(Kind:has_word s(strlit "kind")(n2w 2)).
{ unfold s,ordinary_entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kie. }
pose proof(reached_trans _ _ _ _ _ _ Rd At0)as Rb.
pose proof(path_mapped _ _ _ _ Mw At0)as Men.
pose proof(rebind_launch_for w s msg Frame Seed Launch)as Start.
destruct(launch_tables_at_live s bs pl rows n bo arr tx log builder msg fence first Start
(lookup_indexes_frame w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))
as(T & Floor & m & ca & sender & sp & fp & Cm & Cell & K & From & Read & MarkS & Fs & Room & Sp & Fp).
pose proof(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB)as Bs.
intros d To.
destruct(first_named_call destroy_mark(in_list body_names)(in_list body_reach)(proj1 body_closed)root en0 _ d
(proj1 Men)(proj2 body_closed)To ltac:(vm_compute;reflexivity))as(f & c & x & args & b & ls1 & rt1 & N & Lx & Here & En & In).
assert(Want:start_calls c=true).
{ apply(calls_one_here _ c f args Here);destruct(named_one _ _ N)as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(start_walk en0 x c Lx Want)as[(Lp & Rp)|(z & Pre & Rp & Rz & Lz)].
- (* inside the prelude *)
pose proof(reached_trans _ _ _ _ _ _ Rb Rp)as Path.
change(reached frame_dispatch_call a child_prelude s)in Path.
pose proof(path_mapped _ _ _ _ Men Rp)as Ms.
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
destruct(named_one _ _ N)as[<-|[<-|[<-|[]]]].
+ exact(new_account_destroy cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s c x args b ls1 rt1
D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Bs Lp Here En d In).
+ exact(new_account_nonce cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s c x args b ls1 rt1
D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Bs Lp Here En d In).
+ exfalso;exact(no_call_reach _ _ _ _ _ _ Lp Here ltac:(vm_compute;reflexivity)).
- (* after the prelude *)
assert(f=strlit "frame_start")as ->.
{ destruct(named_one _ _ N)as[<-|[<-|[<-|[]]]];[| |reflexivity];exfalso;exact(no_call_reach _ _ _ _ _ _ Lz Here ltac:(vm_compute;reflexivity)). }
clear N Want Lx.
pose proof(reached_trans _ _ _ _ _ _ Rb Rp)as Path.
change(reached frame_dispatch_call a child_prelude s)in Path.
pose proof(path_mapped _ _ _ _ Men Rp)as Ms.
pose proof(reached_trans _ _ _ _ _ _ Rb Rz)as Visit.
pose proof(path_mapped _ _ _ _ Men Rz)as Mz.
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Names:creation_locals en0 z).
{ apply creation_init_locals;[exact Kie|].
pose proof Pre as Step1;change(evaluate(child_prelude,set_var(strlit "csnap")(ValWord(n2w 0))en0)=(None,z))in Step1.
rewrite evaluate_eqn in Step1;cbn[child_prelude function_body guestFn_start_child body evaluate_body eval set_var set_locals locals]in Step1.
rewrite FLOOKUP_UPDATE,Kie in Step1;exact Step1. }
destruct Names as(Snap0 & Names).
assert(Keys:scalar_locals z(strlit "csnap"::resume_args)).
{ intros key[<-|I0];[exact Snap0|].
destruct(Sc key I0)as(v9 & H);exists v9;unfold has_word;rewrite Names by auto;exact H. }
assert(NamesS:forall key,key=strlit "cm" \/List.In key resume_args ->FLOOKUP(locals z)key=FLOOKUP(locals s)key).
{ intros key I0;rewrite Names by tauto;unfold s,ordinary_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[exfalso;subst key;destruct I0 as[E0|[E0|[E0|[E0|[E0|[E0|[E0|[]]]]]]]];discriminate E0|reflexivity]. }
assert(Base:prelude_indexed s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(indexed_prelude_parent_cut input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms
Base (qbb_frame e w s ev rec Frame Bank) Pre))as Iz.
pose proof(creation_prelude_packet_cut bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(prelude_rows_words_cut bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_ & Tz & Kz & All & Close & Above).
destruct(executing_scratch_ptr s ev rec(proj1(proj1(qbb_frame e w s ev rec Frame Bank))))as(top & H & Bound0 & Cap).
rewrite Sp in H;injection H as <-.
destruct(creation_prelude_bundle_cut cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z
D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre Bs)as(Pin & Snap).
assert(Time:lower<=clock(snd(evaluate(frame_dispatch_call,a))))by(now rewrite Body).
pose proof(creation_open_arenas input ctxt s0 k lower _ a z D U P Root Visit Time)as Arena.
assert(Cells:forall i,i<176 ->gas_cell z m i=gas_cell s m i).
{ intros i L0;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite frame_slot_offset by lia;reflexivity).
unfold gas_cell;apply Above;lia. }
pose proof(proj1(proj1 Iz))as Exec.
pose proof Exec as((Ez & Cz & _) & _).
change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev))in Ez.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Iz))))))as Empty.
assert(Cmz:has_word z(strlit "cm")m)by(unfold has_word;rewrite NamesS by auto;exact Cm).
assert(Kz0:has_word z(strlit "kind")(n2w 2))by(unfold has_word;rewrite Names by auto;exact Kie).
assert(Ptr:FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Close by(cbn;tauto);exact Sp).
destruct(open_walk z x m(n2w 2)ev rec c args Mz Cmz Kz0 Keys Ez Cz Lz Here)
as(op & opened & child & cr & PathO & E & Msg & Tag & Open & Mx & G & Ar & Act & C & _ & Link0 & Other).
pose proof(reached_trans _ _ _ _ _ _ Visit(lreach_reached _ _ _ _ Lz))as At.
pose proof(entry_reached _ _ _ _ _ _ _ _ _(lreach_reached _ _ _ _ Lz)Here En)as AtB.
assert(b=function_body guestFn_frame_start)as ->.
{ rewrite(Qz125c.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity. }
set(entry:=set_locals ls1(dec_clock x))in *.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(state_frame op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(creation_open_geometry op opened entry m ca ev rec child cr Mop
ltac:(change(guest_arenas(state_frame op));now rewrite E)
ltac:(unfold empty_word;rewrite Ge;exact Empty) Fr
ltac:(rewrite Ge;exact Ez) ltac:(rewrite Ge;exact Cz) ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold gas_cell;rewrite Me;exact(eq_trans(Cells 32 ltac:(lia))Cell)) Msg Tag Open G C Other)
as(Fc & Bottom & GapC & CutC & Link & To2 & Upper & Lower & Hp & Order & Fresh).
rewrite Me in Upper,Lower;unfold heap_ptr_at in Hp;rewrite Ge in Hp.
destruct(prelude_frame_tables z op bs pl rows n bo arr tx log builder msg fence first ca E Tz Kz)as(Tp & Kp).
assert(De:memaddrs entry=memaddrs z)by exact(eq_trans(proj2 Mx)(eq_sym(proj2 Mz))).
assert(Be0:be entry=be z)by exact(reached_byte_order _ _ _ _(lreach_reached _ _ _ _ Lz)).
pose proof(creation_entry_tables op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans De(f_equal(@memaddrs 64 _)(eq_sym E))) (eq_trans Be0(f_equal(@be 64 _)(eq_sym E))) Open G
ltac:(rewrite Me;exact Lower) Tp Kp)as(Switch & Te & Ke & J2).
rewrite Ge in J2.
assert(JournalE:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J2,(dispatch_journal input ctxt s0 k a _ z _ D Root Visit (proj1 journal_globals_fixed));exact Journal. }
assert(Sent:gas_cell entry m 16=panSem.Word sender).
{ unfold gas_cell;rewrite Upper;[exact(eq_trans(Cells 16 ltac:(lia))From)|rewrite frame_slot_offset by lia;lia]. }
assert(ReadZ:readable_key bs tx msg fence first z sender).
{ destruct Read as[Sep|Cr];[now left|right;exact(created_key_keep s z _ _ _ _ _ _ All Cr)]. }
assert(SenderEntry:readable_key bs tx msg fence first entry sender).
{ exact(readable_key_keep z entry _ _ _ _ _ sender
(preserve_reservations_trans z op entry _ _ _ _ _ (preserve_reservations_frame z op _ _ _ _ _ E)(proj1 Switch)) ReadZ). }
pose proof(proj1 Tz)as(hp & old & fresh & warm & H & Al & Lim & _).
assert(Placed:pinned_bundle cacheTag entry bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ refine(world_bundle cacheTag z entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb sel H (Hp hp H) Al
(conj(N.le_refl _)Lim) De Be0 _ Before After _ Pin).
- intros key I0.
pose proof(proj1(forallb_forall _ _)creation_open_global_check key I0)as Pass;apply andb_true_iff in Pass as[Cl B0].
change(globals entry)with(globals x);rewrite G,(run_keeps_key _ _ Cl (function_body guestFn_frame_open,op) (proj1 Mop) B0 _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound1;change(w2n hp<=scratchStart)in Lim;apply Lower;lia. }
refine(frame_start_destroys entry(proj1 Mx)_ d In).
intros en1 Pro Eq1.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Visit AtB)Pro)as Vp.
assert(Cells1:forall q i,gas_cell en1 q i=gas_cell entry q i)by(intros;unfold gas_cell;now rewrite(f_equal memory Eq1:memory en1=memory entry)).
assert(G1:globals en1=globals entry)by exact(f_equal globals Eq1).
destruct(prelude_frame_tables entry en1 bs pl rows n bo arr tx log builder msg fence first ca Eq1 Te Ke)as(T1 & K1).
refine(prologue_destroys cacheTag buf ws sel kb input ctxt s0 k lower en1 child m bs pl rows n bo arr tx log msg fence first sender ca
D U P(reached_trans _ _ _ _ _ _ Root Vp)Work(pinned_frame cacheTag entry en1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq1 Placed)
_ _ Fc(eq_trans(Cells1 _ _)Link)T1 ltac:(rewrite G1;exact JournalE)(eq_trans(Cells1 _ _)Sent)(eq_trans(Cells1 _ _)To2)
(readable_reserved _ _ _ _ _ _ _(readable_key_keep entry en1 _ _ _ _ _ sender(preserve_reservations_frame entry en1 _ _ _ _ _ Eq1)SenderEntry))
(readable_reserved _ _ _ _ _ _ _(or_intror K1))).
+ intros r8 t8 Run;pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ Vp Body Run)as Low1;lia.
+ change(FLOOKUP(globals en1)(strlit "ev")=Some(ValWord child));rewrite G1;exact Act.
Qed.
End TrackCache.
End Qz41be.

Module Qz41bf.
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
Import HostMemory.
Import extra.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import Qz31d4.
Import Qz2378 Qz22cc Qz2412 Qz233d Qz21e1 Qz12c Qzb Qz2f5f Qz1cc9 Qz1c53 Qz483 Qz1c07 Qz1cc1 Qz487 Qz1f44 Qz2ef2 Qz2efa Qzf0e Qz130e Qz3000 Qz30ad Qz329f Qz30af Qz32a2 Qz31cf Qz30a5.
Import Qz31cd Qza12.
Import Qz3269.
Import Qz2faa Qz1990 Qz20d3 Qz20af Qz2e78 Qz13eb Qz13e3 Qz45e Qz1f6e Qz207 Qz136 Qzd9f Qzd6c Qzf58 Qz70 Qz2c4 Qz2ef Qz1c59 Qz1c4a Qza1 Qz327d Qz31e6 Qz33c8 Qz33d1 Qz33ce Qz33cd Qz33d4 Qz3258 Qz3217 Qz2ea5 Qz3020 Qz2ec5 Qz1e3.
Import Qz2ec3 Qz2eee Qz3050 Qz3052 Qz304b.
Import Qzd.
Import Qzd81.
Import Qz3cae.
Import Qz3772.
Import Qz18b3.
Import Qz18b7.
Import Qz1170.
Import Qz1197.
Import Qzf38.
Import Qz4186.
Import Qz321a.
Import Qz1ae5 Qz209c Qz21cc Qz2448 Qz1a70 Qzd77 Qz1b30 Qzda6 Qz200 Qz206 Qz203 Qz36a Qzfc5 Qz26 Qz1e Qz13b8 Qz2ec8 Qz7ca Qz1d0 Qza0 Qz2e75 Qz32ac Qz2fee Qz31a3 Qz30e2 Qz30e6 Qz305f Qz31d2 Qz1ba7 Qz1a87 Qzf20 Qzf Qz15 Qz11ad Qz2f3e Qz2f5e Qzaf.
Import Qz118b Qz1dd Qz30f Qz29c2 Qz31e1 Qz3169 Qz31ce Qz1189 Qz89e Qz17d9 Qz1d74 Qz1f40 Qz2fe6 Qz1f41 Qz1cc8 Qz1f43 Qz2fa6 Qz2f92 Qza01 Qz3bd6 Qz248 Qz1029 Qz12dc Qz4191 Qz4194 Qz419c Qz419d Qz41b4 Qz41be Qz417f Qz400a Qz403d Qz403f Qz40c8.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
(** * CREATE and CREATE2 only run cheap destroys, whatever their results *)
Definition handler_names:=[strlit "generic_create"].
Definition creation_names:=[strlit "increment_nonce";strlit "start_child"].
Definition skipped_names:=[strlit "generic_create";strlit "increment_nonce";strlit "start_child"].
Fixpoint clean(n:nat)(seen todo:list funname):list funname:=match n with O=>seen|Datatypes.S n=>match todo with []=>seen|f::rest=>
if in_list seen f||in_list skipped_names f then clean n seen rest else
clean n(f::seen)(ep_callees(match FLOOKUP guest_table f with Some(_,(b,_))=>b|None=>panLang.Skip end)++rest) end end.
Definition handler_reach:=Eval vm_compute in clean 4000[](ep_callees(creation_handler true)++ep_callees(creation_handler false)++ep_callees gc_body).
Example handler_closed:forallb(excluded_entry destroy_mark(in_list handler_reach))(functions guestAst)=true /\
excludes_site destroy_mark(fun f=>in_list handler_names f||in_list handler_reach f)(creation_handler true)=true /\
excludes_site destroy_mark(fun f=>in_list handler_names f||in_list handler_reach f)(creation_handler false)=true /\
excludes_site destroy_mark(fun f=>in_list creation_names f||in_list handler_reach f)gc_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Section TrackCache.
Context (cacheTag:storage_pin).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_destroys {ow} sel ws kb root stack tail l input ctxt s0 k lower(a u e:S) ev rec bs pl rows n bo arr tx log msg fence first buf d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->
w2n sponge_frontier<=w2n ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
reached frame_dispatch_call a(creation_handler d)e ->state_frame e=state_frame a ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l a ->guest_arenas a ->placed_frame_buffer a ev ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
reserved_chain a bs tx msg fence first ((ev,rec)::tail) ->
gas_cell a ev 168=gas_cell a msg 152 ->linked_slot a msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
transaction_fields_after_record a tx ->
(forall spec,List.In spec tx_rows ->linked_transaction_field a tx spec) ->
pinned_bundle cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->
cheap_destroys(creation_handler d)e.
Proof.
intros D start builder Work High Front Before After U P Site Handler Ea Body Low Nest X Arena Pb Layout Target Chain Link Init Journal Fields Links Bundle t To.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Ok:excludes_site destroy_mark(fun f=>in_list handler_names f||in_list handler_reach f)(creation_handler d)=true)
by(destruct d;[exact(proj1(proj2 handler_closed))|exact(proj1(proj2(proj2 handler_closed)))]).
destruct(first_named_call destroy_mark(in_list handler_names)(in_list handler_reach)(proj1 handler_closed)(creation_handler d)e _ t
(proj1 Me)Ok To ltac:(vm_compute;reflexivity))as(f & c & caller & args & b & ls & rt & N & L & Here & Enter & In).
destruct(named_one _ _ N)as[<-|[]].
pose proof(lreach_reached _ _ _ _ L)as Rc.
assert(b=gc_body)as ->.
{ rewrite(Qz125c.entry_body caller _ _ _ _ _(path_code _ _(proj1 Me)_ _ Rc)Enter);reflexivity. }
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Rc Here Enter)as At.
set(en:=set_locals ls(dec_clock caller))in *.
destruct(generic_entry_prefix d e en(proj1 Me)At)as(pre & Pre & Eq).
pose proof(creation_packet_prefix_at_cut root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain pre None Pre Logic.I)as(Flds & Cells & Words & Ix & Pass).
destruct(receipt_handler_sender_cut input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e Handler Ea)as(Keep & Sender).
destruct(Keep pre None Pre Logic.I)as((Banks & Buffer & _) & _).
destruct(creation_bundle_prefix_at_cut cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target pre None Pre Logic.I)as(Bpre & Spre).
assert(Reg:creation_registered cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en).
{ split;[|exact(conj(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)(account_snapshot_frame a pre en bs tx Eq Spre))].
refine(conj(qbb_frame e pre en ev rec Eq(conj Banks Buffer))(conj _(conj _(conj(lookup_indexes_frame pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)
(packet_reservations_trans a pre en _ _ _ _ _ _ Pass(packet_reservations_frame pre en _ _ _ _ _ _ Eq)))))).
- intros c0 q Fr0 Gap0 Cl Hand _ Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@memory_globals HostMemory.HostMemory)Eq)(Cells c0 q Fr0 Gap0 Cl Hand Cell)).
- intros i Hi;unfold gas_cell;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
destruct(Sender en At)as(Seed & ca & Arg & Key & Slot).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
destruct(first_named_call destroy_mark(in_list creation_names)(in_list handler_reach)(proj1 handler_closed)gc_body en _ t
(proj1 Men)(proj2(proj2(proj2 handler_closed)))In ltac:(vm_compute;reflexivity))as(f & c1 & x & args1 & b & ls1 & rt1 & N1 & L1 & Here1 & Enter1 & In1).
destruct(named_one _ _ N1)as[<-|[<-|[]]].
- exact(creation_nonce_site cacheTag sel ws kb ow input ctxt s0 k lower a u en e e ev rec bs pl rows n bo arr tx log buf msg fence first ca
D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Slot Journal Reg c1 x args1 b ls1 rt1 L1 Here1 Enter1 t In1).
- destruct(creation_child_site cacheTag sel ws kb ow input ctxt s0 k lower a u en e e ev rec bs pl rows n bo arr tx log buf msg fence first ca
D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Slot Journal Reg c1 x args1 L1 Here1)as(-> & Qx & Launch & Sc).
assert(args1=sc_args)as -> by exact(eq_sym(proj2 Here1)).
exact(start_child_destroys cacheTag sel ws kb input ctxt s0 k lower a u x e ev rec bs pl rows n bo arr tx log buf msg fence first b ls1 rt1
D Work High Before After U P Site(reached_trans _ _ _ _ _ _ Rh Sc)Body Low Fr Gap Journal Qx Launch Enter1 t In1).
Qed.
End TrackCache.
End Qz41bf.

Module Qz41c0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.


Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import Qz3269 Qz3169.
Import Qz1990 Qz20d3 Qz2448 Qz1a70 Qz2e78 Qz13eb Qz13e3 Qz1b30 Qz1f6e Qz136 Qz36a Qzfc5 Qz13b8 Qz1c59 Qz2ec8 Qz1c4a Qz2e75 Qz327d Qz31e6 Qz33c8 Qz33d1 Qz33ce Qz33cd Qz33d4 Qz3258 Qz2ec5 Qz30e6 Qz2f3e.
Import Qz2ec3 Qz2eee Qz304b.


Import Qz3cae.
Import Qz3772.

Import Qz18b7.
Import Qz1170.
Import Qz1197.
Import Qzf38.
Import Qz40c8 Qz403f Qz417f Qz4186.
Import Qz334e.
Import Qz3302 Qz32fb Qz2b8d Qz3300 Qz30e2 Qz3310.
Import BBCopy Qz30c.
Import Qz1e3 Qza0 Qz2faa.
Import Qz3349.
Import Qz3348.
Import Qz332e.
Import Qz32e3.
Import Qz265b.
Import Qzd80 Qz1f62 Qz20af Qz20b0 Qz1f71 Qzd77 Qzf1f Qz47c Qz47d Qzb Qz190f Qz474 Qz45e Qz200 Qz206 Qz207 Qzd9f Qz1923 Qz70 Qz1e Qz2c4 Qz2df Qz7ca Qz1928 Qz2008 Qz1ee8 Qz1b41 Qz1d0 Qza1 Qz3060 Qz31f3 Qz3216 Qz3043 Qz2ea6 Qz3212 Qz3217 Qz2ea5 Qz2eae Qz3040 Qz30e1 Qz31ec Qz3218 Qz31f1 Qz3050 Qz3052 Qz2db5 Qz18bb Qz1e33 Qz782 Qzf20 Qzf Qzd44 Qz15 Qz352 Qza01 Qz18b3.
Import Qz32bb Qz3020 Qz3292.
Import Qz208a Qz32da.
Import Qz32e0 Qz31a3 Qz31a2.
Import Qz334f Qz32ff Qz32e1 Qz9b Qz26 Qz20b7 Qz20b2 Qz2119 Qzf58 Qz2ef.
Import Qzd Qzd81 Qz3361 Qz3362 Qz3363 Qz3365 Qz3366 Qz3368 Qz336d Qz338a Qzd6c.
Import Qz338b Qz338c Qz13d6.
Import Qz2ea4.
Import Qz338d.




Import Qz9b Qz136.
Import Qz1b1a Qz1b20 Qz3019 Qz204d.
Import Qz2064 Qz475.


Import Qz1029.
Import Qz13ba Qz1f62.
Import Qz22 Qz1f Qz33d Qz47d Qz8a Qzf7a Qz7ad.
Import Qz351 Qzf63 Qz50f Qz1ebd Qzf5c.
Import Qzf61 Qzf62 Qz474 Qz18b3 Qz280 Qz2de Qz143.
Import Qz18bb Qz1011 Qz13b7 Qz13b6 Qz32e0.
Import Qz3081 Qz307d Qz3018 Qz3786 Qz3787 Qz3788 Qz1a98.
Import Qz2207 Qz1a99 Qz3017 Qz378d Qz1989 Qz3040 Qz378a.
Import Qz334f Qz3215 Qz338d Qz3541 Qz353f.
Import Qz353b Qz353c Qz378e.
Import Qz30c Qza01 Qz20e8.
Import Qz2744.
Import Qz20f6 Qz20f5 Qzd6c.
Import Qz20d7 Qz2746 Qz20cf Qz20d2 Qz20f2 Qz20ec Qz20f1.

Import Qz20bf.

Import Qzb.



Import Qzfa.

Import Qz207.
Import Qz1c19 Qz7cd Qz13d6.
Import Qz2083 Qz20d0 Qz120c Qz1b2b.
Import Qz1c25 Qz1bd9 Qz1c23 Qz1429 Qz4c7 Qz1c07 Qzf0e Qze74.
Import Qz1c2c Qz1c8c Qz1a0 Qz1ce7 Qzf30 Qzdff.
Import Qz2084 Qz1cb2 Qz45e Qz1ce8.
Import Qz20e4 Qz20b0 Qz20af Qz352 Qz121b Qz11e9 Qz199c Qz1928 Qz207e Qzf58 Qz274 Qz70 Qzc4 Qz1925 Qz774.
Import Qz274d Qzc46 Qz130e.
Import Qza02 Qz9b0 Qz9af Qz2c1 Qz1719 Qzcbd Qz9fb Qz342 Qz2e78 Qz846 Qz31a4.
Import Qz20b7 Qz20b2.

Import Qz2014 Qz12c Qzd Qz257 Qz4f8 Qz788 Qz125c Qz33e Qz2e6 Qz362 Qz37d Qz13c3 Qz96 Qz37c Qz13c4 Qzd9f Qz1eec Qz2010 Qzede Qz1cb9 Qz2012 Qz377 Qz483 Qz95b Qz2c4 Qz1ba0 Qz3ba Qz197c Qz2ef Qzeb Qz36b Qz78f Qz200a Qz2008 Qz1b4a Qz375 Qz1c62 Qz1ee8 Qz11bf Qzda3 Qzee1 Qz1dd Qz1b41 Qz95c Qz1930 Qz312 Qz1b3c Qz782 Qz1e3 Qz6f Qzda0 Qz1c64 Qz1b3b Qzee5 Qz13c7 Qz95d Qz1e2 Qzc7 Qz787.
Import Qz2faa Qz2f9a Qz209e Qz2098 Qz1f71 Qz45f Qz13e3 Qz2f9c Qz3049 Qz3024 Qz2f91 Qz2f99 Qz2fb3 Qz2fb4 Qz2fc5 Qz2fc9 Qz2f41 Qz2f43 Qz2f5c Qz2f80 Qz2f8d Qz2f8e.
Import Qz301f.
Import Qz31a5 Qz3020 Qz304a Qz2018 Qz1feb Qz780 Qz1f72 BBPc Qz201d BBJump BBSwap Qz2023 Qz2025 Qz2027 Qz2028 Qz202a BBCopy Qz2088 Qz208a Qzfc2 Qz1e33 Qz111c Qz13e8 Qz31a7 Qz31a8.
Import Qz3ba0 Qz3b99 Qz365f Qz378c Qz378b Qz378f Qz31a6 Qz3a9f Qz365d Qz20b3 Qz20eb Qz2119.
Import Qz3ba1.
Import Qz87e.
Import Qz304b.
Import Qz31c9.
Import Qz31a0.
Import Qz31c0.
Import Qz170e.
Import Qz248.
Import Qz12dc.
Import Qz417f Qz2e32 Qz2e33 Qz3f6c Qz3f6d Qz784 Qz87a.
Import Qz169f.
Import Qz202 Qzf5b Qz2df.
Import Qz4180 Qz4181 Qz4187 Qz4188 Qz418b.
Import Qz418a Qz4007 Qz403f Qz40c8.
Import Qz321a Qz3169.
Import Qz1ae5 Qz209c Qz21cc Qz2448 Qz1a70 Qzd77 Qz1b30 Qzda6 Qz200 Qz206 Qz203 Qz36a Qzfc5 Qz26 Qz1e Qz13b8 Qz2ec8 Qz7ca Qz1d0 Qza0 Qz2e75 Qz32ac Qz2fee Qz31a3 Qz30e2 Qz30e6 Qz305f Qz31d2 Qz1ba7 Qz1a87 Qzf20 Qzf Qz15 Qz11ad Qz2f3e Qz2f5e Qzaf.
Import Qz31ce Qza12.
Import Qz30e5 Qz118b Qz1189 Qz17d9 Qz1d74 Qzf38 Qzf33 Qz31cd Qza14 Qz418c Qz41bf.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
(** * CREATE and CREATE2 at a loop head, without premises about their own state *)
Section Heads.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem creation_round d input ctxt s0 k lower (x s h:S) bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
open_head start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,current_chain x ev rec tail ->receipt_readable_target bs tx msg fence first x ev) ->
reached Qz15.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
late_run lower frame_dispatch_call s ->
reached frame_dispatch_call s(creation_handler d)h ->state_frame h=state_frame s ->cheap_destroys(creation_handler d)h.
Proof.
intros D start U Prior(Geo & Bank & Keys & (Full & Stack & Owned & Order) & Journal0 & Store)Target Site Begin Late Hit Eq.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Bf & _).
pose proof Journal0 as(Runtime0 & _ & Before & After & (e & rr & aa & ak & _ & _ & _ & L0) & Core0 & Links0 & Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0 & Runtime1 & (hq & Rows0) & Child0).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold active_child in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:current_chain x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(xinv_data x s root stack ev rec tail l Nest (f_equal(@memory_globals _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:placed_frame_buffer s ev)by(change(placed_frame_buffer(state_frame s)ev);rewrite Begin;exact Bf).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x s _ Begin (Store ev rec tail Chain))as Old.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(readable_target_frame bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(packet_owner_reserved start x bs tx msg fence first Full Stack Owned)as(AllRes & Logs).
pose proof(reserved_chain_mg x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
(* the tables at the dispatch *)
assert(Runtime:runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(storage_head_tables s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:live_lookup_core s)by exact(lookup_core_frame x s Begin Core0).
assert(Links:caller_table_links s)by exact(caller_table_links_frame x s Begin Links0).
pose proof Runtime as(hp & old & fresh & warm & Ptr & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_handler_layout input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site (handles_from_core s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:current_chain s ev rec tail).
{ unfold current_chain;rewrite Eg;exact(conj Ev(conj Cur(spill_chain_memory x s ev rec _ Em Spill))). }
assert(Reads:read_indexes s bs tx).
{ destruct Core as(b1 & t1 & B1 & T1 & _ & Rd);rewrite Bs in B1;injection B1 as <-;rewrite Ts in T1;injection T1 as <-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf & Tl & _).
assert(Indexed:indexed_transfer_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:linked_frame_state s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(linked_frame_transfer x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
(* the bundle at the dispatch *)
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & _ & _ & _ & Key & _).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb D Site (proj1 Old) Key)
as(_ & ws & prior & _ & Work & _ & _ & _ & Cache & _).
assert(OwnerS:exists own,runtime_tables_owning s bs tx msg fence first own /\
forall p r,List.In(p,r)(cons (ev,rec) tail) ->forall b len,packet_allocations s p b len ->own b len /\w2n msg+176<=w2n b).
{ destruct Owned as(regions & Owner & All).
exists regions;split;[exact(preserve_reservations_frame x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(packet_allocations (state_frame s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(store_bundle_entry s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia) Cache)
as(Reg0 & item & address & inner & Place & Gaps & Loc & High & Rows & Sep).
destruct(evaluate(frame_dispatch_call,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity).
pose proof(cut_dispatch_arenas start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_ & _ & _ & _ & _ & _ & _ & Fit0 & _).
pose proof(dispatch_key_gap input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_ & _ & Child & Wl).
pose proof(load_cell_word s ev 168)as C1;pose proof(load_cell_word s msg 152)as C2.
assert(Same:gas_cell s ev 168=gas_cell s msg 152)by(rewrite C1,C2;exact(f_equal panSem.Word(proj1 Wl))).
assert(Slot:linked_slot s msg 152).
{ destruct OwnerS as(own & R & _).
destruct Child as(floor0 & Access).
intros h0 Ptr0.
destruct(rebase_child_rows_to_runtime s bs tx h0 msg fence first own ev floor0 aa ak R Ptr0 Access(proj1 Wl)(proj2 Wl))as(A & _ & _ & _ & Ra & _).
exists aa;split;[rewrite C2,<-(proj1 Wl),A;reflexivity|exact Ra]. }
refine(creation_destroys(item,(0,address))(chain_regions s((ev,rec)::tail))ws kb root stack tail l input ctxt s0 k lower s u h ev rec bs pl rows n bo arr tx log msg fence first buf d
D Work KeyGap(proj1 Work)Before After U Prior Site Hit Eq Run Low Nest X Arena Buf Layout Ta Res Same Slot Jn Tf Tl _).
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold pin_floor;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End Heads.
Lemma creation_covered(d:bool)f k:bodyof f=creation_handler d ->opcode_cheap f k.
Proof.
intros B;unfold opcode_cheap,opcode_place;rewrite B.
refine(covered_map _ _ _(covered_both _ _ covered_ground_holds loop_head_targets)).
intros input ctxt s0 r ((D & _ & _ & U & P & _) & Targets)E head x s h (Hd & Open & Pre & On & Late & Site & Begin & _ & Hit & Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & O & Ta).
refine(creation_round d input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem create_covered:opcode_cheap(strlit "op_create")240.
Proof. apply(creation_covered false);vm_compute;reflexivity. Qed.
Theorem create2_covered:opcode_cheap(strlit "op_create2")245.
Proof. apply(creation_covered true);vm_compute;reflexivity. Qed.
End Qz41c0.

Module Qz41c1.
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
Import SourceSemantics.
Import extra.
Import lemmas.
Import Ast.
Import alignment.
Import SourceSemantics Parameters.
Import Qz1d87 Qz21df Qz1f0c Qz1f37 Qz1f0e Qz1cdf Qz223c Qz21a6 Qz21a1 Qz2250 Qz1d89 Qz1d90 Qz45e Qz1a9c Qz1186 Qz1183 Qze13.

Import Qz116c Qz11ef Qz2c1 Qz226b Qzf24 Qz1bd Qz116b Qz11f0 Qze02 Qz36b Qz769 Qz822 Qz848 Qz190 Qz12b Qz1189 Qz11f4 Qz11d1.
Import Qzd80 Qz13e0 Qz120c Qz11e9 Qz118a Qz118b Qz89e.
Import Qzf76.

Import Qz3274.
Import Qz116d Qz2270 Qz21e1 Qzb Qzfa2 Qz1b30 Qz36a Qz208d Qz1f44 Qz2ef3 Qz2ef7 Qz2ef4 Qz1f40 Qz11ca Qz13b8 Qz1928 Qz1170 Qzf2c Qz329a Qz31cf Qz30d5 Qz3223 Qz30e6 Qza01.


Import Qz1cd1 Qz21c4 Qz192f Qz257 Qzfaa Qz1bd3 Qz1c25 Qz1ac2 Qz31d6 Qz1a0.
Import Qz31d3 Qz321f.
Import Qz21dd Qz21e0 Qz2118 Qz234a Qz265b Qz226a Qz2610 Qz20ed Qz2172 Qz12c Qzda6 Qzf57 Qz3296 Qz1a87 Qzb4.
Import Qz31df Qz3169.
Import Qz1cd0 Qz22cc Qz2276 Qz2448 Qz2272 Qzd9f Qzfc5 Qz26 Qz11a8 Qz1abf Qz1abb Qz2f27 Qz2f5b Qz2f2e Qz31e6 Qz31d8 Qz3284 Qz205c Qzd81.
Import Qz32b5.
Import Qz2380 Qz226d Qz1a70 Qzd77 Qz1cbe Qzf1f Qzd Qzf81 Qz157f Qze93 Qz2f26 Qz13e3 Qz200 Qz96 Qz136 Qz11e8 Qz490 Qzd6c Qz483 Qz2ef2 Qz2efa Qz1f46 Qz1e Qz95b Qz2ef Qz2f49 Qz7ca Qz1dd Qz30f Qz1d0 Qz130e Qza0 Qza1 Qz3283 Qz326d Qz1e3 Qzf Qz15 Qz1e2 Qz209b Qz1ae9 Qzaf Qz9b Qz31ce Qz31cd Qza12.
Import Qz32b4.
Import Qz2f01 Qz241c Qz2280 Qz1f5e Qz21dc Qz226c Qz2253 Qz2254 Qz2252 Qz226e Qz118c Qz1197 Qze74.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
(** * The transaction fields and the links of the storage and created tables, call by call before the balance test *)
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(function_body guestFn_ext_code_of).
Definition tx_links {F}(x:state 64 F) tx:=transaction_fields_after_record x tx /\remaining_links x tx.
Lemma tx_links_low {F}(x t:state 64 F) bs pl rows n bo arr tx log builder msg fence first:
runtime_message_tables x bs pl rows n bo arr tx log builder msg fence first ->tx_links x tx ->
(forall k,List.In k table_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals x)k) ->
memaddrs t=memaddrs x ->be t=be x ->
(forall q,w2n q+8<=scratchStart ->memory t q=memory x q) ->tx_links t tx.
Proof.
intros R (Order & St & Cr) Keys Dom Byte Keep.
pose proof R as(hp & _ & _ & _ & H & _ & Hi & BT & _).
assert(P:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Keys by(cbn;auto);exact H).
assert(Own:message_table_regions bs pl rows n bo arr tx log builder fence first bs 80).
{ left;left;left;split;reflexivity. }
change(w2n hp<=scratchStart)in Hi.
destruct(old_owned_region_keeps_transaction_fields x t bs pl rows n bo arr tx log builder msg fence first
hp hp bs 80 R H P (N.le_refl _) Own BT Dom Byte (fun a Lo _=>Keep a ltac:(lia)))as(Cells & Transfer).
split.
- apply(transaction_field_floor_frame x t tx Order);intros spec Member;apply Cells.
cbn[tx_rows List.In]in Member;destruct Member as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
- split;[refine(Transfer _ _ St)|refine(Transfer _ _ Cr)].
all:cbn[tx_rows List.In];auto 10.
Qed.
Lemma tx_links_frame {F}(x t:state 64 F) tx:tx_links x tx ->memory_globals t=memory_globals x ->memaddrs t=memaddrs x ->be t=be x ->tx_links t tx.
Proof. intros(O & L) A B C;exact(proj2(paid_fields_data x x t tx(n2w 0)(conj eq_refl(conj O L))A B C)). Qed.
Lemma tx_links_of {F}(x:state 64 F) bs pl rows n bo arr tx log builder msg fence first:
indexed_transfer_tables x bs pl rows n bo arr tx log builder msg fence first ->tx_links x tx.
Proof. intros(_ & _ & O & L);split;[exact O|split;apply L;cbn[tx_rows List.In];auto 10]. Qed.
Theorem ext_code_links input ctxt s0 k(ex ef:S)v lower bs pl rows n bo arr tx log builder msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start(function_body guestFn_ext_code_of)ex ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock ef ->w2n sponge_frontier<=w2n bs ->
w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
runtime_message_tables ex bs pl rows n bo arr tx log builder msg fence first ->linked_code_cache ex tx(block_key_address bs) ->read_indexes ex bs tx ->
storage_key_order bs tx ->has_word ex(strlit "addr")target ->lookup_key ex bs tx target ->
evaluate(function_body guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->tx_links ex tx ->tx_links ef tx.
Proof.
intros D start At U P Time Sponge Gap After RM C Idx Order Addr Mode Run (Fields & Links).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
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
assert(Idxen:read_indexes en bs tx)by exact(read_indexes_state_frame ex en _ _ eq_refl Idx).
assert(Key:lookup_key en bs tx target).
{ destruct Mode as[H|(A & B)];[now left|right].
exact(conj(heap_account_read_frame true ex en tx target eq_refl A)(heap_block_read_frame ex en bs target eq_refl B)). }
destruct(key_facts_of_lookup en bs tx _ Idxen Key)as(Kp & Kb).
assert(Kaddr:has_word en(strlit "addr")target)by exact eq_refl.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
destruct(getter_cache_key input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qz1e3.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(linked_cache_state_frame ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz & Cz & _).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in * end.
assert(RM1:runtime_message_tables u1 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:linked_code_cache u1 tx(block_key_address bs))by exact(linked_cache_state_frame z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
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
assert(RM2:runtime_message_tables en2 bs pl rows n bo arr tx log builder msg fence first)by exact(runtime_msg_state_frame u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:linked_code_cache en2 tx(block_key_address bs))by exact(linked_cache_state_frame u1 en2 _ _ eq_refl C1).
assert(In2f:reached(function_body guestFn_ext_code_of)ex(function_body guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(ext_storage_key input ctxt s0 k ex _ en2 D AtF In2f)as(bs' & Bs' & Sk).
pose proof RM2 as(hp & old & fresh & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs2 & _).
rewrite Bs2 in Bs';injection Bs' as <-.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in * end.
assert(Final:state_frame last2=state_frame u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _ <-;reflexivity. }
assert(Finish:state_frame ef=state_frame z2)by(rewrite Ft1,Ft2,Final;reflexivity).

destruct(account_paid_effect input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first
D (Qz1e3.reached_trans _ _ _ _ _ _ At In) U P Body ltac:(lia) Sponge target Kp Kb Kaddr RMen)
as(_ & Paid).
destruct(paid_fields_data ex ex en tx msg (conj eq_refl(conj Fields Links)) eq_refl eq_refl eq_refl)as(_ & Oe & Le).
destruct(paid_fields_data en z en2 tx msg (Paid Oe Le) eq_refl eq_refl eq_refl)as(W & O2 & L2').
destruct(get_code_paid en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2 C2
(proj1 Order) Gap After Me2 Sk Body2 O2 L2')as(V & Rest).
refine(proj2(paid_fields_data ex z2 ef tx msg(conj(eq_trans V W)Rest)
(f_equal (@memory_globals HostMemory.HostMemory)Finish)(f_equal (@memaddrs 64 _)Finish)(f_equal (@be 64 _)Finish))).
Qed.
Section TrackCache.
Context (cacheTag:storage_pin).
Lemma pin_tables {F}(x:state 64 F) bs pl rows n bo arr tx log buf msg fence first ws kb X:
pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
runtime_message_tables x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Proof. intros(_ & item & address & inner & _ & _ & _ & _ & (prior & (rn & _ & _ & _ & _ & RM & _) & _) & _);exact RM. Qed.
Lemma pin_transfer {F}(x:state 64 F) bs pl rows n bo arr tx log buf msg fence first ws kb X:
pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
lookup_indexes x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->tx_links x tx ->
indexed_transfer_tables x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Proof.
intros(_ & item & address & inner & _ & _ & _ & _ & Rows & _) Ix (O & L).
exact(proj1(row_transfer_tables x bs pl rows n bo arr tx log buf address msg fence first _ inner Rows Ix O L)).
Qed.
Lemma price_links input ctxt s0 k lower sys ex ef v ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call sys ->
reached frame_dispatch_call sys cost_program ex ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
lower<=clock ef ->w2n(block_key_address bs)+64<=w2n log ->w2n log+journal_bytes<=w2n tx ->
witness_cache_after_workspaces start ws ->
frame_record ev ->w2n rec+104<=w2n ev ->rjbL ex ev rec ex ->
fixed_read_seed ex bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first ->
evaluate(cost_program,ex)=(Some(panSem.Return v),ef) ->
pinned_bundle cacheTag ex bs pl rows n bo arr tx log buf msg fence first ws kb X ->
tx_links ex tx ->tx_links ef tx.
Proof.
intros D start Sys Visit U P Time KeyGap After Work Fe Gap Ix (target & Sponge & Order & (RM & Cache & Idx) & Addr & Target) Run Seed Lk.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
set(builder:=BuilderKeyBuffer buf)in *.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.

set(Layout:=fun x:state 64 HostMemory.HostMemory=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
refine(proj2(proj2(proj2(price_suffix ex ef v (fun y=>rjbL ex ev rec y /\Layout y /\(account_snapshot ex y bs tx /\tx_links y tx)) Mx Run _
(fun x X=>proj2(proj2(proj1 X))) _ _)))).
{ intros x y E Dom B (Bx & Fx & Snap & Tx);split;[exact(rjbL_data ex x y ev rec E Bx)|].
split;[|split;[exact(account_snapshot_trans ex x y bs tx Snap(snapshot_same_memory x y bs tx (f_equal fst E) Dom B))|exact(tx_links_frame x y tx Tx E Dom B)]].
refine(refund_bundle cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After (refund_memory x y _) Fx).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory x). }
{ intros x y Step (Bx & Fx & Snap & Tx);split;[exact(fresh_light x y ex ev rec Fe Gap Step Bx)|].
destruct Step as(hp & stop & [H Ptr Al Bounds _ _ Dom B Keep] & Keys & _).
assert(Fy:Layout y).
{ refine(world_bundle cacheTag x y hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X H Ptr Al Bounds Dom B _ Before After _ Fx).
- intros key [<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];apply Keys;discriminate.
- intros;apply Keep;assumption. }
split;[exact Fy|split].
2:{ exact(proj2(proj2(paid_heap_words bs pl rows n bo arr tx log builder msg fence first x y hp
(pin_tables x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fx)(pin_tables y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fy) H Dom B
(fun q _=>Keep q)) (proj1 Tx) (proj2 Tx))). }
{ pose proof Fx as(_ & item & address & inner & _ & _ & _ & _ & (prior & (rn & _ & _ & _ & _ & A & _) & _) & _).
refine(account_snapshot_trans ex x y bs tx Snap
(heap_interval_accounts x y bs pl rows n bo arr tx log builder msg fence first _ A (fun _ _ W=>W) Dom B _)).
intros h a Ph _ End _ _;unfold heap_ptr_at in H,Ph;rewrite H in Ph;injection Ph as <-;exact(Keep a End). }
}
intros b ls rt val z Enter Body.
pose proof Enter as(vs & Av & L & _).
cbn[extra.OPT_MMAP eval]in Av;unfold has_word in Addr;rewrite Addr in Av;injection Av as <-.
assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(In:reached cost_program ex ec en).
{ eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact Enter]. }
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ At In)as Re.
destruct(light_ext_code input ctxt s0 k en z val lower ex ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P ltac:(lia) Sponge Fe Gap (qbb_data ex ex en ev rec eq_refl (conj(proj1 Ix)(proj1(proj2 Ix))))
(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(read_indexes_state_frame ex en _ _ eq_refl Idx)Order eq_refl(lookup_key_data ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as(W & Buf).
split.
2:{ destruct(proj2(bundle_ext_read cacheTag input ctxt s0 k lower sys en z val bs pl rows n bo arr tx log buf msg fence first ws kb X
D Sys (reached_trans _ _ _ _ _ _ Visit In) U P ltac:(lia) KeyGap After Work
(ex_intro _ target(conj Sponge(conj Order(conj
(conj(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(conj(linked_cache_state_frame ex en _ _ eq_refl Cache)(read_indexes_state_frame ex en _ _ eq_refl Idx)))
(conj eq_refl (lookup_key_data ex en _ _ _ Target eq_refl eq_refl eq_refl)))))) Body
(pinned_frame cacheTag ex en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Seed)))as(Lz & Wz).
refine(conj Lz(conj(account_snapshot_trans ex en z bs tx
(account_snapshot_frame ex ex en bs tx eq_refl(account_snapshot_start ex bs tx)) Wz) _)).
exact(ext_code_links input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first target
D Re U P ltac:(lia) Sponge KeyGap After
(runtime_msg_state_frame ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)(linked_cache_state_frame ex en _ _ eq_refl Cache)(read_indexes_state_frame ex en _ _ eq_refl Idx)
Order eq_refl(lookup_key_data ex en _ _ _ Target eq_refl eq_refl eq_refl) Body (tx_links_frame ex en tx Lk eq_refl eq_refl eq_refl)). }
exact(conj W(conj Buf(arenas_after input ctxt s0 k lower en z ec _ D U P Re ec_safe ec_complete Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
Qed.
End TrackCache.
End Qz41c1.

Module Qz41c2.
(* PaidDispatchRead for any result of the dispatch, copied by a script. *)
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzd77 Qzd Qzb Qzfa2 Qz248 Qz136 Qz11a8 Qz1e Qz30f Qz1d0 Qzf Qz2f23 Qz2ef Qz1e3 Qza0 Qza1 Qz1e2 Qzf81 Qzf85 Qz1cf4 Qz2389 Qz9b Qz7ca Qz15.
Import SourceSemantics Parameters.
Import extra.
Import Qz96 Qz11e8 Qz157f Qz2ef9 Qz200 Qz209b Qz13e3 Qzaf Qzf1f Qz1ae9 Qz95b Qz2efa Qz2f26 Qz1f46 Qz238c Qz226d Qz1cbe Qz490 Qz2f27.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma paid_dispatch_read_cut {ow} input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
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
(conj Ix Handles))).
}
destruct(paid_shapes op Op)as(Closed & Scan).
pose proof(excluded_reach _ _ Closed _ _ _ _ (proj1 M)Scan At)as No.
assert(Shape:price_site site=true /\args=[Var Local(masked_operand_name op)]).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> <-];[discriminate No|].
split;[reflexivity|];cbn[wrong_price]in No;apply priced_arg_eq;apply Bool.negb_false_iff;exact No.
}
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
reflexivity.
}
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
End Qz41c2.

Module Qz41c3.
(* PaidHandlerWarm for any result of the dispatch, copied by a script. *)
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2388 Qzd77 Qzd Qzb Qzfa6 Qzfa2 Qz197 Qz136 Qz459 Qz1e Qzf9d Qzfa4 Qzfa8 Qz30f Qz1d0 Qzf Qz238a Qz2ef Qz1e3 Qza0 Qza1 Qz2ef0 Qz1e2 Qzf81 Qzf85 Qz1cf4 Qz7ca Qz15.
Import SourceSemantics Parameters.
Import extra.
Import Qzd81 Qz2093 Qz11e8 Qz200 Qz209b Qz13e3 Qzaf Qzf1f Qz1ae9 Qz2efa Qz2f26 Qz2091 Qz2090 Qz208f Qz1f46 Qz238c Qz226d Qz490 Qz238b Qz2f44 Qz2f45.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma paid_warm_seeds_cut {ow} input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->opcode_decl op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
forall site x args p ls rt,reached(funds_setup op)e site x ->calls_here site(strlit "warm_address")args ->
Qz1d0.entry_call x(strlit "warm_address")args p ls rt ->warm_seeds rec(set_locals ls(dec_clock x)).
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb.
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))).
}
exact(paid_handler_warm a e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf M En Fe Sx Ba (proj1 Ix) Links W1 W2 J Cb).
Qed.
End Qz41c3.

Module Qz41c4.
(* PaidNestedSeed for any result of the dispatch, copied by a script. *)
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qzd77 Qzd Qzb Qz136 Qz11ca Qz1e Qz30f Qz1d0 Qzf Qz2ef Qz1e3 Qza0 Qza1 Qz1e2 Qzf81 Qzf85 Qz7ca Qz15.
Import SourceSemantics Parameters.
Import extra.
Import Qzd81 Qz2ef5 Qz11e8 Qz157f Qz200 Qz209b Qz13e3 Qzaf Qzf1f Qz1ae9 Qz95b Qz2efa Qz2f26 Qz1f46 Qz226d Qz1cbe Qz490 Qz2f46 Qz2f42 Qz2272 Qz1cd0 Qz1177 Qz1170 Qz2f47.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma paid_nested_seed_cut {ow} input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->opcode_decl op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
calls_here site(strlit "get_account")args ->sender_site site=false ->
forall v b l ty,reached(funds_setup op)e site v ->
Qz1d0.entry_call v(strlit "get_account")args b l ty ->ga_rt(set_locals l(dec_clock v)).
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb Here0 No v b l ty Rv Entry.
subst f0.
assert(Mk:nested_getter site=true).
{ unfold nested_getter;rewrite No;destruct site;cbn[calls_here]in Here0;try contradiction;destruct Here0 as[-> _];reflexivity.
}
destruct(getter_origin _ _ _ _ (proj1 M)(getter_roots op Op)Rv Mk)as(q0 & x & av & ls & rt & At & Here & Enter & ->).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Fc:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fc Look)as Eq;subst site.
refine(ext_getter_seed _ _ _ _ _ (Mx:mapped(set_locals ls(dec_clock x))) _ Here0 Entry).
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))).
}
refine(paid_handler_seed input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first q0 (strlit "ext_code_of") av (function_body guestFn_ext_code_of) ls rt
D U Saved Op M Fe Floor Order J Cb (reached_trans _ _ _ _ _ _ Site Rd) At _ (or_introl eq_refl) Here Enter).
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End Qz41c4.

Module Qz41c5.
(* LightAlive for any result of the dispatch, copied by a script. *)
Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.

Import SourceAllocation.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qz2f05 Qz468 Qz505 Qzd Qz7aa Qz259 Qzb Qze93 Qz200 Qz136 Qz1cce Qz1ccc Qz466 Qz24e Qz26 Qz1f45 Qz208d Qz1f41 Qz1f44 Qz1f40 Qz1f46 Qz1e Qz95b Qzfa Qz2ef Qz7ca Qz30f Qz1d0 Qz489 Qz1e3 Qz1177 Qzd81 Qzf Qz1ac8 Qz1d85 Qz15 Qz1e2 Qz2f06. Import Qz418e.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Lemma alive_inv_anch_cut {ow} input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "is_account_alive")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->Qz1d0.entry_call x(strlit "is_account_alive")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->
preserves_invocation(before_mark mark body)e(rjbL o ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
assert(C0:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(cut_invocation_anchor_cut a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
assert(GS:forall x' p' ls' rt' r' z',reached(before_mark mark body)e site x' ->Qz1d0.entry_call x'(strlit "is_account_alive")args p' ls' rt' ->
evaluate(p',set_locals ls'(dec_clock x'))=(r',z') ->
reached Qz15.entry_call start(function_body guestFn_is_account_alive)(set_locals ls'(dec_clock x')) /\lower<=clock z' /\ga_rt(set_locals ls'(dec_clock x'))).
{ intros x' p' ls' rt' r' z' At' Enter' Body'.
destruct(cut_invocation_anchor_cut a u e x' z' mark body site _ args p' ls' rt' r' lower Rd DRun Low At' Here Enter' Body')as(Lz' & Rp').
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp'))as Mn'.
pose proof Enter' as(vs' & _ & Look' & _).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mn')Fn Look')as Bq;subst p'.
exact(conj(reached_trans _ _ _ _ _ _ Site Rp')(conj Lz'(Seeds x' _ ls' rt' At' Enter'))).
}
pose proof(is_account_alive_inv_light input ctxt s0 k lower(before_mark mark body)e o ev rec site args D U P Me Fe Gap Here GS
x _ ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Body Fl)as(Bz & Pz).
exact(conj Bz(conj Pz(arenas_after input ctxt s0 k lower _ z _ r D U P(reached_trans _ _ _ _ _ _ Site Rp)alive_safe alive_complete Body Fl Lz(proj2(proj2 Ix))))).
Qed.
End Qz41c5.

Module Qz41c6.
(* PaidAliveWriter for any result of the dispatch, copied by a script. *)
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2388 Qzfa9 Qzd77 Qzd Qzb Qz248 Qz136 Qz11a8 Qz509 Qz1e Qz30f Qz1d0 Qzf Qz238a Qz1e3 Qz1dd Qza0 Qza1 Qz1e2 Qzf81 Qzf85 Qz1cf4 Qz9b Qz2ef2 Qz7ca Qze13 Qz15.
Import SourceSemantics Parameters.
Import extra.
Import Qzd81 Qz96 Qz2092 Qz2093 Qz11e8 Qz157f Qz2ef9 Qz1f40 Qz489 Qz200 Qz209b Qz13e3 Qzaf Qzf1f Qz1ae9 Qz2da Qz95b Qz2efa Qz2f26 Qz2091 Qz2090 Qz208f Qz1f46 ReachKey Qzf9c Qz226d Qz1cbe Qz490 Qz24e Qz2f46 Qz2272 Qz1cd0 Qz1170 Qz2f06 Qz2f49 Qz2380 Qz208d Qz2f4a. Import Qz41c5.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma paid_alive_writer_cut {ow} input ctxt s0 k lower (a u e:S) f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
opcode_decl 241=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w 241)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup 241)e P ->
calls_here site(strlit "is_account_alive")args ->
preserves_invocation(before_mark funds_mark(function_body f0))e(rjbL e ev rec)site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb Here.
subst f0.
refine(alive_inv_anch_cut input ctxt s0 k lower a u e e ev rec funds_mark _ site args D U Saved Site Rd DRun Low Fe Gap Here _).
intros x p ls rt At Enter.
assert(Mk:alive_call site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity.
}
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))).
}

assert(Tx:lower<=clock x).
{ destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
}
destruct(paid_code_success input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call alive_clear
D U Saved (or_introl eq_refl) M Fe Floor Order J Cb (reached_trans _ _ _ _ _ _ Site Rd) At Tx alive_closed alive_code_path Mk eq_refl)
as(z & Rz & Tail & Iz).
pose proof(alive_path_frame _ paid_alive_path _ _ _ (path_code _ _ (proj1 M) _ _ Rz) Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(lookup_indexes_frame z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as(RM & _ & Reads).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,(ev+n2w 240)%w.
split;[exact RM|split].
- left;split;[exact(proj1 Reads)|].
pose proof Fe as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
- exact(funds_alive_operand 241 e ev rec bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl) M Fe (proj1 J) site x args p ls rt At Here Enter).
Qed.
End Qz41c6.

Module Qz41c7.
(* LightReadAnchor for any result of the dispatch, copied by a script. *)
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
Import Qzd Qzf Qz1e Qz136 Qzd81 Qz259 Qz208d Qz258 Qz4a1 Qz1d85 Qz7aa.
Import SourceSemantics.
Import Qz1f46 Qz15 Qz7ca Qz45e Qz1170 Qze13 Qzb Qz11a8 Qz26 Qz2ef Qz1e3 Qz1d0 Qz1d87 Qza0 Qzf2c Qz1cd0 Qz1e2 Qz1d90 Qz11ca Qz2ef3 Qz1f40 Qzdfe Qzfa2 Qze93 Qz483 Qz2ef4 Qz489 Qz200 Qz24e Qz30f Qz12c Qz2ef5. Import Qz418e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(function_body guestFn_ext_code_of).
Lemma light_read_anch_target_cut {ow} input ctxt s0 k lower(a u e o:S) ev rec mark body site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site f args ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(forall x p ls rt,reached(before_mark mark body)e site x ->Qz1d0.entry_call x f args p ls rt ->
code_read_seed(set_locals ls(dec_clock x))) ->
forall x p ls rt r z,reached(before_mark mark body)e site x ->rjbL o ev rec x ->
Qz1d0.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->rjbL o ev rec z /\gas_cell z ev 112=gas_cell x ev 112.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
destruct(cut_invocation_anchor_cut a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Site Rp)as Re.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Re)as Men.
pose proof(rjbL_data o x en ev rec eq_refl Ix)as Ien.
destruct(Seeds x p ls rt At Enter)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & target & Floor & Order & RM & Idx & Addr & Key).
destruct Enter as(vs & _ & Found & _).
assert(C:panSem.code x=guest_table)by exact(proj1 Men).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+ destruct(light_ext_code_target input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap (conj(proj1 Ien)(proj1(proj2 Ien))) RM Idx Order Addr Key Body)as((Bz & Pz) & Slot).
split;[|exact Slot].
exact(conj Bz(conj Pz(arenas_after input ctxt s0 k lower en z ec _ D U P Re ec_safe ec_complete Body Logic.I Lz(proj2(proj2 Ien))))).
+ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(no_dispatch_nonfee_error(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+ destruct(light_price_target input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap Ien RM Idx Order Addr Key Body)as(Q & Slot).
exact(conj Q Slot).
+ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(price_error_free en z ex C Body).
Qed.
Lemma light_read_anch_cut {ow} input ctxt s0 k lower(a u e o:S) ev rec mark body site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site f args ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(forall x p ls rt,reached(before_mark mark body)e site x ->Qz1d0.entry_call x f args p ls rt ->
code_read_seed(set_locals ls(dec_clock x))) ->
preserves_invocation(before_mark mark body)e(rjbL o ev rec)site f args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
exact(proj1(light_read_anch_target_cut input ctxt s0 k lower a u e o ev rec mark body site f args
D U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl)).
Qed.
End Qz41c7.

Module Qz41c8.
(* PaidHandlerRead for any result of the dispatch, copied by a script. *)
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2388 Qzfa9 Qzd77 Qzd Qzb Qzfa6 Qzfa2 Qz197 Qz248 Qz136 Qz11a8 Qz459 Qz509 Qz11ca Qz1e Qzfa4 Qzfa8 Qz11d3 Qz30f Qz1d0 Qzf Qz238a Qz2ef Qz1e3 Qz1dd Qz986 Qza0 Qza1 Qz1e2 Qzf81 Qzf85 Qz1cf4 Qz9b Qz7ca Qz45e Qze13 Qz15.
Import SourceSemantics Parameters.
Import extra.
Import Qzd81 Qz2ef5 Qz2ef6 Qz2ef7 Qz96 Qz30c Qz2092 Qz2093 Qz11e8 Qz157f Qz2ef9 Qz1f40 Qz489 Qz200 Qz209b Qz13e3 Qzaf Qzf1f Qz1ae9 Qz2da Qz95b Qz2efa Qz2f26 Qz2091 Qz2090 Qz208f Qz1f46 ReachKey Qzf9c Qz238c Qz226d Qz1cbe Qz490 Qz24e Qz2f27 Qz238b Qz2f42. Import Qz41c7.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma paid_handler_read_cut {ow} input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->opcode_decl op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
member_name setup_writers f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->calls_here site f args ->
preserves_invocation(before_mark funds_mark(function_body f0))e(rjbL e ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(handler_setup_writer f W Ne Nw)as Kind.
refine(light_read_anch_cut input ctxt s0 k lower a u e e ev rec funds_mark _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))).
}
refine(paid_handler_seed input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fe Floor Order J Cb (reached_trans _ _ _ _ _ _ Site Rd) At _ Kind Here Enter).
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End Qz41c8.

Module Qz41c9.
(* PaidSenderTransit for any result of the dispatch, copied by a script. *)
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2f05 Qz505 Qz21dd Qz2380 Qz226d Qz21e3 Qz27d6 Qz2e3 Qzd77 Qz1cbe Qzd Qz257 Qzf81 Qz157f Qz248 Qzf80 Qz37d Qz45e Qz200 Qz96 Qz136 Qz490 Qz11a8 Qz63c Qz2ef2 Qz1f46 Qz1e Qze13 Qz2ef Qz2f56 Qz2f53 Qz2f49 Qz23cc Qz2f2a Qz2f4c Qz2f4b Qz2f29 Qz2f4f Qz7ca Qz1dd Qz30f Qz1d0 Qza0 Qza1 Qz1e3 Qzf Qz15 Qz1e2 Qz9b.
Import SourceSemantics Parameters.
Import extra.
Import Qz2f57. Import Qz418e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Transit.
Context (o:S)(ev bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
End Transit.
Theorem sender_before_transit_cut {ow} input ctxt s0 k lower op (a u e z m:S) ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->frame_record ev ->w2n sponge_frontier<=w2n bs ->storage_key_order bs tx ->
message_setup_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->
reached(funds_setup op)e(after_paid_code op)z ->
lookup_indexes z bs pl rows n bo arr tx log builder msg fence first ->
scratch_below z rec ->w2n rec+104<=w2n ev ->reached(after_paid_code op)z(sender_expansion op)m ->
sender_transit z ev bs pl rows n bo arr tx log builder msg fence first m.
Proof.
intros D start U Saved Site Rd DRun Low Op M Fe Floor Order Pe At Iz (sp & Sp & Bound) Gap Rm.
pose proof(path_mapped _ _ _ _ M At)as Mz.
assert(Vz:FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(reached_keeps_key _ _ (proj1 active_writer_table) _ _ _ _ (proj1 M)(paid_keeps_active op Op)At)).
exact(proj1(proj1(proj2(proj2 Pe)))).
}
destruct(sender_route op Op)as(_ & Spine & _ & Check & _).
destruct(before_mark_state _ _ _ _ _ (Qz27d6.sequence_spine_path paid_expand_mark expansion_clear expansion_closed _
Spine z m _ (proj1 Mz) Rm eq_refl))as(t & Run & Same).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Initial:sender_transit z ev bs pl rows n bo arr tx log builder msg fence first z).
{ split;[exact(conj Vz Iz)|split;[split;[reflexivity|exact(fun a H=>eq_refl)]|intros owns Rt;exists owns;auto]].
}
assert(T:sender_transit z ev bs pl rows n bo arr tx log builder msg fence first t).
{ refine(transit_flow z ev bs pl rows n bo arr tx log builder msg fence first _ z t _ Fe Mz Initial Check _ Run).
intros q f args Allow Here x p ls rt rv y R J Enter Body.
destruct(proj1 J)as(V & I).
destruct(reached_cut_call paid_expand_mark _ _ _ _ _ _ _ _ At R Here)as(site & Rx & Call).
pose proof(path_mapped _ _ _ _ M Rx)as Mx.
unfold sender_allow in Allow;repeat rewrite orb_true_iff in Allow;destruct Allow as[[[Read|Charge]|State]|Alive].
- destruct Enter as(vs & _ & Look & _);rewrite(proj1 Mx)in Look.
pose proof(arithmetic_reader_sound 12 f Read vs p ls rt Look (set_locals ls(dec_clock x)) y _ (proj1 Mx) Body)as Data.
destruct(evaluate_invariants _ _ _ _ Body)as(Dy & _ & By & _).
exact(transit_data z ev bs pl rows n bo arr tx log builder msg fence first x y J Data Dy By).
- apply bool_decide_spec in Charge;exact(transit_charge z ev bs pl rows n bo arr tx log builder msg fence first x y f args p ls rt rv (or_introl Charge) Fe Mx J Enter Body).
- apply bool_decide_spec in State;exact(transit_charge z ev bs pl rows n bo arr tx log builder msg fence first x y f args p ls rt rv (or_intror State) Fe Mx J Enter Body).
- apply bool_decide_spec in Alive;subst f.
pose proof(funds_alive_operand op e ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe Pe site x args p ls rt Rx Call Enter)as Addr.
destruct(cut_invocation_anchor_cut a u e x y funds_mark _ site _ args p ls rt _ lower Rd DRun Low Rx Call Enter Body)as(Ty & Hit).
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(F:state_frame x=state_frame z).
{ destruct Op as[->| ->].
- destruct(reached_cut_call paid_expand_mark _ _ _ _ _ _ _ _ (reached_root (after_paid_code 241) z) R Here)as(w & Q & H).
apply(alive_path_frame _ paid_alive_path _ _ _ (proj1 Mz) Q).
destruct w;cbn[calls_here]in H;try contradiction;destruct H as[-> _];reflexivity.
- pose proof(excluded_reach _ _ alive_closed _ _ _ _ (proj1 M)cc_no_alive Rx)as No.
destruct site;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];discriminate No.
}
assert(Spx:FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp)).
{ change(FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp));rewrite(f_equal (@globals _ _)F:globals x=globals z);exact Sp.
}
pose proof Fe as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
assert(Offset:w2n(ev+n2w 240)%w=w2n ev+240)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct(alive_sender_effect input ctxt s0 k en y rv lower ev sp bs pl rows n bo arr tx log builder msg fence first D
(reached_trans _ _ _ _ _ _ Site Hit) U Saved Body Ty Floor (ev+n2w 240)%w Order
ltac:(change(w2n heap_limit)with scratchStart;lia) ltac:(change(dimword 64)with 18446744073709551616;lia) Addr
(lookup_indexes_frame x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl I) Spx L ltac:(lia))as(Iy & C & Reg).
refine(transit_step z ev bs pl rows n bo arr tx log builder msg fence first en y
(transit_frame z ev bs pl rows n bo arr tx log builder msg fence first x en eq_refl J) _ C Reg).
split;[rewrite(is_account_alive_frame_keys en y _ (proj1 Mx) Body _ (or_introl eq_refl));exact V|exact Iy].
}
apply(transit_data z ev bs pl rows n bo arr tx log builder msg fence first t m T (eq_sym Same)).
- rewrite Dom,(proj2(path_mapped _ _ _ _ Mz Rm)),(proj2 Mz);reflexivity.
- rewrite Byte;exact(Qz63c.reached_byte_order _ _ _ _ Rm).
Qed.
End Qz41c9.

Module Qz41ca.
(* PaidCodePass for any result of the dispatch, copied by a script. *)
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21dd Qz21df Qz2380 Qz226d Qz238b Qz21e3 Qz2388 Qz2272 Qz1cbe Qzf1f Qzd Qzf81 Qz157f Qz2f26 Qz248 Qz13e3 Qz11b3 Qz45e Qz200 Qz136 Qz11e8 Qz490 Qzfc5 Qz30c Qz11a8 Qz11d5 Qz459 Qz208d Qz2ef2 Qz2efa Qz2ef7 Qz1f40 Qz1f46 Qz1e Qz95b Qze13 Qz1abe Qz2ef Qz2f4a Qz2f53 Qz2f49 Qz2f4d Qz23cc Qz2f54 Qz2f42 Qz2f45 Qz2f2a Qz2f55 Qz2f4e Qz2f4b Qz2f4f Qz2f57 Qz7ca Qz1dd Qz30f Qz1d0 Qza0 Qza1 Qz1e3 Qzf Qz15 Qz11ad Qz1e2 Qz209b Qz1ae9 Qzaf.
Import SourceSemantics Parameters.
Import extra.
Import Qz2f58. Import Qz4199 Qz41c6 Qz41c8 Qz41c3 Qz41c9.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma paid_from_binding_cut {ow} input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args x:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->opcode_decl op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
placed_frame_buffer a ev ->reached(funds_setup op)e site x ->sender_site site=true ->calls_here site(strlit "get_account")args ->
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first /\
exists z,reached(funds_setup op)e(paid_tail op)z /\lower<=clock z /\
lookup_indexes z bs pl rows n bo arr tx log builder msg fence first /\
target_cells z x ev msg /\preserves_regions z x bs tx msg fence first.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Pb At Mk Here.
subst f0.
pose proof Lay as(Floor & Order & Ix & Handles).
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))).
}

assert(Tx:lower<=clock x).
{ destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
}
destruct(paid_code_success_pass input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site sender_site sender_clear
D U Saved Op M Fe Floor Order J Cb (reached_trans _ _ _ _ _ _ Site Rd) At Tx sender_closed (sender_code_path op Op) Mk
ltac:(rewrite(paid_code_shape op Op);reflexivity) ltac:(lia))as(z & Rz & Tail & Scratch & Iz & prior & Rp & Tp & Ip & Cp & Reg).
destruct(route_to_sound paid_expand_mark sender_site sender_clear sender_closed _ _ (proj1(sender_route op Op))
z x site (path_code _ _ (proj1 M) _ _ Rz) Tail Mk)as(m & Rm & Rest).
pose proof(sender_before_transit_cut input ctxt s0 k lower op a u e z m ev rec bs pl rows n bo arr tx log builder msg fence first D U Saved Site Rd DRun Low Op M Fe Floor Order (proj1 J) Rz Iz Scratch Gap Rm)as(Im & C1 & R1).
pose proof(reached_trans _ _ _ _ _ _ Rz Rm)as Am.
assert(Bank:rjbL e ev rec m).
{
refine(expansion_bank_at op e m e ev rec _ Op M Fe Gap _ _ Am eq_refl).
2:{ pose proof(f_equal (@memory_globals _) En:memory_globals e=memory_globals a)as E.
split;[exact(conj(executing_stack_data a e ev rec E Sx)(fun _ _=>eq_refl))|].
split;[exact(buffer_data_transfer a e ev E Pb)|exact(proj1(proj1 J))].
}
intros q f av W Ne Call.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(warm_inv_anch_cut input ctxt s0 k lower a u e e ev rec funds_mark _ q av D U Saved Site Rd DRun Low Fe Gap Call
(fun y b ls rt R Enter=>paid_warm_seeds_cut input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb q y av b ls rt R Call Enter)).
}
apply orb_true_iff in W as[W|Al].
- exact(paid_handler_read_cut input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first q f av
D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb W Ne Nw Call).
- apply bool_decide_spec in Al;subst f;destruct Op as[->| ->].
+ exact(paid_alive_writer_cut input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first q av
D U Saved Site Rd DRun Low eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb Call).
+ intros y b ls rt r t R;pose proof(excluded_reach _ _ alive_closed _ _ _ _ (proj1 M)cc_no_alive R)as No.
destruct q;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];discriminate No.
}
split.
- exact(sender_after_indexes op start e m x e ev rec bs pl rows n bo arr tx log builder msg fence first site (evaluate_decls_functions _ guestAst s0 D)
(reached_trans _ _ _ _ _ _ Site Rd) Op M Fe Gap Am Bank Im Rest Mk).
- exists prior;split;[exact Rp|split;[exact Tp|split;[exact Ip|]]].
pose proof(sender_after_outer op start e m x e ev rec bs pl rows n bo arr tx log builder msg fence first site (evaluate_decls_functions _ guestAst s0 D)
(reached_trans _ _ _ _ _ _ Site Rd) Op M Fe Gap Am Bank Im Rest Mk)as W.
destruct(outer_effect m x ev bs pl rows n bo arr tx log builder msg fence first (proj1(proj2 Im)) W)as(C2 & R2).
exact(conj(target_trans prior z x ev msg Cp (target_trans z m x ev msg C1 C2))
(regions_compose prior z x bs tx msg fence first Reg (regions_compose z m x bs tx msg fence first R1 R2))).
Qed.
End Qz41ca.

Module Qz41cb.
(* PaidPricePass for any result of the dispatch, copied by a script. *)
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21dd Qz238c Qz226d Qz238b Qz21e3 Qz2388 Qz238a Qz2272 Qz1cbe Qzf1f Qzd Qzf81 Qzb Qz157f Qzfa6 Qzfa2 Qz197 Qz2f26 Qz248 Qz13e3 Qz45e Qz200 Qz96 Qz136 Qz11e8 Qz490 Qzfc5 Qz30c Qz11a8 Qz459 Qz2efa Qz2ef7 Qz2ef6 Qz1f46 Qz11ca Qz1e Qz95b Qze13 Qz2ef Qz2f58 Qz2f53 Qz2f49 Qz2f28 Qz2f54 Qz2f51 Qz2f59 Qz7ca Qzfa4 Qzfa8 Qz1cf4 Qz30f Qz1d0 Qza0 Qza1 Qz1e3 Qzf Qz15 Qzf85 Qz1e2 Qz209b Qz1ae9 Qzaf Qz9b.
Import SourceSemantics Parameters.
Import extra.
Import Qz2f5a. Import Qz41ca.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma paid_from_price_cut {ow} input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args x:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->opcode_decl op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
placed_frame_buffer a ev ->reached(funds_setup op)e site x ->sender_site site=true ->calls_here site(strlit "get_account")args ->
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first /\
exists z,reached(funds_setup op)e(paid_price op)z /\lower<=clock z /\
lookup_indexes z bs pl rows n bo arr tx log builder msg fence first /\
target_cells z x ev msg /\preserves_regions z x bs tx msg fence first.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Pb At Mk Here.
subst f0.
pose proof Lay as(Floor & Order & Ix & Handles).
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))).
}

destruct(paid_from_binding_cut input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb Pb At Mk Here)
as(Result & mid & Path & Time & Im & Pass).
split;[exact Result|].
assert(Call:calls_here(paid_tail op)(strlit "ext_code_of")[Var Local(strlit "code_address")])by(rewrite(paid_code_shape op Op);split;reflexivity).
assert(Mark:price_leaf(paid_tail op)=true)by(rewrite(paid_code_shape op Op);reflexivity).
destruct(route_to_sound price_site price_leaf price_leaf_safe price_leaf_closed _ _ (proj1(paid_route op Op))
e mid _ (proj1 M) Path Mark)as(s & Price & Tail).
destruct(paid_price_reached op e s _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Price eq_refl)as((Live & Is & _) & Orig).
exists s;split;[exact Price|split;[pose proof(path_clock_bound _ _ _ _ Tail);lia|split;[exact Is|]]].
refine(pass_trans s mid x ev bs tx msg fence first _ Pass).
refine(paid_pricing_transit input ctxt s0 k lower op e s mid ev rec bs pl rows n bo arr tx log builder msg fence first _
D U Saved Op (path_mapped _ _ _ _ M Price) Fe Floor Order Live Is Orig Cb Price _ Tail Time Call ltac:(lia)).
intros l ty Enter.
destruct(reached_cut_call funds_mark _ _ _ _ _ _ (strlit "calculate_delegation_cost") [Var Local(masked_operand_name op)] Rd Price (conj eq_refl eq_refl))as(q & R & H).
exact(reached_trans _ _ _ _ _ _ Site (reached_child _ _ _ _ _ _ R(call_site_child s q _ _ _ l ty H Enter))).
Qed.
End Qz41cb.

Module Qz41cc.
(* PaidOperandPass for any result of the dispatch, copied by a script. *)
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1ff Qz238c Qz226d Qz2389 Qz2272 Qz2093 Qzf1f Qzd Qzf81 Qzb Qz2f26 Qz248 Qz13e3 Qz200 Qz136 Qz11e8 Qzd9f Qz490 Qzfc5 Qz11a8 Qz459 Qz2efa Qz1e Qz962 Qz11e9 Qz2091 Qz2f51 Qz2f52 Qz2f2a Qz2f5a Qz7ca Qz1cf4 Qz1e5 Qz30f Qz1d0 Qza0 Qza1 Qz1e3 Qzf Qz15 Qz1e8 Qzf85 Qz1e2 Qz209b Qz1ae9 Qzaf.
Import SourceSemantics Parameters.
Import Qz2f5b. Import Qz41cb.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section PriceReach.
Variables (m:panLang.prog 64->bool)(ax:funname->bool)(key:mlstring).
Hypothesis closed:forallb(excluded_entry m ax)(functions guestAst)=true.
End PriceReach.
Lemma paid_handler_pass_cut {ow} input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args x:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->opcode_decl op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
placed_frame_buffer a ev ->reached(funds_setup op)e site x ->sender_site site=true ->calls_here site(strlit "get_account")args ->
lookup_indexes x bs pl rows n bo arr tx log builder msg fence first /\
sender_pass a x ev bs tx msg fence first.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba Lay Links W1 W2 P Cb Pb At Mk Here.
subst f0.
pose proof Lay as(Floor & Order & Ix & Handles).
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))).
}

destruct(paid_from_price_cut input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U Saved Site Rd DRun Low Op eq_refl M En Fe Gap Sx Ba Lay Links W1 W2 Cb Pb At Mk Here)
as(Result & mid & Path & Time & Im & Pass).
split;[exact Result|].
apply(pass_trans a e x ev bs tx msg fence first (pass_frame a e ev bs tx msg fence first En)).
exact(pass_trans e mid x ev bs tx msg fence first
(paid_price_pass op e mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Path eq_refl) Pass).
Qed.
End Qz41cc.

Module Qz41cd.
(* ReceiptPaidScratch for any result of the dispatch, copied by a script. *)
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
Import extra.
Import alist.
Import Qz2f05 Qz505 Qzd Qzb Qze93 Qz200 Qz136 Qz1cce Qz24e Qz26 Qz483 Qz2f06 Qz1f41 Qz1f44 Qz1f40 Qz1f46 Qz1e Qz95b Qz2ef Qz2f00 Qz7ca Qz30f Qz1d0 Qz1e3 Qz1177 Qzd81 Qzf Qz1ac8 Qz1d85 Qz15 Qz1e2.
Import SourceSemantics.
Import Qz328e. Import Qz41c5 Qz418e Qz418f.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(function_body guestFn_ext_code_of).
Lemma alive_record_anch_cut {ow} input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "is_account_alive")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->Qz1d0.entry_call x(strlit "is_account_alive")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->
above_continuation(before_mark mark body)e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(alive_inv_anch_cut input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(cut_invocation_anchor_cut a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Kp & Ka).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix)))as(sp & Spen & SpLo & SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(alive_above_continuation input ctxt s0 k _ z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Site Rp) U P Body Lz Fe Gap RM key Kp Ka Spen SpLo SpRec
(qbb_data o x _ ev rec eq_refl (conj(proj1 Ix)(proj1(proj2 Ix))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite (proj1 Men:panSem.code x=guest_table) in Look.
exact(no_dispatch_nonfee_error(strlit "is_account_alive")ltac:(vm_compute;reflexivity) _ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
Lemma readable_record_anch_cut {ow} input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "get_account")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->Qz1d0.entry_call x(strlit "get_account")args p ls rt ->readable_rt(set_locals ls(dec_clock x))) ->
above_continuation(before_mark mark body)e o ev rec site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(readable_inv_anch_cut input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(cut_invocation_anchor_cut a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Kp & Ka).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix)))as(sp & Spen & SpLo & SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- intros addr A.
exact(readable_account_high input ctxt s0 k _ z rv addr sp lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Site Rp) RM key Kp Ka Spen ltac:(lia) ltac:(lia) U P Body Lz).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite (proj1 Men:panSem.code x=guest_table) in Look.
exact(no_dispatch_nonfee_error(strlit "get_account")ltac:(vm_compute;reflexivity) _ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
End Qz41cd.

Module Qz41ce.
(* ReceiptReadScratch for any result of the dispatch, copied by a script. *)
Import Qz483.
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
Import Qzd Qzfa2 Qze93 Qz2f0e Qz200 Qz136 Qz24e Qz26 Qz2ef4 Qz2ef5 Qz1f40 Qz1f46 Qz1e Qz2ef Qz7ca Qz2f0f Qz30f Qz1d0 Qz1e3 Qzf Qz15 Qz1e2.
Import SourceSemantics.
Import Qz30d0. Import Qz41c7 Qz418e.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(function_body guestFn_ext_code_of).
Lemma read_record_anch_cut {ow} input ctxt s0 k lower(a u e o:S) ev rec mark body site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site f args ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(forall x p ls rt,reached(before_mark mark body)e site x ->Qz1d0.entry_call x f args p ls rt ->
code_read_seed(set_locals ls(dec_clock x))) ->
forall x p ls rt r z,reached(before_mark mark body)e site x ->rjbL o ev rec x ->
Qz1d0.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
finish_or_error r ->rjbL o ev rec z /\forall q,w2n rec<=w2n q ->memory z q=memory x q.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(light_read_anch_cut input ctxt s0 k lower a u e o ev rec mark body site f args D U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl)|].
destruct(cut_invocation_anchor_cut a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Qz1e3.reached_trans _ _ _ _ _ _ Site Rp)as Re.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Re)as Men.
pose proof(rjbL_data o x en ev rec eq_refl Ix)as Ien.
destruct(Seeds x p ls rt At Enter)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & target & Floor & Order & RM & Idx & Addr & Key).
destruct Enter as(vs & _ & Found & _).
assert(C:panSem.code x=guest_table)by exact(proj1 Men).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+ exact(ext_read_above_record input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap (conj(proj1 Ien)(proj1(proj2 Ien))) RM Idx Order Addr Key Body).
+ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(no_dispatch_nonfee_error(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+ exact(price_above_record input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap Ien RM Idx Order Addr Key Body).
+ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(price_error_free en z ex C Body).
Qed.
End Qz41ce.

Module Qz41cf.
(* ReceiptPaidRecord for any result of the dispatch, copied by a script. *)
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2380 Qz226d Qz2448 Qz2272 Qz1cbe Qzf1f Qzd Qzf81 Qz157f Qz2f26 Qz13e3 Qz200 Qz96 Qz136 Qz2da Qz11e8 Qz24e Qzd9f Qz490 Qzfc5 Qz208d Qz2ef2 Qz2efa Qz1f46 Qz1e Qz95b Qz986 Qz2f49 Qz2f27 Qz2f42 Qz2f45 Qz2f47 Qz2f5b Qz2f2e Qz7ca Qz1dd Qz30f Qz1d0 Qza0 Qza1 Qz328e Qz30d0 Qz30d1 Qz1e3 Qzd81 Qzf Qz15 Qz209b Qz1ae9 Qzaf Qz9b.
Import SourceSemantics Parameters.
Import extra.
Import Qz328f. Import Qz4199 Qz41c2 Qz41c3 Qz41c4 Qz41cc Qz41cd Qz41ce.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma paid_alive_record_cut {ow} (o:S) input ctxt s0 k lower (a u e:S) f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
opcode_decl 241=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w 241)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup 241)e P ->
calls_here site(strlit "is_account_alive")args ->
above_continuation(before_mark funds_mark(function_body f0))e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb Here.
subst f0.
refine(alive_record_anch_cut input ctxt s0 k lower a u e o ev rec funds_mark _ site args D U Saved Site Rd DRun Low Fe Gap Here _).
intros x p ls rt At Enter.
assert(Mk:alive_call site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity.
}
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))).
}

assert(Tx:lower<=clock x).
{ destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
}
destruct(paid_code_success input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call alive_clear
D U Saved (or_introl eq_refl) M Fe Floor Order J Cb (reached_trans _ _ _ _ _ _ Site Rd) At Tx alive_closed alive_code_path Mk eq_refl)
as(z & Rz & Tail & Iz).
pose proof(alive_path_frame _ paid_alive_path _ _ _ (path_code _ _ (proj1 M) _ _ Rz) Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(lookup_indexes_frame z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as(RM & _ & Reads).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,(ev+n2w 240)%w.
split;[exact RM|split].
- left;split;[exact(proj1 Reads)|].
pose proof Fe as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
- exact(funds_alive_operand 241 e ev rec bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl) M Fe (proj1 J) site x args p ls rt At Here Enter).
Qed.
Lemma paid_handler_record_cut {ow} (o:S) input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->opcode_decl op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
member_name setup_writers f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->calls_here site f args ->
above_continuation(before_mark funds_mark(function_body f0))e o ev rec site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(handler_setup_writer f W Ne Nw)as Kind.
refine(read_record_anch_cut input ctxt s0 k lower a u e o ev rec funds_mark _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))).
}
refine(paid_handler_seed input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fe Floor Order J Cb (reached_trans _ _ _ _ _ _ Site Rd) At _ Kind Here Enter).
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
Lemma paid_record_writers_cut {ow} (o:S) input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
(member_name setup_writers f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->calls_here site f args ->
above_continuation(funds_setup op)e o ev rec site f args.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here.
pose proof(paid_dispatch_read_cut input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ assert(Seeds:forall x p ls rt,reached(funds_setup op)e site x ->
Qz1d0.entry_call x(strlit "warm_address")args p ls rt ->warm_seeds rec(set_locals ls(dec_clock x))).
{ intros x p ls rt At Enter.
exact(paid_warm_seeds_cut input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site x args p ls rt At Here Enter).
}
intros x p ls rt r z At Ix Enter Run Fl;split.
- exact(warm_inv_anch_cut input ctxt s0 k lower a u e o ev rec funds_mark _ site args D U P Site Rl Body Low Fr Gap Here Seeds
x p ls rt r z At Ix Enter Run Fl).
- exact(warm_inv_record _ e o ev rec site args Me Fr Gap Here Seeds
x p ls rt r z At (conj(proj1 Ix)(proj1(proj2 Ix))) Enter Run Fl).
}
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(readable_record_anch_cut input ctxt s0 k lower a u e o ev rec funds_mark _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>match Bool.bool_dec (sender_site site) true with
|left Yes=>
let Facts:=paid_handler_pass_cut input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
sender_readable_runtime op e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold active_child;rewrite(f_equal (@globals _ _) Fe:globals e=globals a);exact(proj1(proj1 Ex))) R Yes Here En (proj1 Facts)
(ltac:(destruct(proj2 Facts)as(Keep & Reg);
exact(runtime_readable_sender op a e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)
(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first a z addr Reg Key))))
|right No=>readable_rt_old _ (paid_nested_seed_cut input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here (proj1(Bool.not_true_iff_false _)No) z p ls rt R En)
end)).
}

destruct Wm as[Wm|[Ga|[Op1 Al]]].
- exact(paid_handler_record_cut o input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
- contradiction.
- subst op f.
exact(paid_alive_record_cut o input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.
End Qz41cf.

Module Qz41d0.
(* ReceiptPaidBundleReads for any result of the dispatch, copied by a script. *)
Import Qz3169.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz21dd Qz2380 Qz226d Qz2448 Qz1a70 Qz2272 Qzd77 Qz1cbe Qzf1f Qz12c Qzd Qz157f Qz248 Qz1b30 Qz45e Qz200 Qz96 Qz2da Qz11e8 Qz36a Qz24e Qz490 Qzfc5 Qzd6c Qz483 Qz2efa Qz2ef7 Qz1f40 Qz1e Qz95b Qz986 Qz13b8 Qz2ef Qz2f27 Qz2f42 Qz2f4f Qz7ca Qz30f Qz1d0 Qza0 Qza1 Qz3298 Qz3297 Qz32ae Qz328f Qz3296 Qz1e3 Qzd81 Qzf Qz15 Qz1a0 Qz209b Qz1ae9 Qzaf Qz9b Qz31cd Qza12.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Qz32af. Import Qz41c2 Qz41cf.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.


End TrackCache.
End Qz41d0.

Module Qz41d1.
(* ReceiptPaidBundleAccounts for any result of the dispatch, copied by a script. *)
Import Qz3169.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz226d Qz23a3 Qz1f60 Qz2448 Qz1a70 Qz2272 Qzd77 Qz1cbe Qzf1f Qzd Qz13e3 Qz1b30 Qz200 Qz36a Qz24e Qzd9f Qz490 Qzfc5 Qzd6c Qz483 Qz2efa Qz1f40 Qz1d1 Qz1e Qz95b Qz13b8 Qz7ca Qz1928 Qz30f Qz1d0 Qz130e Qza0 Qza1 Qz329b Qz32af Qz32b2 Qz3296 Qzd81 Qzf Qz15 Qza01 Qz982 Qz1a0 Qz1ae9 Qzaf Qz9b Qz31cd Qza12.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Qz32b3. Import Qz41d0.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.


End TrackCache.
End Qz41d1.

Module Qz41d2.
(* ReceiptPaidBundleAlive for any result of the dispatch, copied by a script. *)
Import Qz3169.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2380 Qz226d Qz1a70 Qzd77 Qz1cbe Qzf1f Qzd Qzf81 Qz157f Qze93 Qz2f26 Qz13e3 Qz200 Qz96 Qz136 Qz11e8 Qz490 Qzd6c Qz483 Qz2ef2 Qz2efa Qz1f46 Qz1e Qz95b Qz2ef Qz2f49 Qz7ca Qz1dd Qz30f Qz1d0 Qz130e Qza0 Qza1 Qz3283 Qz326d Qz1e3 Qzf Qz15 Qz1e2 Qz209b Qz1ae9 Qzaf Qz9b Qz31ce Qz31cd Qza12.
Import SourceSemantics Parameters.
Import extra.
Import Qz32b4. Import Qz418e.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma paid_bundle_alive_cut {ow} input ctxt s0 k lower (a u e:S) f0 ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
opcode_decl 241=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w 241)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup 241)e P ->
calls_here site(strlit "is_account_alive")args ->
forall x p ls rt res fin,reached(funds_setup 241)e site x ->
Qz1d0.entry_call x(strlit "is_account_alive")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->finish_or_error res ->
pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
preserves_reservations x fin bs tx msg fence first /\
pinned_bundle cacheTag fin bs pl rows n bo arr tx log buf msg fence first ws kb X /\ account_snapshot x fin bs tx.
Proof.
intros D start builder Work Before After U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Enter Run Fl Seed.
destruct(cut_invocation_anchor_cut a u e x fin funds_mark _ site _ args p ls rt res lower Rd DRun Low At Here Enter Run)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Mk:alive_call site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity.
}
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))).
}

assert(Tx:lower<=clock x).
{ destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
}
destruct(paid_code_success input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call alive_clear
D U Saved (or_introl eq_refl) M Fe Floor Order J Cb (reached_trans _ _ _ _ _ _ Site Rd) At Tx alive_closed alive_code_path Mk eq_refl)
as(z & Rz & Tail & Iz).
pose proof(alive_path_frame _ paid_alive_path _ _ _ (path_code _ _ (proj1 M) _ _ Rz) Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(lookup_indexes_frame z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as Ien.
pose proof(funds_alive_operand 241 e ev rec bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl) M Fe (proj1 J) site x args p ls rt At Here Enter)as Arg.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct res as[[| | | |rv|tag ex|evt]|];try contradiction.
- assert(Range:w2n heap_limit<=w2n(ev+n2w 240)%w /\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fe as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
destruct(pinned_frame cacheTag x inner bs pl rows n bo arr tx log buf msg fence first ws kb X Before After eq_refl Seed)
as(RT & item & address & items & Place & Gap0 & Loc & High & Rows & Sep).
assert(Keep:preserves_reservations inner fin bs tx msg fence first).
{ intros own R;exact(proj1(receipt_alive_packet X input ctxt s0 k inner fin rv lower bs pl rows n bo arr tx log builder msg fence first _
D (reached_trans _ _ _ _ _ _ Site Rp) U Saved Lz Floor Ien Arg Range Run own R)).
}
destruct(alive_rows_placed input ctxt s0 k a inner fin e rv lower kb bs pl rows n bo arr tx log buf address msg fence first (pin_floor tx cacheTag) _ ws item items
D Site Rp U Saved Lz Floor Before After Work Ien Arg Range (conj Rows Place) Run)as((Next & Post) & Snap).
split;[exact(preserve_reservations_trans x inner fin _ _ _ _ _ (preserve_reservations_frame x inner _ _ _ _ _ eq_refl) Keep)|].
split;[|exact(account_snapshot_trans x inner fin bs tx
(account_snapshot_frame x x inner bs tx eq_refl(account_snapshot_start x bs tx)) Snap)].
split;[exact(Keep X RT)|].
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj High(conj Next Sep))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.
End TrackCache.
End Qz41d2.

Module Qz41d3.
(* ReceiptPaidBundleSender for any result of the dispatch, copied by a script. *)
Import Qz31df Qz3169.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz1cd0 Qz22cc Qz226d Qz2276 Qz2448 Qz1a70 Qz2272 Qzd77 Qz1cbe Qzf1f Qzd Qze93 Qz13e3 Qz200 Qz136 Qzd9f Qz490 Qzfc5 Qz26 Qzd6c Qz11a8 Qz483 Qz2efa Qz1f46 Qz1e Qz1abf Qz1abb Qz2ef Qz2f27 Qz2f5b Qz2f2e Qz7ca Qz30f Qz1d0 Qz130e Qza0 Qz31e6 Qz31d8 Qz3284 Qz205c Qz1e3 Qzd81 Qzf Qz15 Qz1e2 Qz1ae9 Qzaf Qz31cd Qza12.
Import SourceSemantics Parameters.
Import extra.
Import Qz32b5. Import Qz418e Qz41c2 Qz41cc.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma paid_bundle_sender_cut {ow} input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
sender_site site=true ->calls_here site(strlit "get_account")args ->
forall x p ls rt r z,reached(funds_setup op)e site x ->
Qz1d0.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
preserves_reservations x z bs tx msg fence first /\
pinned_bundle cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X /\ account_snapshot x z bs tx.
Proof.
intros D start builder Work Before After U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl Seed.
pose proof(paid_dispatch_read_cut input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(paid_handler_pass_cut input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix & Keep & Reg).
destruct(cut_invocation_anchor_cut a u e x z funds_mark _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz & Rp).
assert(Ev:active_child e ev)by(unfold active_child;rewrite(f_equal (@globals _ _) Fe:globals e=globals a);exact(proj1(proj1 Ex))).
destruct(sender_lookup_address op e x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr Ev At Yes Here En Ix (runtime_readable_sender op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first a x addr Reg Key)))as(key & Key & Arg).
assert(Res:preserves_reservations x z bs tx msg fence first).
{ intros own R;exact(proj1(receipt_lookup_packet X input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r key
D U P (reached_trans _ _ _ _ _ _ Site Rp) Lz (path_mapped _ _ _ _ Me At) En Run Fl (proj1 Lay) Ix
(or_introl(readable_key_reads bs tx msg fence first x key Key (proj2(proj2 Ix)))) Arg own R)).
}
split;[exact Res|].
pose proof(path_mapped _ _ _ _ Me At)as Mx.
destruct Seed as(RT & item & address & items & Place & Gap0 & Loc & High & Rows & Sep).
destruct En as(vs & _ & Found & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(lookup_indexes_data x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
destruct(destruction_same bs pl rows n bo arr tx log buf address msg fence first (pin_floor tx cacheTag) kb ws item items Before After x en eq_refl (conj Rows Place))as(Old & Cache).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(Mode:account_key_phase true en tx key /\ account_block_key en bs key \/
table_resident_key_at en tx 8 20 key /\table_resident_key_at en bs 72 20 key).
{ destruct Key as[SeparateKey|New].
- assert(Mode:lookup_key en bs tx key).
{ destruct SeparateKey as[KeyLow|Hi];[exact(paid_low_key en bs pl rows n bo arr tx log builder msg fence first key Ien KeyLow)|now left].
}
left;exact(key_facts_of_lookup en bs tx key (proj2(proj2 Ien)) Mode).
- right;exact(created_key_reads en bs tx msg fence first key
(created_key_keep x en _ _ _ _ _ _ (preserve_reservations_frame x en _ _ _ _ _ eq_refl) New)(proj2(proj2 Ien))).
}
destruct(dispatch_getter_rows_placed input ctxt s0 k lower a en z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first (pin_floor tx cacheTag) items key rv ws item kb
D M0 Site Rp U P (conj Cache Old) Before After (proj1 Lay) Work Mode Arg Run Lz)as(Post & Next).
split;[split;[exact(Res X RT)|]|].
2:{ exact(account_snapshot_trans x en z bs tx (account_snapshot_frame x x en bs tx eq_refl(account_snapshot_start x bs tx))
(get_account_snapshot_mode input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Site Rp) U P Run Lz (proj1 Lay) (proj1 Ien) key Mode Arg)).
}
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj High(conj Next Sep))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(no_dispatch_nonfee_error(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex (proj1 Mx) Run).
Qed.
End TrackCache.
End Qz41d3.

Module Qz41d4.
(* ReceiptPaidBundleToLaunch for any result of the dispatch, copied by a script. *)
Import Qz3169.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz23a3 Qz1f60 Qz2448 Qzd77 Qz1cbe Qzf1f Qzd Qz13e3 Qz1b30 Qz200 Qz36a Qz24e Qzd9f Qz490 Qzfc5 Qzd6c Qz483 Qz2efa Qz1f40 Qz1d1 Qz1e Qz13b8 Qz2ef Qz2f27 Qz7ca Qz1928 Qz1d0 Qz130e Qza0 Qza1 Qz32b3 Qz32b4 Qz32b5 Qz3296 Qzd81 Qzf Qz15 Qza01 Qz982 Qz1a0 Qz1ae9 Qzaf Qz9b Qz31cd Qza12.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Qz32b6. Import Qz41c2 Qz41d1 Qz41d2 Qz41d3.
Open Scope N_scope.
Section TrackCache.
Context (cacheTag:storage_pin).
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.


End TrackCache.
End Qz41d4.

Module Qz41d5.
(* AliveRoom for any result of the dispatch, copied by a script. *)
Import Classical.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import asm.

Import SourceAllocation.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import Qz2f05 Qz505 Qzd Qzb Qze93 Qz200 Qz136 Qz1cce Qz24e Qz26 Qz2f06 Qz1f41 Qz1f44 Qz1f46 Qz1e Qz95b Qzfa Qz2ef Qz7ca Qz2f0f Qz30f Qz1d0 Qz489 Qz980 Qz1e3 Qz1177 Qzd81 Qzf Qz1ac8 Qz1d85 Qz15 Qz1e2 Qz2fd0 Qz2fd1. Import Qz41c5 Qz418e.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate dispatcher.
Lemma alive_above_anch_cut {ow} input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory) ev rec mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a body e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
frame_record ev ->w2n rec+104<=w2n ev ->calls_here site(strlit "is_account_alive")args ->
(forall x p ls rt,reached(before_mark mark body)e site x ->Qz1d0.entry_call x(strlit "is_account_alive")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->
above_launch(before_mark mark body)e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(alive_inv_anch_cut input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(cut_invocation_anchor_cut a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Kp & Ka).
destruct(executing_scratch_ptr x ev rec(proj1(proj1 Ix)))as(sp & Spen & SpLo & SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(is_account_alive_above input ctxt s0 k _ z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Site Rp) U P Body Lz Fe Gap RM key Kp Ka Spen SpLo SpRec
(qbb_data o x _ ev rec eq_refl (conj(proj1 Ix)(proj1(proj2 Ix))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite (proj1 Men:panSem.code x=guest_table) in Look.
exact(no_dispatch_nonfee_error(strlit "is_account_alive")ltac:(vm_compute;reflexivity) _ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
End Qz41d5.

Module Qz41d6.
(* PaidHandlerRoom for any result of the dispatch, copied by a script. *)
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz2fd1 Qz2380 Qz226d Qz1cbe Qzf1f Qzd Qzf81 Qz157f Qz2f26 Qz13e3 Qz200 Qz96 Qz136 Qz2da Qz11e8 Qz24e Qz490 Qz2ef2 Qz2efa Qz1e Qz95b Qz986 Qz2f49 Qz2f42 Qz7ca Qz2f0f Qz1dd Qz30f Qz1d0 Qz489 Qza0 Qza1 Qz2fcd Qz1e3 Qzf Qz15 Qz209b Qz1ae9 Qzaf Qz9b Qz2ef5 Qz1f40 Qz12c Qz2fd0.
Import SourceSemantics Parameters.
Import extra.
Import Qz2fd2. Import Qz41d5 Qz41c7.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma paid_alive_above_cut {ow} (o:S) input ctxt s0 k lower (a u e:S) f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
opcode_decl 241=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w 241)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup 241)e P ->
calls_here site(strlit "is_account_alive")args ->
above_launch(before_mark funds_mark(function_body f0))e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb Here.
subst f0.
refine(alive_above_anch_cut input ctxt s0 k lower a u e o ev rec funds_mark _ site args D U Saved Site Rd DRun Low Fe Gap Here _).
intros x p ls rt At Enter.
assert(Mk:alive_call site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity.
}
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))).
}

assert(Tx:lower<=clock x).
{ destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
}
destruct(paid_code_success input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call alive_clear
D U Saved (or_introl eq_refl) M Fe Floor Order J Cb (reached_trans _ _ _ _ _ _ Site Rd) At Tx alive_closed alive_code_path Mk eq_refl)
as(z & Rz & Tail & Iz).
pose proof(alive_path_frame _ paid_alive_path _ _ _ (path_code _ _ (proj1 M) _ _ Rz) Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(lookup_indexes_frame z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as(RM & _ & Reads).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,(ev+n2w 240)%w.
split;[exact RM|split].
- left;split;[exact(proj1 Reads)|].
pose proof Fe as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
- exact(funds_alive_operand 241 e ev rec bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl) M Fe (proj1 J) site x args p ls rt At Here Enter).
Qed.
Lemma paid_handler_target_cut {ow} (o:S) input ctxt s0 k lower (a u e:S) f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->opcode_decl op=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup op)e P ->
member_name setup_writers f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->calls_here site f args ->
preserves_invocation(before_mark funds_mark(function_body f0))e(launch_target o ev rec)site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(handler_setup_writer f W Ne Nw)as Kind.
intros x0 p0 ls0 rt0 r0 z0 At0 (Ix0 & Slot) Enter0 Body Fl.
assert(Result:rjbL o ev rec z0 /\gas_cell z0 ev 112=gas_cell x0 ev 112).
2:{ exact(conj(proj1 Result)(eq_trans(proj2 Result)Slot)).
}
refine(light_read_anch_target_cut input ctxt s0 k lower a u e o ev rec funds_mark _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _ x0 p0 ls0 rt0 r0 z0 At0 Ix0 Enter0 Body Fl).
intros x p ls rt At Enter.
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))).
}
refine(paid_handler_seed input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fe Floor Order J Cb (reached_trans _ _ _ _ _ _ Site Rd) At _ Kind Here Enter).
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End Qz41d6.

Module Qz41d7.
(* ReceiptPaidWriters for any result of the dispatch, copied by a script. *)
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz226d Qz2448 Qz2272 Qz1cbe Qzf1f Qz12c Qzd Qz13e3 Qz200 Qz136 Qz2da Qzd9f Qz490 Qzfc5 Qz487 Qz2efa Qz2ef5 Qz1f40 Qz1e Qz986 Qz2f27 Qz2fd2 Qz2f45 Qz2f47 Qz2f5b Qz2fd3 Qz2f2e Qz7ca Qz30f Qz1d0 Qz489 Qza0 Qza1 Qz2fd0 Qz300f Qz1e3 Qzd81 Qzf Qz15 Qz11ad Qz1ae9 Qzaf.
Import SourceSemantics Parameters.
Import extra.
Import Qz2fe4 Qz3010. Import Qz41c2 Qz41c8 Qz41d6 Qz41c3 Qz41c4 Qz41cc Qz419a.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma paid_target_writers_cut {ow} (o:S) base off input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
(member_name setup_writers f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->calls_here site f args ->
((base=ev /\off=112) \/(o=e /\funds_word e op ev rec base off site f args)) ->
preserves_invocation(funds_setup op)e(launch_cell o ev rec base off)site f args.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here Mode.
pose proof(paid_dispatch_read_cut input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ apply above_funds;[exact Fr|exact Mode|].
exact(warm_above_anch_cut input ctxt s0 k lower a u e o ev rec funds_mark _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>paid_warm_seeds_cut input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)).
}
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ apply above_funds;[exact Fr|exact Mode|].
exact(readable_above_anch_cut input ctxt s0 k lower a u e o ev rec funds_mark _ site args D U P Site Rl Body Low Fr Gap Here
(fun z p ls rt R En=>match Bool.bool_dec (sender_site site) true with
|left Yes=>
let Facts:=paid_handler_pass_cut input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args z
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in
sender_readable_runtime op e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr ltac:(unfold active_child;rewrite(f_equal (@globals _ _) Fe:globals e=globals a);exact(proj1(proj1 Ex))) R Yes Here En (proj1 Facts)
(ltac:(destruct(proj2 Facts)as(Keep & Reg);
exact(runtime_readable_sender op a e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)
(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first a z addr Reg Key))))
|right No=>readable_rt_old _ (paid_nested_seed_cut input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here (proj1(Bool.not_true_iff_false _)No) z p ls rt R En)
end)).
}

destruct Wm as[Wm|[Ga|[Op1 Al]]].
- destruct Mode as[(-> & ->)|(-> & WordKeep)].
+ exact(paid_handler_target_cut o input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
+ intros x p ls rt r z At (Ix & Slot) Enter Run Fl.
exact(conj(paid_handler_read_cut input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here x p ls rt r z At Ix Enter Run Fl)
(eq_trans(WordKeep x p ls rt r z At Ix Enter Run Fl)Slot)).
- contradiction.
- subst op f;apply above_funds;[exact Fr|exact Mode|].
exact(paid_alive_above_cut o input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.
Lemma paid_setup_at_cut {ow} base off input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log builder msg fence first pre r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
evaluate(funds_setup op,e)=(r,pre) ->launch_flow r ->
launch_location ev base off ->
(forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive") ->
f<>strlit "extend_memory" ->calls_here site f args ->
(base=ev /\off=112) \/funds_word e op ev rec base off site f args) ->
rjbL e ev rec pre /\gas_cell pre base off=gas_cell a base off.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow Loc Words.
assert(Data:memory_globals e=memory_globals a)by exact(f_equal (@memory_globals HostMemory.HostMemory)Fe).
pose proof(executing_stack_data a e ev rec Data Ex)as Se.
pose proof(buffer_data_transfer a e ev Data Pb)as Be.
assert(Ae:guest_arenas e)by(unfold guest_arenas,arena_pointers in *;rewrite(f_equal snd Data:globals e=globals a);exact Arena).
assert(Ie:launch_cell e ev rec base off e)by exact(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))eq_refl).
assert(Slot:gas_cell e base off=gas_cell a base off)by(unfold gas_cell;now rewrite(f_equal fst Data:memory e=memory a)).
rewrite <-Slot;unfold launch_cell in Ie;change(launch_cell e ev rec base off pre).
refine(paid_prefix_target_at base off start e pre e op ev rec r Op(evaluate_decls_functions _ guestAst s0 D)(reached_trans _ _ _ _ _ _ Site Rl)Me Fr Gap Loc _ Ie Run Flow).
intros site f args W Ne H.
refine(paid_target_writers_cut e base off input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ W Ne H _).
destruct(Words site f args W Ne H)as[A|B];[left;exact A|right;exact(conj eq_refl B)].
Qed.
Lemma paid_setup_pointer_cut {ow} input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log builder msg fence first pre r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
evaluate(funds_setup op,e)=(r,pre) ->launch_flow r ->
rjbL e ev rec pre /\gas_cell pre ev 112=gas_cell a ev 112.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow.
exact(paid_setup_at_cut ev 112 input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre r
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Run Flow
(or_introl(conj eq_refl eq_refl))(fun _ _ _ _ _ _=>or_introl(conj eq_refl eq_refl))).
Qed.
End Qz41d7.

Module Qz41d8.
(* PaidSenderResult for any result of the dispatch, copied by a script. *)
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz226d Qz2448 Qz1cbe Qzf1f Qzd Qz45f Qz13e3 Qz200 Qz136 Qzd9f Qz490 Qzfc5 Qz26 Qz11a8 Qz2ef2 Qz2efa Qz1f46 Qz1e Qz2ef Qz2f27 Qz2f51 Qz300c Qz2f5b Qz2f52 Qz2f2e Qz300d Qz300e Qz7ca Qz1d0 Qza0 Qz3010 Qz1e3 Qzd81 Qzf Qz15 Qz1ae9 Qzaf.
Import SourceSemantics Parameters.
Import extra.
Import Qz3011. Import Qz418e Qz41c2 Qz41cc Qz41d7.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma paid_sender_result_cut {ow} input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log builder msg fence first pre:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
evaluate(funds_setup op,e)=(None,pre) ->
sender_pass a pre ev bs tx msg fence first /\
lookup_indexes pre bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log).
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Prefix.
destruct(paid_sender_exit op e pre Op Me Prefix)as(site & x & args & ls & rt & rv & z & At & Yes & Here & En & Run & Data & Dom & Byte & _).
pose proof(paid_dispatch_read_cut input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(paid_handler_pass_cut input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix & Keep & Reg).
destruct(cut_invocation_anchor_cut a u e x z funds_mark _ site _ args _ ls rt _ lower Rl Body Low At Here En Run)as(Lz & Rp).
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Hit.
assert(Ev:active_child e ev)by(unfold active_child;rewrite(f_equal (@globals _ _) Fe:globals e=globals a);exact(proj1(proj1 Ex))).
destruct(sender_lookup_address op e x ev bs pl rows n bo arr tx log builder msg fence first site args _ ls rt
Op Me Fr Ev At Yes Here En Ix
(runtime_readable_sender op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first a x addr Reg Key)))
as(addr & Key & Arg).
set(c:=set_locals ls(dec_clock x))in *.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(paid_lookup_arenas start c lower M (declaration_base _ _ _ D) U P Hit
(N.le_trans _ _ _ Lz(evaluate_clock _ _ _ _ Run)))as Ac.
destruct(paid_setup_pointer_cut input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre None
D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Prefix Logic.I)as(((Stack & _) & _) & _).
destruct(paid_lookup_cursor c z pre ev rec rv (path_mapped _ _ _ _ M Hit) Ac Run Data Stack Gap)as(sp & Sp & Cap).
pose proof(pass_frame x c ev bs tx msg fence first eq_refl)as Enter.
pose proof(readable_key_regions bs tx msg fence first x c addr(proj2 Enter) Key)as Kc.
destruct(paid_sender_lookup input ctxt s0 k lower c z ev bs pl rows n bo arr tx log builder msg fence first addr rv sp
D Hit U P Run Lz Fr Sp Cap (proj1 Lay) Arg Kc (lookup_indexes_frame x c _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix) (proj1(proj2 Lay)))as(Pass & Tz).
split.
- exact(pass_trans a x pre ev bs tx msg fence first (conj Keep Reg)
(pass_trans x c pre ev bs tx msg fence first Enter
(pass_trans c z pre ev bs tx msg fence first Pass (data_pass z pre ev bs tx msg fence first Data Dom Byte)))).
- split;[exact(lookup_indexes_data z pre _ _ _ _ _ _ _ _ _ _ _ _ Tz Data Dom Byte)|].
rewrite(paid_setup_journal op e pre Op Me Prefix),(f_equal (@globals _ _) Fe:globals e=globals a);exact Log.
Qed.
End Qz41d8.

Module Qz41d9.
(* ReceiptSenderTables for any result of the dispatch, copied by a script. *)
Import Qz1197 Qz11a8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz226d Qz2448 Qzf1f Qzd Qz13e3 Qz200 Qz136 Qz490 Qzfc5 Qz26 Qz2efa Qz1e Qz2ef Qz2f2e Qz3011 Qz7ca Qz1d0 Qza0 Qz244d Qz1e3 Qzd81 Qzf Qz15 Qz1ae9 Qzaf.
Import SourceSemantics Parameters.
Import extra.
Import Qz3012. Import Qz41d8.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma receipt_sender_tables_cut {ow} input ctxt s0 k lower (a u:S) op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame(dispatch_entry a(n2w op)) ->
forall pre,evaluate(funds_setup op,h)=(None,pre) ->lower<=clock pre ->
exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,
indexed_transfer_tables pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->
forall h,reached frame_dispatch_call a(function_body(opcode_decl op))h ->
state_frame h=state_frame(dispatch_entry a(n2w op)) ->
forall pre,evaluate(funds_setup op,h)=(None,pre) ->lower<=clock pre ->
indexed_transfer_tables pre bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\readable_current_key h pre ev bs tx msg fence first.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(paid_sender_result_cut input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre
D U P Site Rl Body Low Op (path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Rl))
Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Prefix)
as((Cells & Reg) & (R & _ & Reads) & Journal).
destruct(Fields e Rl Fe pre Prefix Time)as(b & p & r & n' & bo' & ar & tx' & lg & tag & m & f & j & R' & _ & Order & Linked).
assert(Tables:indexed_transfer_tables pre bs pl rows n bo arr tx log builder msg fence first).
{ pose proof R as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct R' as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ts' & _).
rewrite Ts in Ts';injection Ts' as <-.
exact(conj R(conj Reads(conj Order Linked))).
}
destruct(runtime_readable_sender 241 a e pre ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Cells)(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first a pre addr Reg Key))
as(pm & addr & Ptr & Safe & Old & New & Key).
refine(conj Tables(conj Journal _)).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
Qed.
End Qz41d9.

Module Qz41da.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import lemmas.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import Qz31df.
Import Qz1cd0 Qz22cc Qz2276 Qzd9f Qz11a8 Qz1abf Qz1abb Qz2f5b Qz2f2e Qz31e6 Qz31d8 Qz3284 Qz205c.
Import Qz32b5.
Import Qz41cc.

Import Qzf81 Qz2f26 Qz2ef2 Qz1f46 Qz2f49 Qz1dd Qz3283 Qz326d.
Import Qz32b4.
Import Qz418e.
Import Qz2380 Qz226d Qz2448 Qz157f Qz248 Qz45e Qz11e8 Qz2f27 Qz2f42 Qz2f4f Qz3298 Qz3297 Qz32ae Qz328f Qz209b.
Import Qz32af.
Import Qz41cf.
Import Qz116c Qz11ef Qz2c1 Qz21dc Qz1f5e Qzf24 Qzda6 Qz1bd Qz116b Qzf57 Qz11f0 Qze02 Qz36b Qza1 Qz769 Qz822 Qz848 Qz190 Qz12b Qz118b Qz1189 Qz11f4 Qz11d1.
Import Qz233d Qz31d4.
Import Qzf76 Qz21e0 Qz233e Qz2272 Qz21e2 Qz1cbe Qz13e3 Qz2da Qz24e Qz487 Qz986 Qz489 Qz31ca Qzb4.
Import Qz31ce Qz31cd Qza12.
Import Qz3274.
Import Qz116d Qz2270 Qz21e1 Qz1a70 Qzf1f Qzd Qzb Qzfa2 Qze93 Qz1b30 Qz200 Qz36a Qz490 Qzfc5 Qz26 Qz208d Qz1f44 Qz2ef3 Qz2efa Qz2ef7 Qz2ef4 Qz1f40 Qz11ca Qz95b Qz13b8 Qz2ef Qz7ca Qz1928 Qz130e Qz1170 Qzf2c Qza0 Qz329a Qz31cf Qz30d5 Qz3223 Qz30e6 Qz1e3 Qzd81 Qza01 Qz1ae9 Qzaf.
Import Qzd77 Qz31d3 Qz321f Qz3169.
Import Qz21dd Qz1cd1 Qz21c4 Qz234a Qz192f Qz12c Qz257 Qzfaa Qz96 Qz136 Qz1bd3 Qzd6c Qz483 Qz1e Qz1c25 Qz1ac2 Qz30f Qz1d0 Qz3296 Qz31d6 Qzf Qz15 Qz1a0 Qz1e2 Qz9b.
Import Qz2f01 Qz241c Qz2280 Qz1197 Qze74 Qz226c Qz226b Qz329b Qz32b1 Qz41c2 Qz41d3 Qz41d2 Qz41d0 Qz41c1.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
(** * The calls before the balance test of CALL and CALLCODE, with the links of the transaction tables *)
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma warm_links {F}(s t:state 64 F)child tab addr ret bs pl rows n bo arr tx log builder msg fence first:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->leaf_table_slot s child 168 tab ->gas_cell s msg 152=Word tab ->
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->tx_links s tx ->has_word s(strlit "addr")addr ->
evaluate(function_body guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->tx_links t tx.
Proof.
intros M Ev (D & Slot) Field0 Rs (Floor & Links) Addr Run.
change(evaluate(Seq warm_mark (panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(returning_sequence warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:state_frame t=state_frame mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(returning_local_call s mid None _ _ Write)as(pc & l & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[frame_slot 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(frame_slot_read s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as <-.
assert(Fs:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Tables:runtime_message_tables en bs pl rows n bo arr tx log builder msg fence first)by(exact(runtime_msg_state_frame s en bs pl rows n bo arr tx log builder msg fence first eq_refl Rs)).
assert(Field:gas_cell en msg 152=Word tab)by exact Field0.
unfold has_word in Addr;rewrite K in Addr;injection Addr as ->.
assert(FrT:state_frame t=state_frame fin)by(now rewrite EndFrame,Inner).
destruct(paid_warm_fields en fin bs pl rows n bo arr tx log builder msg fence first tab addr(n2w 1)rv
Tables Floor (remaining_frame s en tx eq_refl Links)Field M eq_refl eq_refl eq_refl SetCall)as(Msg32 & High & FloorF & LinksF).
refine(tx_links_frame fin t tx (conj FloorF LinksF) _ _ _);[exact(f_equal (@memory_globals _)FrT)|exact(f_equal (@memaddrs 64 F)FrT)|exact(f_equal (@be 64 F)FrT)].
Qed.
Section TrackCache.
Context (cacheTag:storage_pin).
Lemma sender_links {ow} input ctxt s0 k lower (a u e:S) op ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body(opcode_decl op))e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
(op=241 \/op=242) ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w op)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
placed_frame_buffer a ev ->runtime_message_tables a bs pl rows n bo arr tx log builder msg fence first ->
readable_target bs tx msg fence first a ev ->
sender_site site=true ->calls_here site(strlit "get_account")args ->
forall x p ls rt r z,reached(funds_setup op)e site x ->
Qz1d0.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->finish_or_error r ->
pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
tx_links x tx ->tx_links z tx.
Proof.
intros D start builder Work Before After U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl Seed Lk.
pose proof(paid_dispatch_read_cut input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(paid_handler_pass_cut input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x
D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix & Keep & Reg).
destruct(cut_invocation_anchor_cut a u e x z funds_mark _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz & Rp).
assert(Ev:active_child e ev)by(unfold active_child;rewrite(f_equal (@globals _ _) Fe:globals e=globals a);exact(proj1(proj1 Ex))).
destruct(sender_lookup_address op e x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt
Op Me Fr Ev At Yes Here En Ix (runtime_readable_sender op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ
(fun _=>Keep)(fun pm addr Ptr Field Key=>readable_key_regions bs tx msg fence first a x addr Reg Key)))as(key & Key & Arg).
pose proof(path_mapped _ _ _ _ Me At)as Mx.
destruct En as(vs & _ & Found & _).
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Mx) Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in *.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(no_dispatch_nonfee_error(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex (proj1 Mx) Run). }
pose proof(pin_transfer cacheTag x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed Ix Lk)as Tx0.
pose proof(indexed_transfer_tables_same_data x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Tx0)as Ten.
destruct Key as[SeparateKey|New].
- exact(tx_links_of z _ _ _ _ _ _ _ _ _ _ _ _ (indexed_getter_separated input ctxt s0 k en z key lower bs pl rows n bo arr tx log builder msg fence first rv
D (reached_trans _ _ _ _ _ _ Site Rp) U P Ten Arg SeparateKey (proj1 Lay) Run Lz)).
- exact(tx_links_of z _ _ _ _ _ _ _ _ _ _ _ _ (proj1(creation_account input ctxt s0 k en z key lower bs pl rows n bo arr tx log builder msg fence first rv
D (reached_trans _ _ _ _ _ _ Site Rp) U P Ten Arg
(created_key_keep x en _ _ _ _ _ _ (preserve_reservations_frame x en _ _ _ _ _ eq_refl) New) (proj1 Lay) Run Lz))).
Qed.
Lemma alive_links {ow} input ctxt s0 k lower (a u e:S) f0 ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start frame_dispatch_call a ->reached frame_dispatch_call a(function_body f0)e ->
evaluate(frame_dispatch_call,a)=(ow,u) ->lower<=clock u ->
opcode_decl 241=f0 ->mapped e ->state_frame e=state_frame(dispatch_entry a(n2w 241)) ->
frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state a ev rec ->guest_arenas a ->
handler_lookup_layout a bs pl rows n bo arr tx log builder msg fence first ->child_message_links a ev msg ->
warm_link_at a msg 152 ->warm_link_at a msg 160 ->
let P:=fun v=>message_setup_state v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
inner_read_setup (funds_setup 241)e P ->
calls_here site(strlit "is_account_alive")args ->
forall x p ls rt res fin,reached(funds_setup 241)e site x ->
Qz1d0.entry_call x(strlit "is_account_alive")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->finish_or_error res ->
pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
tx_links x tx ->tx_links fin tx.
Proof.
intros D start builder Work Before After U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba (Floor & Order & Ix & Handles) Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Enter Run Fl Seed Lk.
destruct(cut_invocation_anchor_cut a u e x fin funds_mark _ site _ args p ls rt res lower Rd DRun Low At Here Enter Run)as(Lz & Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Mk:alive_call site=true).
{ destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];reflexivity.
}
assert(J:price_entry_state e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) En)(f_equal memaddrs En)(f_equal be En)
(conj(setup_at_dispatch a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))).
}

assert(Tx:lower<=clock x).
{ destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ Rd At Here)as(q & R & _).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
}
destruct(paid_code_success input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call alive_clear
D U Saved (or_introl eq_refl) M Fe Floor Order J Cb (reached_trans _ _ _ _ _ _ Site Rd) At Tx alive_closed alive_code_path Mk eq_refl)
as(z & Rz & Tail & Iz).
pose proof(alive_path_frame _ paid_alive_path _ _ _ (path_code _ _ (proj1 M) _ _ Rz) Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(lookup_indexes_frame z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as Ien.
pose proof(funds_alive_operand 241 e ev rec bs pl rows n bo arr tx log builder msg fence first
(or_introl eq_refl) M Fe (proj1 J) site x args p ls rt At Here Enter)as Arg.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP guest_table(strlit "is_account_alive")=Some([(strlit "addr",One)],(function_body guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct res as[[| | | |rv|tag ex|evt]|];try contradiction.
- assert(Range:w2n heap_limit<=w2n(ev+n2w 240)%w /\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fe as(L & H & _);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite frame_slot_offset by(change(dimword 64)with 18446744073709551616;lia).
change(w2n heap_limit)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
}
pose proof(pinned_frame cacheTag x inner bs pl rows n bo arr tx log buf msg fence first ws kb X Before After eq_refl Seed)as Sen.
pose proof(pin_transfer cacheTag inner _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Sen Ien (tx_links_frame x inner tx Lk eq_refl eq_refl eq_refl))as Ten.
exact(tx_links_of fin _ _ _ _ _ _ _ _ _ _ _ _ (alive_transfer_effect input ctxt s0 k inner fin rv lower bs pl rows n bo arr tx log builder msg fence first
D (reached_trans _ _ _ _ _ _ Site Rp) U Saved Run Lz Floor _ (or_intror Range) Arg Ten)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:dispatch_nonfee(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(no_dispatch_nonfee_error(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.
Lemma prefix_call {ow} input ctxt s0 k lower (s u h:S) op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let f0:=opcode_decl op in
reached Qz15.entry_call start frame_dispatch_call s ->reached frame_dispatch_call s(function_body f0)h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(frame_dispatch_call,s)=(ow,u) ->lower<=clock u ->(op=241 \/op=242) ->state_frame h=state_frame s ->
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->frame_record ev ->w2n rec+104<=w2n ev ->executing_stack_state s ev rec ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->placed_frame_buffer s ev ->guest_arenas s ->
let Q:=bundle_setup cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in
let builder:=BuilderKeyBuffer buf in
runtime_message_tables s bs pl rows n bo arr tx log builder msg fence first ->
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
readable_target bs tx msg fence first s ev ->
forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->calls_here site f args ->
(f=strlit "get_account" ->Qz2272.sender_site site=true) ->
forall x p ls rt rv z,reached(before_mark funds_mark(function_body f0))h site x ->Q x ->tx_links x tx ->
Qz1d0.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->
finish_or_error rv ->Q z /\account_snapshot x z bs tx /\tx_links z tx.
Proof.
intros D start f0 Site Hit U P Body Low Op Eq Work KeyGap Before After Ms Fr Gap Ex Layout Seed Buf Arena Q builder RM Lay Links W1 W2 Targ.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(paid_dispatch_read_cut input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
intros site f args Name Here Sender x p ls rt rv z At Ix Lk Enter Eval Good.
destruct(reached_cut_call funds_mark _ _ _ _ _ _ _ _ (reached_root (function_body f0) h) At Here)as(site' & Path & Call).
assert(Visit:reached(function_body f0)h p(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Path|];destruct site';cbn[calls_here]in Call;try contradiction;destruct Call as[-> ->];econstructor;exact Enter.
}
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ pose proof(reached_trans _ _ _ _ _ _ Hit Path)as LocalSite.
pose proof(bundle_setup_expand_snapshot cacheTag start x z h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site' args p ls rt rv
(evaluate_decls_functions _ guestAst s0 D) (reached_trans _ _ _ _ _ _ Site LocalSite) Call
(path_mapped _ _ _ _ Ms LocalSite) Fr Gap Enter Eval Good Before After Ix)as(Qz & Sn).
refine(conj Qz(conj Sn _)).
assert(Fnm:FLOOKUP guest_table(strlit "extend_memory")=Some([(strlit "expand_by",One)],(expand_body,One)))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
pose proof Enter as(vs & _ & Found & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fnm Found)as ->.
set(u0:=set_locals ls(dec_clock x))in *.
destruct rv as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(primitive_evm_error_free_sound _(primitive_evm_safe_callee_sound 4)expand_body ltac:(vm_compute;reflexivity)u0 z _(proj1 Mx)Eval). }
destruct(initialized_expansion_request start u0 (evaluate_decls_functions _ guestAst s0 D) (reached_trans _ _ _ _ _ _ Root Visit))as(amount & Arg & Small).
destruct Ix as((((_ & St & _ & _) & Lx & _) & Bf & Ga) & _).
destruct(expand_facts u0 z ev rec amount rv Mx Fr Gap Ga Bf St Arg Small Eval)as(_ & _ & _ & Keys & _ & Lowm).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom & _ & Be & _).
refine(tx_links_low x z _ _ _ _ _ _ _ _ _ _ _ _ (pin_tables cacheTag x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lx) Lk _ Dom Be _).
- intros g I;apply Keys;cbn in I|-*;tauto.
- intros q End;exact(Lowm q End).
}
assert(Wm:member_name setup_writers f=true \/f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive").
{ destruct Name as[W|[W|Al]];[now left|right;now left|right;right].
split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(excluded_reach _ _ alive_closed _ _ _ _ (proj1 Mh)cc_no_alive At)as No.
subst f;destruct site;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate No.
}
pose proof Lay as(Floor & Order & Ind & Handles).
assert(J:price_entry_state h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(price_entry_data s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal (@memory_globals _) Eq)(f_equal memaddrs Eq)(f_equal be Eq)
(conj(setup_at_dispatch s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))).
}
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ destruct(paid_bundle_warm_origin s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Op eq_refl Mh Eq Fr Ex Arena RM Links W1 W2 J Cbk site x args p ls rt At Here Enter)as((_ & _ & _ & _ & R) & Key).
pose proof(bundle_setup_warm_snapshot cacheTag h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt rv
(path_mapped _ _ _ _ Mh At) Fr Gap Before After R Enter Eval Good Key Ix)as(Qz & Sn).
refine(conj Qz(conj Sn _)).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Fnm:FLOOKUP guest_table(strlit "warm_address")=Some([(strlit "addr",One)],(function_body guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fnm Look)as ->.
destruct rv as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso;exact(warm_address_no_evm (set_locals ls(dec_clock x)) z ex(proj1 Mx)Eval). }
destruct Key as(addr & Arg & _).
destruct R as(aa & ak & RMx & _ & E & _).
destruct Ix as((((_ & St & _ & _) & _) & _) & _).
refine(warm_links (set_locals ls(dec_clock x)) z ev(load_table(memory x)ev 168)addr rv bs pl rows n bo arr tx log builder msg fence first
Mx (proj1(proj1 St)) _ _ (runtime_msg_state_frame x (set_locals ls(dec_clock x)) _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMx) (tx_links_frame x (set_locals ls(dec_clock x)) tx Lk eq_refl eq_refl eq_refl) Arg Eval).
- split;[apply(scalar_frame_access x ev 168 Mx Fr);[lia|reflexivity]|exact(load_cell_word x ev 168)].
- rewrite E;exact(load_cell_word x msg 152).
}
pose proof Ix as Qx.
pose proof(reached_trans _ _ _ _ _ _ Hit Visit)as Reach.
pose proof(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ Reach Body Eval))as Lz.
destruct Ix as((((R & St & Bank & Cell) & Old & High) & BG) & Record).
assert(Bx:rjbL x ev rec x)by exact(conj(conj St(fun _ _=>eq_refl))BG).
destruct(paid_record_writers_cut x input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Wm Ne Here
x p ls rt rv z At Bx Enter Eval Good)as(((Sz & _) & Bz) & Keep).
enough(Result:preserves_reservations x z bs tx msg fence first /\Layout z /\account_snapshot x z bs tx /\tx_links z tx).
{ destruct Result as(Res & Next & Snap);split;[|exact Snap].
pose proof Fr as(_ & Roof & _);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
split.
2:{ intros i I;unfold gas_cell;rewrite Keep;[exact(Record i I)|rewrite frame_slot_offset by(pose proof(w2n_lt ev);lia);lia].
}
split;[|exact Bz].
split.
2:{ split;[exact Next|intros q End;rewrite Keep by lia;exact(High q End)].
}
split.
- refine(regions_compose h x z _ _ _ _ _ R _);intros own Own;exists own;split;[exact(Res own Own)|auto].
- split;[exact Sz|split].
+ intros b c A B;unfold gas_cell in A,B;rewrite Keep in A,B by(rewrite Off by lia;lia);exact(Bank b c A B).
+ rewrite Keep by(rewrite Off by lia;lia);exact Cell.
}
assert(Seedp:(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->fixed_read_seed(set_locals ls(dec_clock x)) bs pl rows n bo arr tx log builder msg fence first).
{ intro Kind.
refine(fixed_paid_handler_seed input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U P Op Mh Fr Floor Order J Cbk Root At _ Kind Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as C;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in C;lia. }
assert(Names:f=strlit "get_account" \/op=241 /\f=strlit "is_account_alive" \/f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost").
{ destruct Wm as[W|[->|Al]];[|now left|now right;left].
right;right;exact(handler_setup_writer f W Ne Nw). }
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
destruct Names as[->|[[-> ->]|Kind]].
- destruct(paid_bundle_sender_cut cacheTag input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X
D Work Before After U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ (Sender eq_refl) Here
x p ls rt rv z At Enter Eval Good Old)as(A1 & A2 & A3).
refine(conj A1(conj A2(conj A3 _))).
exact(sender_links input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X
D Work Before After U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ (Sender eq_refl) Here
x p ls rt rv z At Enter Eval Good Old Lk).
- destruct(paid_bundle_alive_cut cacheTag input ctxt s0 k lower s u h _ ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X
D Work Before After U P Site Hit Body Low eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Cbk Here
x p ls rt rv z At Enter Eval Good Old)as(A1 & A2 & A3).
refine(conj A1(conj A2(conj A3 _))).
exact(alive_links input ctxt s0 k lower s u h _ ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X
D Work Before After U P Site Hit Body Low eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Cbk Here
x p ls rt rv z At Enter Eval Good Old Lk).
- destruct(bundle_code_snapshot cacheTag input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site U P Work KeyGap Before After Ms Fr Gap f args x p ls rt rv z Kind Reach Bx Old Enter Eval Good Lz (Seedp Kind))as(A1 & A2 & A3).
refine(conj A1(conj A2(conj A3 _))).
pose proof(Seedp Kind)as Sd.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(tx_links_frame x en tx Lk eq_refl eq_refl eq_refl)as Len.
pose proof Enter as(vs & _ & Found & _).
destruct Kind as[->| ->].
+ assert(Fnm:FLOOKUP guest_table(strlit "ext_code_of")=Some([(strlit "addr",One)],(function_body guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fnm Found)as ->.
destruct rv as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(no_dispatch_nonfee_error(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex (proj1 Mx) Eval). }
destruct Sd as(target & Sponge & So & (Rm & Ca & Id) & Addr & Tg).
exact(ext_code_links input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first target
D (reached_trans _ _ _ _ _ _ Site Reach) U P Lz Sponge KeyGap After Rm Ca Id So Addr Tg Eval Len).
+ assert(Fnm:FLOOKUP guest_table(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(cost_program,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mx)Fnm Found)as ->.
destruct rv as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(price_error_free en z ex (proj1 Mx) Eval). }
exact(price_links cacheTag input ctxt s0 k lower s en z rv ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Reach U P Lz KeyGap After Work Fr Gap (rjbL_data en x en ev rec eq_refl Bx) Sd Eval
(pinned_frame cacheTag x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Old) Len).
Qed.
End TrackCache.
End Qz41da.

Module Qz41db.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import alignment.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Parameters SourceSemantics.
Import HostMemory.

Import Qz226d Qz262a Qzf1f Qz32b6 Qz3012 Qz1a68 Qz209 Qz1ae9.
Import Qz32b7.
Import Qz41d4.

Import Qzf76 Qz21e0 Qz233e Qz21e2 Qzb4.

Import Qz1d8a.
Import Qz31d4.
Import Qz23a3 Qz2272 Qz1cbe Qz13e2 Qz2da Qze0d Qz490 Qz986 Qz1928 Qz489 Qz32b0 Qz3296 Qz31ca Qz363 Qz982 Qz1a0 Qz9b.
Import Qz1038 Qz27a Qz1cbf Qzf7c Qz8a Qz1252.
Import Qz2e3 Qz143a Qz101e Qzdaa Qz17f3 Qze07 Qze05 Qz157f Qz45f Qz1c2d Qz1d1 Qz7d9 Qz30c3 Qz1c54 Qze06.
Import Qz31e2 Qz31d3 Qzd80.
Import Qz234b Qz2359 Qz2f1f Qz2f1d Qz2f1e Qze93 Qz11a8 Qz30bc Qz30b4 Qz31e4 Qz31e5 Qz31d7 Qz1d85.

Import Qz329d.
Import Qz2e9 Qz2346 Qz241f Qzd6e Qz2f08 Qz2f6d Qz1f46 Qz95b Qz959 Qz30c1 Qz31e8 Qz2ffa Qz1248 Qza12 Qz329e.
Import Qz41b0 Qz41af Qz41ab Qz41ac Qz41a9 Qz41a4 Qz41ae Qz41ad Qz1bd7 Qz2fe9 Qz2e89 Qz2f0d Qz31cd Qz24e Qz31e7 Qz2fea Qz2fed Qz2ffb Qz2fa7 Qz2f64 Qz240a Qz41b1 Qz41b2.
Import Qz2378 Qz22cc Qz2412 Qz233d Qz21e1 Qz12c Qzb Qz2f5f Qz1cc9 Qz1c53 Qz483 Qz1c07 Qz1cc1 Qz487 Qz1f44 Qz2ef2 Qz2efa Qzf0e Qz130e Qz3000 Qz30ad Qz329f Qz30af Qz32a2 Qz31cf Qz30a5.
Import Qz3269.
Import Qz2faa Qz1990 Qz20d3 Qz20af Qz2e78 Qz13eb Qz13e3 Qz45e Qz1f6e Qz207 Qz136 Qzd9f Qzd6c Qzf58 Qz70 Qz2c4 Qz2ef Qz1c59 Qz1c4a Qza1 Qz327d Qz31e6 Qz33c8 Qz33d1 Qz33ce Qz33cd Qz33d4 Qz3258 Qz3217 Qz2ea5 Qz3020 Qz2ec5 Qz1e3.
Import Qz2ec3 Qz2eee Qz3050 Qz3052 Qz304b.
Import Qzd.
Import Qzd81.
Import Qz3cae.
Import Qz3772.
Import Qz18b3.
Import Qz18b7.
Import Qz1170.

Import Qzf38.
Import Qz4186.
Import Qz321a.
Import Qz1ae5 Qz209c Qz21cc Qz2448 Qz1a70 Qzd77 Qz1b30 Qzda6 Qz200 Qz206 Qz203 Qz36a Qzfc5 Qz26 Qz1e Qz13b8 Qz2ec8 Qz7ca Qz1d0 Qza0 Qz2e75 Qz32ac Qz2fee Qz31a3 Qz30e2 Qz30e6 Qz305f Qz31d2 Qz1ba7 Qz1a87 Qzf20 Qzf Qz15 Qz11ad Qz2f3e Qz2f5e Qzaf.
Import Qz118b Qz1dd Qz30f Qz29c2 Qz31e1 Qz3169 Qz1189 Qz89e Qz17d9 Qz1d74 Qz1f40 Qz2fe6 Qz1f41 Qz1cc8 Qz1f43 Qz2fa6 Qz2f92 Qza01 Qz3bd6 Qz248 Qz1029 Qz12dc Qz4191 Qz4194 Qz419c Qz41b4 Qz417f Qz400a Qz403d Qz403f Qz40c8.
Import Qz2d0 Qz41b3 Qz41be Qz41d8 Qz41d9 Qz1197 Qz32b1 Qz31ce Qz1f60 Qz245f Qz1cc4 Qz1cc0 Qz169d Qz169b Qz102a Qz505 Qz10c0 Qz419d Qz41bf Qz41c1 Qz41da.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
(** * CALL and CALLCODE from the dispatch to the entry of generic_call *)
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition paid_names:=[strlit "generic_call"].
Definition paid_skipped:=[strlit "generic_call"].
Fixpoint paid_clean(n:nat)(seen todo:list funname):list funname:=match n with O=>seen|Datatypes.S n=>match todo with []=>seen|f::rest=>
if in_list seen f||in_list paid_skipped f then paid_clean n seen rest else
paid_clean n(f::seen)(ep_callees(match FLOOKUP guest_table f with Some(_,(b,_))=>b|None=>panLang.Skip end)++rest) end end.
Definition paid_reach:=Eval vm_compute in paid_clean 4000[](ep_callees(function_body guestFn_op_call)++ep_callees(function_body guestFn_op_callcode)).
Example paid_closed:forallb(excluded_entry destroy_mark(in_list paid_reach))(functions guestAst)=true /\
excludes_site destroy_mark(fun f=>in_list paid_names f||in_list paid_reach f)(function_body guestFn_op_call)=true /\
excludes_site destroy_mark(fun f=>in_list paid_names f||in_list paid_reach f)(function_body guestFn_op_callcode)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Abbreviation generic_only:=(calls_one[strlit "generic_call"]).
Local Abbreviation free:=(excludes_site generic_only(fun _=>true)).
Definition arm(p:prog 64):=match p with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition rest(p:prog 64):=match p with Seq _ b=>b|_=>panLang.Skip end.
Definition cond(p:prog 64):=match p with Seq(If g _ _)_=>g|_=>Var Local(strlit "x") end.
Example paid_cut:prefix_target funds_mark[](function_body guestFn_op_call)=Some call_target /\prefix_target funds_mark[](function_body guestFn_op_callcode)=Some cc_target /\
free(before_mark funds_mark(function_body guestFn_op_call))=true /\free(before_mark funds_mark(function_body guestFn_op_callcode))=true /\
call_target=Seq(If(cond call_target)(arm call_target)call_pay)(rest call_target) /\cc_target=Seq(If(cond cc_target)(arm cc_target)cc_pay)(rest cc_target) /\
free(arm call_target)=true /\free(arm cc_target)=true /\free(rest call_target)=true /\free(rest cc_target)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sat_reader:arithmetic_reader 5(strlit "sat_word")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma free_out(p:prog 64)(s:S)q x:free p=true ->lreach p s q x ->generic_only q=true ->False.
Proof. intros O L Q;pose proof(free_no generic_only generic_only q(free_reach generic_only generic_only p s q x O L));congruence. Qed.
Lemma sat_walk k sh a b(e:S)q x:code e=guest_table ->lreach(DecCall k sh(strlit "sat_word")a b)e q x ->generic_only q=true ->
exists u,lreach b u q x /\memory_globals u=memory_globals e /\code u=guest_table /\forall key,key<>k ->FLOOKUP(locals u)key=FLOOKUP(locals e)key.
Proof.
intros Ce L Q;destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & _)|(body & ls & rt & val & z & En & Run & _ & _ & Next)].
- vm_compute in Q;discriminate Q.
- destruct(reader_keep _ _ _ _ _ _ _ _ sat_reader Ce En Run)as(Mz & Gz).
pose proof(evaluate_code_invariant _ _ _ _ Run)as Cz.
eexists;split;[exact Next|].
split;[unfold memory_globals;cbn;now rewrite Mz,Gz|split;[transitivity(code z);[reflexivity|rewrite Cz;exact Ce]|]].
intros key Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|_];[congruence|reflexivity].
Qed.
Lemma pay_walk pay(v:S)c x args b ls rt:(pay=cc_pay \/pay=call_pay) ->code v=guest_table ->lreach pay v c x ->calls_here c(strlit "generic_call")args ->
Qz1d0.entry_call x(strlit "generic_call")args b ls rt ->
b=function_body guestFn_generic_call /\memory_globals x=memory_globals v /\paid_addresses v(set_locals ls(dec_clock x)).
Proof.
intros Pay C L Here Entry.
pose proof(calls_one_here[strlit "generic_call"]_ _ _ Here eq_refl)as Q.
assert(Sh:pay_shape pay)by(destruct Pay as[->| ->];[exact cc_pay_shape|exact call_pay_shape]).
destruct Sh as(E1 & E2 & E3 & E4 & E5).
rewrite E1 in L;destruct(sat_walk _ _ _ _ _ _ _ C L Q)as(e1 & L1 & M1 & C1 & Slots1).
rewrite E2 in L1;destruct(sat_walk _ _ _ _ _ _ _ C1 L1 Q)as(e2 & L2 & M2 & C2 & Slots2).
rewrite E3 in L2;destruct(sat_walk _ _ _ _ _ _ _ C2 L2 Q)as(e3 & L3 & M3 & C3 & Slots3).
rewrite E4 in L3;destruct(sat_walk _ _ _ _ _ _ _ C3 L3 Q)as(e4 & L4 & M4 & C4 & Slots4).
rewrite E5 in L4;pose proof(fun H=>lone_call _ _ _ _ _ _ H L4)as Lone;destruct(Lone Logic.I)as(-> & ->);clear Lone.
cbn[calls_here]in Here;destruct Here as(_ & <-).
pose proof Entry as(vs & Eval & Look & _);rewrite C4 in Look.
split;[exact(generic_body_lookup _ _ _ _ Look)|].
split;[rewrite M4,M3,M2,M1;reflexivity|].
set(args:=call_args(dc_q(dc_q(dc_q(dc_q pay)))))in *.
assert(A3:List.nth_error args 3=Some from_target \/List.nth_error args 3=Some to_target)
by(unfold args;destruct Pay as[->| ->];[right|left];reflexivity).
assert(A4:List.nth_error args 4=Some to_target)by(unfold args;destruct Pay as[->| ->];reflexivity).
destruct(generic_address_actuals _ _ _ _ _ _ A3 A4 Eval Look)as(sender & recipient & From & To & LocalTo & Case).
exists sender,recipient;split;[exact From|split;[exact To|]].
unfold has_word in LocalTo;rewrite Slots4,Slots3,Slots2,Slots1 in LocalTo by discriminate.
split;[exact LocalTo|destruct Case as[Eq|Msg];[now left|right]].
intros msg Mm;rewrite M3,M2,M1 in M4.
unfold gas_cell;rewrite <-(f_equal fst M4:memory e4=memory v).
apply Msg;unfold has_word;rewrite Slots4,Slots3,Slots2,Slots1 by discriminate;exact Mm.
Qed.
Lemma paid_site op(h:S)c x args b ls rt:(op=241 \/op=242) ->mapped h ->lreach(function_body(opcode_decl op))h c x ->calls_here c(strlit "generic_call")args ->
Qz1d0.entry_call x(strlit "generic_call")args b ls rt ->
b=function_body guestFn_generic_call /\exists tgt v pre,caller_path funds_mark tgt v(function_body(opcode_decl op))h /\
evaluate(before_mark funds_mark(function_body(opcode_decl op)),h)=(None,pre) /\memory_globals pre=memory_globals v /\memory_globals x=memory_globals v /\
paid_addresses v(set_locals ls(dec_clock x)).
Proof.
intros Op M L Here Entry.
pose proof(calls_one_here[strlit "generic_call"]_ _ _ Here eq_refl)as Q.
destruct paid_cut as(T1 & T2 & F1 & F2 & S1 & S2 & A1 & A2 & R1 & R2).
assert(Sh:exists tgt pay,prefix_target funds_mark[](function_body(opcode_decl op))=Some tgt /\free(before_mark funds_mark(function_body(opcode_decl op)))=true /\
tgt=Seq(If(cond tgt)(arm tgt)pay)(rest tgt) /\free(arm tgt)=true /\free(rest tgt)=true /\(pay=cc_pay \/pay=call_pay)).
{ destruct Op as[->| ->];[exists call_target,call_pay|exists cc_target,cc_pay];repeat split;auto. }
destruct Sh as(tgt & pay & T & F & E & A & R & Pay).
destruct(cut_state generic_only funds_mark(fun _ _ _ _ _=>eq_refl)(fun _ _ _=>eq_refl)(fun _ _ _ _ _ _=>eq_refl)_ tgt h c x T F Q L)
as(v & pre & Lv & Path & Rv & Run & Same).
pose proof(path_code _ _(proj1 M)_ _ Rv)as Cv.
assert(Lp:lreach pay v c x).
{ rewrite E in Lv;destruct(lreach_seq_inv _ _ _ _ _ Lv)as[(-> & _)|[In|(z & _ & In)]].
- contradiction Here.
- destruct(lreach_if_inv _ _ _ _ _ _ In)as[(-> & _)|(w & _ & In')];[contradiction Here|].
destruct(negb _)in In';[exfalso;exact(free_out _ _ _ _ A In' Q)|exact In'].
- exfalso;exact(free_out _ _ _ _ R In Q). }
destruct(pay_walk pay v c x args b ls rt Pay Cv Lp Here Entry)as(B & Mx & Ad).
split;[exact B|exists tgt,v,pre;repeat split;assumption].
Qed.
Section TrackCache.
Context (cacheTag:storage_pin).
Lemma paid_links_prefix(h:S)(ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop) f0 pre r:
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
(f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped h ->
frame_record ev ->w2n rec+104<=w2n ev ->Qz13e3.executing_stack_state h ev rec ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
placed_frame_buffer h ev ->guest_arenas h ->Layout h ->
(forall site f args,(member_name setup_writers f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->calls_here site f args ->
(f=strlit "get_account" ->Qz2272.sender_site site=true) ->
forall x p ls rt rv z,reached(before_mark funds_mark(function_body f0))h site x ->bundle_setup cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->tx_links x tx ->
Qz1d0.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->finish_or_error rv ->
bundle_setup cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X z /\Qz3169.account_snapshot x z bs tx /\tx_links z tx) ->tx_links h tx ->
evaluate(before_mark funds_mark(function_body f0),h)=(r,pre) ->launch_flow r ->
rjbL h ev rec pre /\Layout pre /\Qz3169.account_snapshot h pre bs tx /\gas_cell pre ev 88=gas_cell h ev 88 /\tx_links pre tx.
Proof.
intros Layout Kind M Fr Gap St Before After Buf Arena Seed Wr Lk0 Run Flow.
destruct(setup_log_site h ev rec 88 Fr Gap St eq_refl)as(K & Hand & Unt & Lev & Cell).
set(a:=(ev+n2w 88)%w)in *.
assert(Cls:copy_clear ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qzb4.offset_equal in Eq;change(dimword 64)with 18446744073709551616 in *;lia. }
set(Tracked:=fun x=>(Layout x /\above_active_frame h x ev) /\(Qz3169.account_snapshot h x bs tx /\tx_links x tx)).
assert(Move:forall x y,setup_plain x y ev ->Tracked x ->Tracked y).
{ intros x y (Heap & _ & Above) ((L & High) & Snap & Lk);split.
- split;[exact(pinned_operand cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Heap L)|].
intros q B;exact(eq_trans(Above q B)(High q B)).
- destruct Heap as(Gl & Dom & Byte & Low).
split.
2:{ refine(tx_links_low x y _ _ _ _ _ _ _ _ _ _ _ _ (pin_tables cacheTag x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L) Lk _ Dom Byte Low).
intros g _;now rewrite Gl. }
exact(account_snapshot_trans h x y bs tx Snap
(pin_low_snapshot cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y L Dom Byte Low)). }
assert(Inv:((copy_watch h pre bs tx msg fence first ev rec a /\Tracked pre) /\placed_frame_buffer pre ev /\guest_arenas pre) /\
record_words h pre rec).
{ refine(paid_record_watch h bs tx msg fence first ev rec a Fr Gap Cls Hand Tracked Move h pre f0 r Kind M _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt rv z Visit (((Watch & Ext & Snap & Lk) & BG) & Rec) Enter Body Good.
destruct(Wr site f args Name Here Sender x p ls rt rv z Visit (conj(conj(conj Watch Ext)BG)Rec) Lk Enter Body Good)
as((((Wz & ExtZ) & BGz) & RecZ) & Next & LkZ).
exact(conj(conj(conj Wz(conj ExtZ(conj(account_snapshot_trans h x z bs tx Snap Next)LkZ)))BGz)RecZ).
- split;[|intros i I;reflexivity].
split;[|exact(conj Buf Arena)].
split;[split;[intros own Own;exists own;auto|exact Cell]|].
split;[split;[exact Seed|intros q B;reflexivity]|exact(conj(account_snapshot_start h bs tx)Lk0)]. }
destruct Inv as((((_ & Stack & _ & Word) & (L & High) & Snap & Lk) & BG) & Record).
refine(conj(conj(conj Stack _)BG)(conj L(conj Snap(conj Word Lk)))).
intros q [[(i & I & ->)|Up] _];[apply Record;lia|exact(High q Up)].
Qed.
Theorem paid_destroys {ow} input ctxt s0 k lower(s u h:S) op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start frame_dispatch_call s ->reached frame_dispatch_call s(function_body(opcode_decl op))h ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(frame_dispatch_call,s)=(ow,u) ->lower<=clock u ->(op=241 \/op=242) ->state_frame h=state_frame s ->
witness_cache_after_workspaces start ws ->w2n(block_key_address bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
mapped s ->nested_frames root stack ((ev,rec)::tail) ->xinv ev rec tail l s ->
let Layout:=fun x=>pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in
Layout s ->placed_frame_buffer s ev ->guest_arenas s ->
let builder:=BuilderKeyBuffer buf in
handler_lookup_layout s bs pl rows n bo arr tx log builder msg fence first ->child_message_links s ev msg ->
warm_link_at s msg 152 ->warm_link_at s msg 160 ->
readable_target bs tx msg fence first s ev ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->tx_links s tx ->
(forall g sp sender recipient,
reached Qz15.entry_call start begin_generic g ->(forall r t,evaluate(begin_generic,g)=(r,t) ->lower<=clock t) ->
FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
empty_word g ->guest_arenas g ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
Layout g ->indexed_transfer_tables g bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->
has_word g(strlit "caller")sender ->has_word g(strlit "to")recipient ->
readable_key bs tx msg fence first g sender ->readable_key bs tx msg fence first g recipient ->
cheap_destroys begin_generic g) ->
cheap_destroys(function_body(opcode_decl op))h.
Proof.
intros D start Site Hit U P Body Low Op Eq Work KeyGap Before After Ms N Inv Layout Seed Buf Arena builder Lay Links W1 W2 Targ Journal Lk Leaf t To.
pose proof(proj1 Inv)as Ex.
destruct(nested_frame_geometry _ _ _ N)as((Fr & Gap & _) & _).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(f_equal (@memory_globals HostMemory.HostMemory)Eq:memory_globals h=memory_globals s)as MG.
pose proof(pin_tables cacheTag s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seed)as RM.
set(f0:=opcode_decl op)in *.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)
by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
assert(Ok:excludes_site destroy_mark(fun f=>in_list paid_names f||in_list paid_reach f)(function_body f0)=true)
by(destruct Kind as[->| ->];[exact(proj1(proj2 paid_closed))|exact(proj2(proj2 paid_closed))]).
destruct(first_named_call destroy_mark(in_list paid_names)(in_list paid_reach)(proj1 paid_closed)(function_body f0)h _ t
(proj1 Mh)Ok To ltac:(vm_compute;reflexivity))as(f & c & caller & args & b & ls & rt & Nm & L & Here & Enter & In).
destruct(named_one _ _ Nm)as[<-|[]].
destruct(paid_site op h c caller args b ls rt Op Mh L Here Enter)as(-> & tgt & v & pre & Path & Prefix & Data & Same0 & Args).
set(en:=set_locals ls(dec_clock caller))in *.
assert(Reach:reached(function_body f0)h begin_generic en)by exact(entry_reached _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ L)Here Enter).
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as At.
assert(Pfx:forall h1 pre1,reached frame_dispatch_call s(function_body f0)h1 ->state_frame h1=state_frame s ->evaluate(before_mark funds_mark(function_body f0),h1)=(None,pre1) ->
rjbL h1 ev rec pre1 /\Layout pre1 /\indexed_transfer_tables pre1 bs pl rows n bo arr tx log builder msg fence first).
{ intros h1 pre1 Hit1 Eq1 Run1.
pose proof(f_equal (@memory_globals HostMemory.HostMemory)Eq1:memory_globals h1=memory_globals s)as MG1.
assert(Ah:guest_arenas h1)by(unfold guest_arenas,arena_pointers;rewrite(f_equal snd MG1:globals h1=globals s);exact Arena).
pose proof(prefix_call cacheTag input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X
D Site Hit1 U P Body Low Op Eq1 Work KeyGap Before After Ms Fr Gap Ex Seed Buf Arena RM Lay Links W1 W2 Targ)as Wr.
destruct(paid_links_prefix h1 ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre1 None Kind
(path_mapped _ _ _ _ Ms Hit1) Fr Gap (executing_stack_data s h1 ev rec MG1 Ex) Before After
(buffer_data_transfer s h1 ev MG1 Buf) Ah
(pinned_frame cacheTag s h1 bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq1 Seed)
Wr (tx_links_frame s h1 tx Lk MG1(f_equal (@memaddrs 64 _)Eq1)(f_equal (@be 64 _)Eq1)) Run1 Logic.I)as(Live & Q & _ & _ & LkP).
destruct(paid_sender_result_cut input ctxt s0 k lower s u h1 op ev rec bs pl rows n bo arr tx log builder msg fence first pre1
D U P Site Hit1 Body Low Op (path_mapped _ _ _ _ Ms Hit1) Eq1 Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal Run1)as(_ & Ix1 & _).
exact(conj Live(conj Q(pin_transfer cacheTag pre1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Ix1 LkP))). }
destruct(Pfx h pre Hit Eq Prefix)as(Live & Q & _).
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ (reached_trans _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path)) Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(before_mark_clock _ _ _ _ _ Path)as(w & RunW & Lw).
rewrite Prefix in RunW;injection RunW as <-;lia. }
destruct(receipt_sender_tables_cut input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Journal
(fun h1 Hit1 Eq1 pre1 Run1 _=>ex_intro _ bs(ex_intro _ pl(ex_intro _ rows(ex_intro _ n(ex_intro _ bo(ex_intro _ arr(ex_intro _ tx(ex_intro _ log
(ex_intro _ builder(ex_intro _ msg(ex_intro _ fence(ex_intro _ first(proj2(proj2(Pfx h1 pre1 Hit1 Eq1 Run1)))))))))))))))
h Hit Eq pre Prefix Time)as(Tables & Log & Key).
pose proof(eq_trans Same0(eq_sym Data):memory_globals en=memory_globals pre)as Same.

assert(Ev:active_child h ev)by(unfold active_child;rewrite(f_equal (@globals _ _) Eq:globals h=globals s);exact(proj1(proj1 Ex))).
destruct(paid_keys_from_path h pre v en ev f0 tgt bs tx msg fence first Kind Mh Fr Ev Path Data Args Key)
as(sender & recipient & From & Toward & Sender & Recipient).
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0 & _ & B & _).
assert(Dom:memaddrs en=memaddrs pre)by(rewrite D0;exact(reached_domain _ _ _ _ Reach)).
assert(Byte:be en=be pre)by(rewrite B;exact(reached_byte_order _ _ _ _ Reach)).
assert(Pass:forall addr,readable_key bs tx msg fence first pre addr ->readable_key bs tx msg fence first en addr).
{ intros addr [K|K];[now left|right].
refine(created_key_keep pre en bs tx msg fence first addr _ K).
intros owns R.
refine(runtime_tables_heap_frame pre en bs tx msg fence first owns R _ _ _ _).
- exact Dom.
- exact Byte.
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
pose proof Live as((Exp & _) & _ & Ga).
pose proof(executing_stack_data pre en ev rec Same Exp)as St.
pose proof St as((Aev & Cur & Em & Pl) & _).
destruct Pl as(b0 & sp0 & cap & fp & top & _ & _ & _ & _ & _ & _ & _ & Sp & _ & _ & _ & Top).
refine(Leaf en top sender recipient(reached_trans _ _ _ _ _ _ Site At) _ Aev Cur Em _ Sp Top _
(indexed_transfer_tables_same_data pre en _ _ _ _ _ _ _ _ _ _ _ _ Same Dom Byte Tables) _ From Toward(Pass _ Sender)(Pass _ Recipient)t In).
- intros r z Rn;exact(N.le_trans _ _ _ Low(reached_subrun_clock _ _ _ _ _ _ _ _ At Body Rn)).
- unfold guest_arenas,arena_pointers;rewrite(f_equal snd Same:globals en=globals pre);exact Ga.
- refine(pinned_operand cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After _ Q).
refine(conj(f_equal snd Same)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Same:memory en=memory pre).
- now rewrite(f_equal snd Same:globals en=globals pre).
Qed.
End TrackCache.
End Qz41db.

Module Qz41dc.
Import byte.
Import Qz1d87 Qz2285 Qz24d8 Qz10bb Qza1 Qz31e6 Qz3270 Qz2241 Qz3269 Qz327d Qz319a.
Import Qz1248 Qza14 Qz1974 Qz785 Qz248 Qz487 Qz505 Qz1e81 Qz1f62 Qz2585.
Import Qz1f63 Qz228d Qz1518 Qz45f Qz342 Qz9af Qzd1b Qzd02 Qz9b0 Qz483.
Import Qze13 Qz36b Qz9fa Qz95a Qz375 Qz1ee3 Qz1dcb Qz327b Qzf20 Qz819.
Import Qza01 Qz84f Qz31ce Qz31cd Qza12 Qz2586 Qz2e0e Qz40c7 Qz4126 Qz40f9.
Import Qz40fa Qzda6 Qz18e Qzddd Qz2d2 Qzf0c Qz4ae Qzecf Qz1c65 Qz13c4 Qz4fb.
Import Qz23b6 Qz196e Qzdfe Qz31d4 Qz3169.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import Qz2438 Qz2440 Qz243a Qz29db Qz23fd Qz1f5e Qzd77 Qz788 Qz13c3.
Import Qz2d0 Qzd6c Qz377 Qz1ee4 Qz130e Qz30b1 Qz31e1 Qz30ca Qz31cf.
Import Qz32a4 Qz32a5 Qz32a6 Qz32a7 Qz30e6 Qz89e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qz235d Qz22cc Qz241f Qz2416 Qz2412 Qz2423 Qz2427 Qz235e Qz240a Qz2448 Qzd6e.
Import Qz12c Qzd Qzb Qz1cc8 Qz2f82 Qz2f12 Qz2f08 Qz2f83 Qz2f81 Qz1f43 Qz13e3 Qz45e Qz200.
Import Qz96 Qz136 Qze0d Qzd9f Qz26 Qz118c Qz1eda Qz1f41 Qz1e Qz2ef Qz2f2a Qz7ca.
Import Qz1d0 Qza0 Qz2fa6 Qz1e3 Qz1a68 Qzf Qz1d85 Qz1197 Qz15 Qz1a0 Qz209 Qz9b Qz3bd6.
Import Qz403e Qz40c6 Qz822 Qz1f79 Qz290b Qz257 Qz125c Qz12dc Qz2629 Qz1a70.
Import Qz2587 Qz1dd Qz2d4 Qzf70 Qzf02 Qzf05 Qz258 Qz789 Qz30f Qz169b Qz169d Qzc4.
Import Qz9d Qz9c Qz1029 Qz31d6 Qz31ca Qz2452 Qz23ba Qzaf Qzee1 Qz95b.

Import Qz419d Qz41b5 Qz41b8 Qz403f Qz40c8.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation start_body:=(function_body guestFn_frame_start).
(** * From the call of frame_open in start_child to the entry of frame_prologue, on the path to the call, for both kinds *)
Definition more_users(l:list funname):list funname:=List.map fst(List.filter(fun it=>in_list l(fst it) ||negb(excludes_site(fun _=>false)(fun f=>negb(in_list l f))(fst(snd(snd it)))))(functions guestAst)).
(* The functions that can reach destroy_storage *)
Definition storage_users:list funname:=Eval vm_compute in Nat.iter 24 more_users[strlit "destroy_storage"].
Definition safe f:=negb(in_list storage_users f).
Example safe_closed:forallb(excluded_entry destroy_mark safe)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem cheap_lexical {F}(names:list funname)(root:prog 64)(s:state 64 F):code s=guest_table ->
excludes_site destroy_mark(fun f=>named names f||safe f)root=true ->
(forall f c x args b ls rt,named names f=true ->lreach root s c x ->calls_here c f args ->Qz1d0.entry_call x f args b ls rt ->
cheap_destroys b(set_locals ls(dec_clock x))) ->cheap_destroys root s.
Proof.
intros C O All e At.
destruct(first_named_call destroy_mark(named names)safe safe_closed root s _ e C O At ltac:(vm_compute;reflexivity))
as(f & c & x & args & b & ls & rt & N & L & Here & En & In).
exact(All f c x args b ls rt N L Here En e In).
Qed.
Lemma open_geometry (s opened entry:S) m K ev rec child cr:
mapped s ->guest_arenas s ->empty_word s ->frame_record ev ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
has_word s(strlit "msg")m ->has_word s(strlit "kind") K ->
evaluate(function_body guestFn_frame_open,s)=(Some(panSem.Return(ValWord child)),opened) ->
globals entry=globals opened ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
(forall a,~resume_record_cells cr a ->memory entry a=memory opened a) ->
frame_record child /\scratchStart<=w2n cr /\w2n cr+104<=w2n child /\w2n child+280<=w2n m /\
gas_cell entry child 112=panSem.Word m /\
(forall a,w2n m<=w2n a ->memory entry a=memory s a) /\
(forall a,w2n a<scratchStart ->memory entry a=memory s a) /\
(forall hp,heap_ptr_at s hp ->heap_ptr_at entry hp) /\
scratch_order(w2n cr)(globals entry) /\fresh_logs_above entry child (cr+n2w 103)%w.
Proof.
intros M (hp & fp & sp & (Hp & Fp & Sp) & Ord) Em Fr Ev Prev Ptr Room Before Msg Kind Open G C Keep.
change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp))in Sp.
rewrite Ptr in Sp;injection Sp as <-.
pose proof Ord as(_ & _ & Floor & Low & _).
assert(P:arena_pointers s hp fp m)by(exact(conj Hp(conj Fp Ptr))).
assert(Cont:continuation_word s)by(exists rec;exact Prev).
pose proof(returned_frame_open_length s opened ev m fp m _ _ M Ev Msg Fp Ptr Low (or_intror(N.le_refl _)) Room (load_cell_word s m 120) Open)as CodeRoom.
destruct(frame_open_separation s opened ev fp m _ (proj1 M) Ev Fp Ptr Floor Low Before Fr Open)as(c & [= <-] & Child & _).
pose proof(open_preserves_arenas s opened _ M (ex_intro _ hp(ex_intro _ fp(ex_intro _ m(conj P Ord)))) Open Logic.I)as Post.
destruct(opened_placed_stack s opened ev K m fp m _ _ M Em Ev Cont Kind Msg Fp Ptr Low(or_intror(N.le_refl _))Room(load_cell_word s m 120)CodeRoom Open Post)
as(cc & rc & [= <-] & _ & Cur & Bottom & Gap & _).
rewrite G,Cur in C;injection C as <-.
destruct(frame_open_disjoint_memory s opened ev K m fp m _ _ _ _ M Ev Cont Kind Msg Fp Ptr Low
(or_intror(N.le_refl _))Room(load_cell_word s m 120)CodeRoom(load_cell_word s m 40)(load_cell_word s m 48)Open)
as(ch & Preserve & [= <-] & _ & Cut & Cell & _).
destruct(opening_heap_frame s opened ev K m hp fp m _ M Em P Ord (or_intror(N.le_refl _)) Room CodeRoom Ev Cont Kind Msg Open)as(Ho & Heap & _).
assert(Above:forall a,w2n child<=w2n a ->memory entry a=memory opened a).
{ intros a A;apply Keep;intros(i & I & ->);rewrite frame_slot_offset in A by lia;lia. }
assert(High:forall a,w2n m<=w2n a ->memory entry a=memory s a).
{ intros a A;rewrite Above by lia;exact(Preserve Em a A). }
refine(conj Child(conj Bottom(conj Gap(conj Cut(conj _(conj High(conj _ _))))))).
- unfold gas_cell;rewrite Above;[exact Cell|rewrite frame_slot_offset by lia;lia].
- intros a A;rewrite Keep;[exact(Heap a A)|intros(i & I & ->);rewrite frame_slot_offset in A by lia;lia].
- split.
2:{ split.
- destruct(frame_open_operand_stack s opened ev K m fp m _ _ M Em Ev Cont Kind Msg Fp Ptr Low
(or_intror(N.le_refl _))Room(load_cell_word s m 120)CodeRoom Open)
as(ch & cr0 & base & [= <-] & _ & C0 & (fp0 & sp0 & F0 & S0 & Ord0 & Limit0) & _).
rewrite Cur in C0;injection C0 as <-.
rewrite G;exists fp0,sp0;auto.
- destruct(opened_child_handle_layout s opened ev K m fp m(ValWord child) M Ev Cont Kind Msg Fp Ptr
Floor Low ltac:(destruct Ord as(_ & _ & _ & _ & Ceiling & _);exact Ceiling) Open)
as(ch & cr0 & [= <-] & _ & C0 & _ & _ & Fresh).
rewrite Cur in C0;injection C0 as <-.
apply(fresh_log_fields_memory_frame opened entry child _ Child Fresh).
intros cell Later;apply Keep;intros(i & I & ->);rewrite !frame_slot_offset in Later by lia;lia. }
intros q H;unfold heap_ptr_at in *;rewrite Hp in H;injection H as <-;rewrite G;exact Ho.
Qed.
Lemma entry_tables (pre opened entry:S) child bs pl rows n bo arr tx log builder msg fence first:
mapped pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->
evaluate(function_body guestFn_frame_open,pre)=(Some(panSem.Return(ValWord child)),opened) ->
globals entry=globals opened ->
(forall a,w2n a<scratchStart ->memory entry a=memory pre a) ->
indexed_transfer_tables pre bs pl rows n bo arr tx log builder msg fence first ->
switch_heap pre entry bs tx msg fence first /\
indexed_transfer_tables entry bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals entry)(strlit "journal")=FLOOKUP(globals pre)(strlit "journal").
Proof.
intros M D B Open G Low (R & Ix & Fld & Links).
pose proof R as(hp & old & fresh & warm & Ptr & Al & Lim & _ & _ & _ & Size & High & Bs & _).
change(w2n hp<=scratchStart)in Lim.
assert(K:forall key,List.In key registered_handler_keys ->FLOOKUP(globals entry)key=FLOOKUP(globals pre)key).
{ intros key I.
pose proof(proj1(forallb_forall _ _)opening_registered key I)as Q;apply andb_true_iff in Q as[C Check].
rewrite G,(run_keeps_key key _ C (function_body guestFn_frame_open,pre) (proj1 M) Check _ _ Open);reflexivity. }
assert(L:forall a,w2n a+8<=scratchStart ->memory entry a=memory pre a)by(intros;apply Low;lia).
assert(Frame:table_heap_frame pre entry hp hp).
{ constructor.
- exact Ptr.
- unfold heap_ptr_at;rewrite (K _ (or_introl eq_refl));exact Ptr.
- exact Al.
- exact(conj(N.le_refl _)Lim).
- exact(K _ (or_intror(or_introl eq_refl))).
- exact(K _ (or_intror(or_intror(or_introl eq_refl)))).
- exact D.
- exact B.
- intros;apply L;lia. }
pose proof(indexed_table_heap_frame pre entry _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)as Tables.
split.
- split;[intros owns Rt;exact(runtime_tables_heap_frame pre entry _ _ _ _ _ _ Rt D B K L)|split].
+ intros i I;apply L;rewrite frame_slot_offset by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
+ destruct Tables as(_ & _ & _ & Post);split;apply Post;cbn[Qz89e.tx_rows List.In];tauto.
- split;[exact Tables|].
+ assert(Check:call_global_check (strlit "journal")(preserves_key (strlit "journal") 10)(function_body guestFn_frame_open)=true)
by(vm_compute;reflexivity).
rewrite G,(full_globals_sound _ _ (preserves_key_sound _ 10) _ Check pre opened _ (proj1 M) Open);reflexivity.
Qed.

Lemma frame_start_cheap(entry:S):code entry=guest_table ->
(forall p,reached start_body entry prologue p ->state_frame p=state_frame entry ->cheap_destroys prologue p) ->cheap_destroys start_body entry.
Proof.
intros C All.
refine(cheap_lexical [strlit "frame_prologue"] start_body entry C ltac:(vm_compute;reflexivity) _).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(prologue_walk entry x c args L Here)as(E & ->).
pose proof(lreach_reached _ _ _ _ L)as Rx.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=prologue)by(rewrite(Qz125c.entry_body x _ _ _ _ _(path_code _ _ C _ _ Rx)En);reflexivity).
subst b;exact(All _ Ry E).
Qed.
(** What the child sees of the message, for any kind *)
Definition open_facts (z x:S)m child:=
mapped x /\active_child x child /\frame_record child /\gas_cell x child 112=panSem.Word m /\
(forall a,w2n m<=w2n a ->memory x a=memory z a) /\(forall a,w2n a<scratchStart ->memory x a=memory z a) /\
(forall hp,heap_ptr_at z hp ->heap_ptr_at x hp) /\
exists op opened,state_frame op=state_frame z /\mapped op /\evaluate(function_body guestFn_frame_open,op)=(Some(panSem.Return(ValWord child)),opened) /\globals x=globals opened.
Theorem open_cheap(z:S)m kd ev rec:mapped z ->has_word z(strlit "cm")m ->has_word z(strlit "kind")kd ->scalar_locals z(strlit "csnap"::resume_args) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
guest_arenas z ->empty_word z ->frame_record ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
(forall p child,reached open_target z prologue p ->open_facts z p m child ->cheap_destroys prologue p) ->cheap_destroys open_target z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before All.
refine(cheap_lexical [strlit "frame_start"] open_target z (proj1 M) ltac:(vm_compute;reflexivity) _).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(open_walk z x m kd ev rec c args M Cm Kind Sc Ev Cur L Here)
as(op & opened & child & cr & Path & E & Msg & Tag & Open & Mx & G & -> & Act & C & _ & _ & Keep).
assert(Mop:mapped op)by(change(mapped(state_frame op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(open_geometry op opened x m kd ev rec child cr Mop
ltac:(change(guest_arenas(state_frame op));now rewrite E)
ltac:(unfold empty_word;rewrite Ge;exact Em) Fr
ltac:(rewrite Ge;exact Ev) ltac:(rewrite Ge;exact Cur) ltac:(rewrite Ge;exact Ptr)
Room Before Msg Tag Open G C Keep)
as(Fc & _ & _ & _ & Link & Upper & Lower & Hp & _).
rewrite Me in Upper,Lower;unfold heap_ptr_at in Hp;rewrite Ge in Hp.
pose proof(lreach_reached _ _ _ _ L)as Rx.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Rx Here En)as Ry.
assert(B:b=start_body)by(rewrite(Qz125c.entry_body x _ _ _ _ _(proj1 Mx)En);reflexivity).
subst b;apply frame_start_cheap;[exact(proj1 Mx)|].
intros p Rp Ep.
change(state_frame p=state_frame x)in Ep.
refine(All p child(reached_trans _ _ _ _ _ _ Ry Rp) _).
pose proof(f_equal globals Ep:globals p=globals x)as Gp.
pose proof(f_equal memory Ep:memory p=memory x)as Mp.
split;[change(mapped(state_frame p));rewrite Ep;exact Mx|].
split;[unfold active_child;rewrite Gp;exact Act|split;[exact Fc|]].
split;[unfold gas_cell;rewrite Mp;exact Link|].
split;[rewrite Mp;exact Upper|split;[rewrite Mp;exact Lower|]].
split;[unfold heap_ptr_at;rewrite Gp;exact Hp|].
exists op,opened;repeat split;try assumption;try exact(proj1 Mop);try exact(proj2 Mop);now rewrite Gp.
Qed.
Lemma quad_same(D:word 64->Prop)(f g:word 64->word_lab 64)a st1 st2:(forall j,j<4 ->g(a+n2w(8*j))%w=f(a+n2w(8*j))%w) ->
mem_load(Comb[One;One;One;One])a D g st1=mem_load(Comb[One;One;One;One])a D f st2.
Proof.
intros H.
assert(E0:g a=f a)by(pose proof(H 0 ltac:(lia))as Z;change(8*0)with 0 in Z;rewrite !(proj1 WORD_ADD_0)in Z;exact Z).
pose proof(H 1 ltac:(lia))as E1;pose proof(H 2 ltac:(lia))as E2;pose proof(H 3 ltac:(lia))as E3.
change(8*1)with 8 in E1;change(8*2)with 16 in E2;change(8*3)with 24 in E3.
assert(A2:(a+n2w 8+n2w 8)%w=(a+n2w 16)%w)by(rewrite <-WORD_ADD_ASSOC;reflexivity).
assert(A3:(a+n2w 16+n2w 8)%w=(a+n2w 24)%w)by(rewrite <-WORD_ADD_ASSOC;reflexivity).
assert(Quad:forall st h,mem_load(Comb[One;One;One;One])a D h st=
if classical_dec(pred_set.IN a D)then if classical_dec(pred_set.IN(a+n2w 8)%w D)then if classical_dec(pred_set.IN(a+n2w 16)%w D)then if classical_dec(pred_set.IN(a+n2w 24)%w D)then
Some(RStruct[Val(h a);Val(h(a+n2w 8)%w);Val(h(a+n2w 16)%w);Val(h(a+n2w 24)%w)]) else None else None else None else None).
{ intros st h;unfold mem_load.
assert(B:(bytes_in_word*n2w 1)%w=(n2w 8:word 64))by reflexivity.
destruct(List.length st);cbn[mem_load_f size_of_sh_with_ctxt];rewrite ?B,?A2,?A3;repeat destruct(classical_dec _);reflexivity. }
now rewrite !Quad,E0,E1,E2,E3.
Qed.
(** A message without a transfer: no destroy at all *)
Theorem open_quiet_cheap(z:S)m kd ev rec:mapped z ->has_word z(strlit "cm")m ->has_word z(strlit "kind")kd ->scalar_locals z(strlit "csnap"::resume_args) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
guest_arenas z ->empty_word z ->frame_record ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
memaddrs z(m+n2w 136)%w ->quiet_transfer z m ->cheap_destroys open_target z.
Proof.
intros M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before Dm (flag & Flag & Q).
refine(open_cheap z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Before _).
intros p child R (Mp & Act & Fc & Link & Upper & _).
assert(D:memaddrs p=memaddrs z)by exact(reached_domain _ _ _ _ R).
refine(quiet_prologue_destroys p child m (proj1 Mp) Act _ Link ltac:(rewrite D;exact Dm) _).
{ exact(frame_record_slot_domain p child Mp Fc 112 ltac:(lia) ltac:(reflexivity)). }
exists flag;split.
- unfold gas_cell in *;rewrite Upper;[exact Flag|rewrite frame_slot_offset by lia;lia].
- destruct Q as[->|Q];[now left|right].
rewrite D;refine(eq_trans(quad_same _ _ _ _ _ _ _)Q).
intros j J;rewrite <-WORD_ADD_ASSOC,word_add_n2w;apply Upper;rewrite frame_slot_offset by lia;lia.
Qed.
(** A message with a transfer *)
Section Pins.
Context (cacheTag:storage_pin).
Theorem open_site_cheap ws kb X input ctxt s0 k lower (z:S)m kd ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start open_target z ->late_run lower open_target z ->
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
has_word z(strlit "cm")m ->has_word z(strlit "kind")kd ->scalar_locals z(strlit "csnap"::resume_args) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
guest_arenas z ->empty_word z ->frame_record ev ->FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) ->w2n m+176<=dimword 64 ->w2n m<=w2n ev ->
pinned_bundle cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->
indexed_transfer_tables z bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals z)(strlit "journal")=Some(ValWord log) ->
gas_cell z m 16=panSem.Word sender ->gas_cell z m 32=panSem.Word recipient ->
readable_key bs tx msg fence first z sender ->readable_key bs tx msg fence first z recipient ->
cheap_destroys open_target z.
Proof.
intros D start builder U P Site Late Work Before After Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low Bundle Tbl Journal From To Sender Recipient.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(open_cheap z m kd ev rec M Cm Kind Sc Ev Cur Ar Em Fr Ptr Room Low _).
intros p child R (Mp & Act & Fc & Link & Upper & Lower & Hp & op & opened & E & Mop & Open & G).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
assert(De:memaddrs p=memaddrs z)by exact(reached_domain _ _ _ _ R).
assert(Be:be p=be z)by exact(reached_byte_order _ _ _ _ R).
assert(Dop:memaddrs op=memaddrs z)by exact(f_equal memaddrs E).
assert(Bop:be op=be z)by exact(f_equal be E).
assert(Top:indexed_transfer_tables op bs pl rows n bo arr tx log builder msg fence first).
{ refine(indexed_transfer_tables_same_data z op _ _ _ _ _ _ _ _ _ _ _ _ _ Dop Bop Tbl);unfold memory_globals;now rewrite Ge,Me. }
destruct(entry_tables op opened p child bs pl rows n bo arr tx log builder msg fence first Mop
(eq_trans De(eq_sym Dop))(eq_trans Be(eq_sym Bop)) Open G ltac:(rewrite Me;exact Lower) Top)as(Switch & Te & J).
assert(Pass:preserves_reservations z p bs tx msg fence first).
{ exact(preserve_reservations_trans z op p _ _ _ _ _ (preserve_reservations_frame z op _ _ _ _ _ E)(proj1 Switch)). }
pose proof(proj1 Tbl)as(hp & old & fresh & warm & H & Al & Lim & _).
change(w2n hp<=scratchStart)in Lim.
assert(Placed:pinned_bundle cacheTag p bs pl rows n bo arr tx log buf msg fence first ws kb X).
{ refine(world_bundle cacheTag z p hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H (Hp hp H) Al
(conj(N.le_refl _)Lim) De Be _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)creation_open_global_check key I0)as Pq;apply andb_true_iff in Pq as[Cl B].
rewrite G,(run_keeps_key _ _ Cl (function_body guestFn_frame_open,op) (proj1 Mop) B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0;apply Lower;lia. }
assert(Cells:forall i,i<176 ->gas_cell p m i=gas_cell z m i).
{ intros i I;unfold gas_cell;apply Upper;rewrite frame_slot_offset by lia;lia. }
exact(prologue_destroys cacheTag buf ws X kb input ctxt s0 k lower p child m bs pl rows n bo arr tx log msg fence first sender recipient
D U P (reached_trans _ _ _ _ _ _ Site R) Work Placed (late_reached _ _ _ _ _ Late R) Act Fc Link Te
ltac:(rewrite J,Ge;exact Journal) (eq_trans(Cells 16 ltac:(lia))From) (eq_trans(Cells 32 ltac:(lia))To)
(readable_reserved _ _ _ _ _ _ _ (readable_key_keep z p _ _ _ _ _ sender Pass Sender))
(readable_reserved _ _ _ _ _ _ _ (readable_key_keep z p _ _ _ _ _ recipient Pass Recipient))).
Qed.
End Pins.
End Qz41dc.

Module Qz41dd.
Import byte.
Import Qz1d87 Qz2285 Qz24d8 Qz10bb Qza1 Qz31e6 Qz3270 Qz2241 Qz3269 Qz327d Qz319a.
Import Qz1248 Qza14 Qz1974 Qz785 Qz248 Qz487 Qz505 Qz1e81 Qz1f62 Qz2585.
Import Qz1f63 Qz228d Qz1518 Qz45f Qz342 Qz9af Qzd1b Qzd02 Qz9b0 Qz483.
Import Qze13 Qz9fa Qz95a Qz375 Qz1ee3 Qz1dcb Qz327b Qzf20 Qz819 Qza01.
Import Qz84f Qz31ce Qz31cd Qza12 Qz2586 Qz2e0e Qz40c7 Qz4126 Qz40f9.
Import Qz40fa Qzda6 Qz18e Qzddd Qz2d2 Qzf0c Qz4ae Qzecf Qz1c65 Qz13c4 Qz4fb.
Import Qz23b6 Qzdfe Qz31d4 Qz3169 Qz2438 Qz2440 Qz243a Qz29db Qz23fd Qz1f5e.
Import Qzd77 Qz788 Qz13c3 Qz2d0 Qzd6c Qz377 Qz1ee4 Qz130e Qz30b1 Qz31e1.
Import Qz30ca Qz31cf Qz32a4 Qz32a5 Qz32a6 Qz32a7 Qz30e6 Qz89e Qz3bd6.
Import Qz403e Qz40c6 Qz822 Qz1f79 Qz290b Qz257 Qz125c Qz12dc Qz2629 Qz2587.
Import Qz1dd Qzf02 Qz258 Qz789 Qz30f Qz9d Qz9c Qz1029 Qz31d6 Qz31ca Qz2452 Qz23ba.
Import Qzaf Qz419d Qz41b8 Qz403f Qz40c8 Qz21d6 Qze05 Qz2ce Qzf6e Qzf6a.
Import Qze08 Qz1d1 Qz34d MessageFields Qzb0 Qz36b Qz1db Qz250 Qzb4 Qz6f Qzeb Qz4cf Qz4d4.
Import Qzc4 Qz11.
Import asm.
Import Classical.
Import HostMemory.
Import Qz235d Qz22cc Qz241f Qz2416 Qz2412 Qz2423 Qz2427 Qz235e Qz240a Qz2448 Qz1a70.
Import Qzd6e Qz12c Qz1cc8 Qz2f82 Qz2f12 Qz2f08 Qz2f83 Qz2f81 Qz1f43 Qz13e3 Qz45e Qz200.
Import Qze0d Qzd9f Qz26 Qz118c Qz1eda Qz1f41 Qz95b Qz2ef Qz2f2a Qz7ca Qz1d0 Qza0.
Import Qz2fa6 Qz1e3 Qz1a68 Qz1d85 Qz1197 Qz15 Qz1a0 Qz209 Qz9b.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import Qzd Qzf Qzb Qz8a Qzb1 Qz17d Qz162 Qz17b Qz17c Qz17e Qz17f.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qz136 Qz1e Qz96 Qz41b5 Qz972 Qz27c Qz982 Qz8e Qze07 Qze09 Qze06.
Import Qz169d Qz169b Qz4f7 Qz277 Qzf6b Qz27b Qz27d Qz37e Qzf70 Qz2d4 Qz1d8.
Import Qz196e Qz21d7 Qzf05 Qzf69 Qzee1 Qz41dc.

Import Qz4f7 Qz277 Qzf6b Qz27b Qz27d Qz37e Qzf70 Qz2d4 Qz1d8 Qz196e Qz21d7 Qzf05 Qzf69 Qzee1 Qz41dc.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation child_body:=(function_body guestFn_start_child).
Local Abbreviation message_site:=Qze08.child_msg_site.
(** * From the entry of generic_call to start_child, on the path to the call *)
Lemma lexical_marker (s x:S)k f g q c a h:
code s=guest_table ->FLOOKUP guest_table f=Some([],(panLang.Return(Var Global g),One)) ->f<>h ->
lreach(DecCall k One f [] q)s c x ->calls_here c h a ->
exists v z,FLOOKUP(globals s)g=Some v /\z=set_var k v(set_locals(locals s)(set_locals FEMPTY(dec_clock s))) /\lreach q z c x /\reached(DecCall k One f [] q)s q z.
Proof.
intros C Fn Ne L Here.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & _)|(b & ls & rt & v & z & Entry & Run & Shape & Ty & Tail)].
{ cbn in Here;destruct Here as[E _];congruence. }
assert(Step:reached(DecCall k One f [] q)s q(set_var k v(set_locals(locals s)z)))by
exact(reached_child _ _ _ _ _ _ (reached_root _ _)(continuation_run _ _ _ _ _ s _ _ _ _ _ Entry Run Shape Ty)).
destruct Entry as(vs & Args & Look & _);injection Args as <-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(FLOOKUP _ _)eqn:E in Run;try discriminate Run.
destruct(_<=?_)in Run;[injection Run as <- <-|discriminate Run].
eexists _,_;split;[exact E|split;[reflexivity|split;[exact Tail|exact Step]]].
Qed.
Definition message_tail:prog 64:=match snd depth_parts with Dec _ _ _ b=>b|_=>panLang.Skip end.
Definition data_exp:exp 64:=match snd depth_parts with Dec _ _ e _=>e|_=>panLang.Const(n2w 0) end.
Example message_shape:snd depth_parts=Dec(strlit "call_data")One data_exp message_tail /\
message_tail=DecCall(strlit "child_mark")One(strlit "scratch_mark")[](DecCall(strlit "child_mem_mark")One(strlit "frame_mem_mark")[]message_site) /\
hasc(strlit "start_child")depth_test=false /\hasc(strlit "start_child")clear_at_call=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem generic_walk (s x:S)c a ev empty:code s=guest_table ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
lreach begin_generic s c x ->calls_here c(strlit "start_child")a ->
exists v,reached begin_generic s message_site v /\lreach message_site v c x /\same_slots transfer_keys s v /\globals v=globals s /\
(forall q,(forall off,List.In off [144;152;216] ->q<>(ev+n2w off)%w) ->memory v q=memory s q).
Proof.
intros Code Ev Empty L Here.
destruct message_shape as(S1 & S2 & N1 & N2).
pose proof(reached_root begin_generic s) as Root;rewrite begin_generic_shape in L;change(reached begin_generic s (Dec(strlit "empty") One (Var Global(strlit "evm_empty")) (Seq clear_at_call (Dec(strlit "msg") One (gas_load(strlit "ev")112) depth_target))) s) in Root.
destruct(lreach_dec_inv _ _ _ _ _ _ _ L)as[(-> & _)|(e & Read & _ & L1)];[contradiction Here|].
change(FLOOKUP(globals s)(strlit "evm_empty")=Some e) in Read;rewrite Empty in Read;injection Read as <-.
set(y0:=set_var(strlit "empty")(ValWord empty)s) in *.
assert(At:=reached_child _ _ _ _ _ _ Root (dec_run (strlit "empty") One (Var Global(strlit "evm_empty")) _ s (ValWord empty) Empty eq_refl)).
destruct(lreach_seq_inv _ _ _ _ _ L1)as[(-> & _)|[Bad|(y & Clear & L2)]];[contradiction Here|exfalso;exact(no_call_reach _ _ _ _ _ _ Bad Here N2)|].
assert(Local:has_word y0(strlit "empty")empty) by(unfold y0,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(clear_at_call_frame y0 y ev empty Code Local Ev Empty Clear) as(G & Foot).
assert(AtY:=reached_child _ _ _ _ _ _ At (seq_right_run _ _ _ _ Clear)).
destruct(lreach_dec_inv _ _ _ _ _ _ _ L2)as[(-> & _)|(vm & V & _ & L3)];[contradiction Here|].
destruct(Qz1ba.read_one_scalar _ _ _ V) as([msg] & ->).
set(u:=set_var(strlit "msg")(ValWord msg)y) in *.
pose proof(reached_child _ _ _ _ _ _ AtY (dec_run (strlit "msg") One (gas_load(strlit "ev")112) _ y (ValWord msg) V eq_refl)) as Du.
change(lreach(Seq depth_test (snd depth_parts))u c x)in L3.
destruct(lreach_seq_inv _ _ _ _ _ L3)as[(-> & _)|[Bad|(mid & Guard & L4)]];[contradiction Here|exfalso;exact(no_call_reach _ _ _ _ _ _ Bad Here N1)|].
destruct(success_depth_test _ _ Guard) as(-> & _).
pose proof(reached_child _ _ _ _ _ _ Du (seq_right_run _ _ _ _ Guard))as Dr.
change(reached begin_generic s(snd depth_parts)u)in Dr;rewrite S1 in L4,Dr.
destruct(lreach_dec_inv _ _ _ _ _ _ _ L4)as[(-> & _)|(cd & Vc & Sc & L5)];[contradiction Here|].
pose proof(reached_child _ _ _ _ _ _ Dr (dec_run _ _ _ _ _ _ Vc Sc))as Dt.
rewrite S2 in L5,Dt.
set(w0:=set_var(strlit "call_data")cd u)in *.
assert(C0:code w0=guest_table)by exact(path_code _ _ Code _ _ Dt).
destruct(lexical_marker w0 x (strlit "child_mark")(strlit "scratch_mark")(strlit "scratch_ptr") _ c a (strlit "start_child") C0 ltac:(vm_compute;reflexivity) ltac:(intro Bad;discriminate Bad) L5 Here)as(v1 & w1 & _ & E1 & L6 & R6).
assert(C1:code w1=guest_table)by(rewrite E1;exact C0).
destruct(lexical_marker w1 x (strlit "child_mem_mark")(strlit "frame_mem_mark")(strlit "frame_mem_ptr") _ c a (strlit "start_child") C1 ltac:(vm_compute;reflexivity) ltac:(intro Bad;discriminate Bad) L6 Here)as(v2 & w2 & _ & E2 & L7 & R7).
exists w2;split;[exact(reached_trans _ _ _ _ _ _ Dt(reached_trans _ _ _ _ _ _ R6 R7))|split;[exact L7|]].
split;[|split].
- intros key Member.
assert(Other:framed key clear_at_call=true /\key<>strlit "msg" /\key<>strlit "empty" /\key<>strlit "call_data" /\key<>strlit "child_mark" /\key<>strlit "child_mem_mark").
{ destruct Member as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];repeat split;discriminate ||reflexivity. }
destruct Other as(Fk & K1 & K2 & K3 & K4 & K5).
rewrite E2,E1;unfold w0,u;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE.
do 4(destruct(decide _)as[Bad|];[congruence|]).
rewrite(framed_sound key clear_at_call Fk y0 y None Clear Logic.I).
unfold y0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- rewrite E2,E1;exact G.
- intros q Away;rewrite E2,E1;exact(Foot q Away).
Qed.
Lemma message_slot (m:word 64)i:ordinaryDomain m ->w2n m+176<=2965299200 ->i<176 ->i mod 8=0 ->ordinaryDomain(m+n2w i)%w.
Proof.
intros Dm Hi Fit Mod;pose proof(ordinary_aligned_cell m Dm)as Al;apply aligned_iff in Al;change (w2n m mod 8=0) in Al.
assert(Low:2701131776<=w2n m).
{ apply pan_globalsProof.in_addresses in Dm as(j & E & B);change(j<3888119741)in B;change(m=(n2w sourceBase+n2w j*n2w 8)%w)in E.
rewrite E,word_mul_n2w,word_add_n2w,w2n_n2w;change(2701131776<=(2701131776+j*8) mod 18446744073709551616);rewrite N.mod_small by lia;lia. }
pose proof (frame_slot_offset m i ltac:(change (dimword 64) with 18446744073709551616;lia)) as Addr.
apply pan_globalsProof.in_addresses;exists ((w2n m+i-sourceBase)/8);split.
- change ((m+n2w i)%w=(n2w sourceBase+n2w ((w2n m+i-sourceBase)/8)*n2w 8)%w).
rewrite word_mul_n2w,word_add_n2w;rewrite <-(n2w_w2n (m+n2w i)%w) at 1;rewrite Addr;f_equal;unfold sourceBase;lia.
- change ((w2n m+i-2701131776)/8<3888119741);lia.
Qed.
Theorem message_walk (v x:S)c a ev sp fp:
mapped v ->FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->frame_record ev ->
lreach message_site v c x ->calls_here c(strlit "start_child")a ->
exists m,reached message_site v c x /\c=panLang.Call(Some(None,None))(strlit "start_child")a /\
a=[local_arg "cm";panLang.Const(n2w 1);local_arg "child_mark";local_arg "child_mem_mark";local_arg "new_account_charged";local_arg "out_start";local_arg "out_size";panLang.Const(n2w 0)] /\
has_word x(strlit "cm")m /\w2n fp<=w2n m /\w2n m+176<=w2n sp /\globals x=globals v |+ (strlit "scratch_ptr",ValWord m) /\
transfer_arguments v x m /\(quiet_generic_arguments v ->quiet_transfer x m) /\(memaddrs x m /\memaddrs x(m+n2w 136)%w) /\
(forall q,w2n q<w2n fp \/w2n sp<=w2n q ->memory x q=memory v q).
Proof.
intros M E Sp Fp Ord Side Fr L Here.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(lreach_reached _ _ _ _ L)as Visit.
unfold Qze08.child_msg_site,begin_generic in L;rewrite actual_child_binding in L.
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ L)as[(-> & _)|(b & ls & rt & val & t & Entry & Body & Shape & Ty & Tail)].
{ cbn in Here;destruct Here as[E0 _];discriminate E0. }
pose proof Entry as(vs & Args & Fn & _);rewrite(proj1 M)in Fn.
destruct(child_entry_arguments(dec_clock v) vs b ls rt Fn)as(-> & gas & bank & Typed).
set(en:=set_locals ls(dec_clock v))in *.
destruct(child_message_globals en t fp sp val (proj1 M) Sp Fp Ord Body)as(m & -> & Low & High & Globals).
destruct(constructed_child_message_footprint en t fp sp gas bank (ValWord m)
(proj1 M) Sp Fp Ord Typed Body)as(region & Above & Limit & Outside).
destruct(child_message_inherits_access en t ev fp sp gas bank (ValWord m) (proj1 M) E Sp Fp Ord Side ltac:(change(dimword 64)with 18446744073709551616;lia) Typed Body)
as(m1 & [= <-] & Valid & _).
pose proof(generic_child_addresses v t vs ls rt fp sp gas bank m (proj1 M) Args Fn Sp Fp Ord Typed Body)as Addr.
unfold launch_tail in Tail.
destruct(lreach_seq_inv _ _ _ _ _ Tail)as[(-> & _)|[In|(z & _ & In)]].
{ contradiction Here. }
2:{ exfalso;refine(no_call_reach (strlit "start_child") _ _ _ _ _ In Here _);reflexivity. }
destruct(plain_call(Some(None,None)) (strlit "start_child") _ _ _ _ Logic.I In)as(-> & ->).
destruct Here as[_ <-].
exists m;split;[exact Visit|split;[reflexivity|split;[reflexivity|]]].
split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
refine(conj Low(conj High(conj Globals(conj Addr(conj _(conj _ _)))))).
- intro Q;exact(constructed_generic_quiet v t vs ls rt fp sp gas bank m (proj1 M) Q Args Fn Sp Fp Ord Typed Body).
- assert(Dt:memaddrs t=ordinaryDomain).
{ destruct(evaluate_invariants _ _ _ _ Body)as(Dx & _);rewrite Dx;exact(proj2 M). }
split;[change(memaddrs t m);rewrite Dt,<-(proj2 M);exact Valid|].
change(memaddrs t(m+n2w 136)%w);rewrite Dt;apply message_slot;[rewrite <-(proj2 M);exact Valid|lia|lia|reflexivity].
- intros q H;apply Outside;unfold outside_allocation;lia.
Qed.
End Qz41dd.

Module Qz41de.
Import byte.
Import Qz1d87 Qz2285 Qz24d8 Qz10bb Qza1 Qz31e6 Qz3270 Qz2241 Qz3269 Qz327d Qz319a.
Import Qz1248 Qza14 Qz1974 Qz785 Qz248 Qz487 Qz505 Qz1e81 Qz1f62 Qz2585.
Import Qz1f63 Qz228d Qz1518 Qz45f Qz342 Qz9af Qzd1b Qzd02 Qz9b0 Qz483.
Import Qze13 Qz9fa Qz95a Qz375 Qz1ee3 Qz1dcb Qz327b Qzf20 Qz819 Qza01.
Import Qz84f Qz31ce Qz31cd Qza12 Qz2586 Qz2e0e Qz40c7 Qz4126 Qz40f9.
Import Qz40fa Qzda6 Qz18e Qzddd Qz2d2 Qzf0c Qz4ae Qzecf Qz1c65 Qz13c4 Qz4fb.
Import Qz23b6 Qzdfe Qz31d4 Qz3169 Qz2438 Qz2440 Qz243a Qz29db Qz23fd Qz1f5e.
Import Qzd77 Qz788 Qz13c3 Qz2d0 Qzd6c Qz377 Qz1ee4 Qz130e Qz30b1 Qz31e1.
Import Qz30ca Qz31cf Qz32a4 Qz32a5 Qz32a6 Qz32a7 Qz30e6 Qz89e Qz3bd6.
Import Qz403e Qz40c6 Qz822 Qz1f79 Qz290b Qz257 Qz125c Qz12dc Qz2629 Qz2587.
Import Qz1dd Qzf02 Qz258 Qz789 Qz30f Qz9d Qz9c Qz1029 Qz31d6 Qz31ca Qz2452 Qz23ba.
Import Qzaf Qz419d Qz41b8 Qz403f Qz40c8 Qz21d6 Qze05 Qz2ce Qzf6e Qzf6a.
Import Qze08 Qz1d1 Qz34d MessageFields Qzb0 Qz36b Qz1db Qz250 Qzb4 Qz6f Qzeb Qz4cf Qz4d4.
Import Qzc4 Qz11.
Import asm.
Import Classical.
Import HostMemory.
Import Qz235d Qz22cc Qz241f Qz2416 Qz2412 Qz2423 Qz2427 Qz235e Qz240a Qz2448 Qz1a70.
Import Qzd6e Qz12c Qz1cc8 Qz2f82 Qz2f12 Qz2f08 Qz2f83 Qz2f81 Qz1f43 Qz13e3 Qz45e Qz200.
Import Qze0d Qzd9f Qz26 Qz118c Qz1eda Qz1f41 Qz95b Qz2ef Qz2f2a Qz7ca Qz1d0 Qza0.
Import Qz2fa6 Qz1e3 Qz1a68 Qz1d85 Qz1197 Qz15 Qz1a0 Qz209 Qz9b.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panProps.
Import Ast.
Import Qzd Qzf Qzb Qz8a Qzb1 Qz17d Qz162 Qz17b Qz17c Qz17e Qz17f.
Import Base.
Import words alignment.
Import lemmas.
Import panSem.
Import SourceSemantics Parameters.
Import Qz136 Qz1e Qz96 Qz41b5 Qz972 Qz27c Qz982 Qz8e Qze07 Qze09 Qze06.
Import Qz169d Qz169b Qz4f7 Qz277 Qzf6b Qz27b Qz27d Qz37e Qzf70 Qz2d4 Qz1d8.
Import Qz196e Qz21d7 Qzf05 Qzf69 Qzee1 Qz41dc.

Import Qz4f7 Qz277 Qzf6b Qz27b Qz27d Qz37e Qzf70 Qz2d4 Qz1d8 Qz196e Qz21d7 Qzf05 Qzf69 Qzee1 Qz41dc.
Import Qz41dd.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation child_body:=(function_body guestFn_start_child).
Local Abbreviation message_site:=Qze08.child_msg_site.
(** Only the scratch region and scratch_ptr differ *)
Lemma low_frame cacheTag (x z:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:
memaddrs z=memaddrs x ->be z=be x ->(forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals z)key=FLOOKUP(globals x)key) ->
(forall a,w2n a<scratchStart ->memory z a=memory x a) ->
w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
indexed_transfer_tables x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
pinned_bundle cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->
indexed_transfer_tables z bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
pinned_bundle cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X /\preserves_reservations x z bs tx msg fence first.
Proof.
intros D B G Low Before After (R & Ix & Fld & Links) Bundle.
pose proof R as(hp & old & fresh & warm & Ptr & Al & Lim & _).
change(w2n hp<=scratchStart)in Lim.
assert(K:forall key,List.In key registered_handler_keys ->FLOOKUP(globals z)key=FLOOKUP(globals x)key).
{ intros key I;apply G;intro E;subst key;repeat destruct I as[I|I];try contradiction I;discriminate I. }
assert(L:forall a,w2n a+8<=scratchStart ->memory z a=memory x a)by(intros;apply Low;lia).
assert(Hz:heap_ptr_at z hp)by(unfold heap_ptr_at;rewrite(K _(or_introl eq_refl));exact Ptr).
assert(Frame:table_heap_frame x z hp hp).
{ constructor.
- exact Ptr.
- exact Hz.
- exact Al.
- exact(conj(N.le_refl _)Lim).
- exact(K _ (or_intror(or_introl eq_refl))).
- exact(K _ (or_intror(or_intror(or_introl eq_refl)))).
- exact D.
- exact B.
- intros;apply L;lia. }
split;[exact(indexed_table_heap_frame x z _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)|split].
- refine(world_bundle cacheTag x z hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr Hz Al
(conj(N.le_refl _)Lim) D B _ Before After _ Bundle).
+ intros key I;apply G;intro E;subst key;repeat destruct I as[I|I];try contradiction I;discriminate I.
+ intros q _ Bound0;apply Low;lia.
- intros owns Rt;exact(runtime_tables_heap_frame x z _ _ _ _ _ _ Rt D B K L).
Qed.
(** * start_child of a call *)
Lemma child_binding_call (x:S)a b ls rt m:mapped x ->has_word x(strlit "cm")m ->
a=[local_arg "cm";panLang.Const(n2w 1);local_arg "child_mark";local_arg "child_mem_mark";local_arg "new_account_charged";local_arg "out_start";local_arg "out_size";panLang.Const(n2w 0)] ->
Qz1d0.entry_call x(strlit "start_child")a b ls rt ->
b=child_body /\has_word(set_locals ls(dec_clock x))(strlit "cm")m /\has_word(set_locals ls(dec_clock x))(strlit "kind")(n2w 1) /\scalar_locals(set_locals ls(dec_clock x))resume_args.
Proof.
intros M Cm -> Enter.
pose proof Enter as(vs & Args & Look & _).
split;[rewrite(Qz125c.entry_body x _ _ _ _ _(proj1 M)Enter);reflexivity|].
pose proof(start_scalar_inputs x vs b ls rt(proj1 M)Look)as Sc.
cbn[extra.OPT_MMAP eval local_arg]in Args;rewrite Cm in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),start_decl in Look;destruct(_ && _)%bool in Look;[injection Look as _ <- _|discriminate Look].
split;[reflexivity|split;[reflexivity|exact Sc]].
Qed.
Lemma prelude_no_call (e x:S)c f a:has_word e(strlit "kind")(n2w 1) ->lreach child_prelude(ordinary_entry e)c x ->calls_here c f a ->False.
Proof.
intros K L Here.
assert(V:eval(ordinary_entry e)(Var Local(strlit "kind"))=Some(ValWord(n2w 1))).
{ unfold ordinary_entry;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K. }
assert(Q:forall q u,lreach child_prelude(ordinary_entry e)q u ->(q=child_prelude \/q=panLang.Skip) /\u=ordinary_entry e).
{ intros q u R;induction R as[|p v q u R IH Down];[auto|].
destruct IH as[[->| ->] ->];[|inversion Down].
inversion Down;subst;split;[|reflexivity].
match goal with H:eval _ _=Some(ValWord ?w) |-_=>
assert(w=n2w 0)as -> by(cbn[eval]in H,V;rewrite V in H;cbn in H;injection H as <-;reflexivity) end.
right;reflexivity. }
destruct(Q c x L)as([-> | ->] & _);contradiction Here.
Qed.
Lemma start_one(e:S):code e=guest_table ->has_word e(strlit "kind")(n2w 1) ->
(reached child_body e open_target(ordinary_entry e) ->cheap_destroys open_target(ordinary_entry e)) ->cheap_destroys child_body e.
Proof.
intros C K All.
refine(cheap_lexical [strlit "destroy_storage";strlit "increment_nonce";strlit "frame_start"] child_body e C ltac:(vm_compute;reflexivity) _).
intros f c x args b ls rt N L Here En.
assert(St:start_calls c=true).
{ refine(calls_one_here _ _ _ _ Here _);unfold named in N;cbn[existsb List.map]in N |- *.
repeat rewrite orb_true_iff in N;repeat rewrite orb_true_iff;repeat rewrite bool_decide_spec in N |- *;intuition congruence. }
destruct(start_walk e x c L St)as[(In & _)|(z & Run & _ & Rz & In)].
{ contradiction(prelude_no_call e x c f args K In Here). }
rewrite(proj1(skip_create_prelude e K))in Run;injection Run as <-.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ (lreach_reached _ _ _ _ In) Here En)as Rb.
intros d Rd;exact(All Rz d(reached_trans _ _ _ _ _ _ Rb Rd)).
Qed.
(** The state at open_target of a call *)
Definition generic_open (g z:S)m ev rec:=
mapped z /\has_word z(strlit "cm")m /\has_word z(strlit "kind")(n2w 1) /\scalar_locals z(strlit "csnap"::resume_args) /\
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\
guest_arenas z /\empty_word z /\FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\w2n m+176<=dimword 64 /\w2n m<=w2n ev /\
memaddrs z(m+n2w 136)%w /\(quiet_generic_arguments g ->quiet_transfer z m) /\transfer_arguments g z m /\
(forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals z)key=FLOOKUP(globals g)key) /\
(forall q,w2n q<scratchStart ->memory z q=memory g q).
Theorem generic_cheap (g:S)ev rec sp:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
empty_word g ->guest_arenas g ->frame_record ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
(forall z m,reached begin_generic g open_target z ->generic_open g z m ev rec ->cheap_destroys open_target z) ->
cheap_destroys begin_generic g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side All.
pose proof Em as(empty & Empty).
pose proof Ar as(hp & fp & sp0 & (Hp & Fp & Sp0) & Ord).
rewrite Sp in Sp0;injection Sp0 as <-.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
pose proof(proj1 Fr)as Floor.
refine(cheap_lexical [strlit "start_child"] begin_generic g (proj1 M) ltac:(vm_compute;reflexivity) _).
intros f c x args b ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(generic_walk g x c args ev empty(proj1 M)Ev Empty L Here)as(v & Rv & Lv & Slots & Gv & Foot).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
pose proof Ord as(_ & Fl & Lo & Hi & _).
destruct(message_walk v x c args ev sp fp Mv ltac:(rewrite Gv;exact Ev) ltac:(rewrite Gv;exact Sp) ltac:(rewrite Gv;exact Fp) Hi Side Fr Lv Here)
as(m & Rx & _ & Ea & Cm & Low & High & Gx & Addr & Quiet & (Dm0 & Dm) & Keep).
pose proof(path_mapped _ _ _ _ Mv Rx)as Mx.
destruct(child_binding_call x args b ls rt m Mx Cm Ea En)as(-> & Ce & Ke & Se).
set(e:=set_locals ls(dec_clock x))in *.
pose proof(reached_trans _ _ _ _ _ _ Rv(entry_reached _ _ _ _ _ _ _ _ _ Rx Here En))as Re.
apply start_one;[exact(proj1 Mx)|exact Ke|intro Rz].
refine(All _ m(reached_trans _ _ _ _ _ _ Re Rz) _).
assert(Loc:forall key,key<>strlit "csnap" ->FLOOKUP(locals(ordinary_entry e))key=FLOOKUP(locals e)key).
{ intros key Ne;unfold ordinary_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
assert(Glob:globals(ordinary_entry e)=globals g |+ (strlit "scratch_ptr",ValWord m))by(change(globals x=globals g |+ (strlit "scratch_ptr",ValWord m));rewrite Gx,Gv;reflexivity).
assert(Gother:forall key,key<>strlit "scratch_ptr" ->FLOOKUP(globals(ordinary_entry e))key=FLOOKUP(globals g)key).
{ intros key Ne;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[Bad|_];[congruence|reflexivity]. }
split;[exact Mx|].
split;[unfold has_word;rewrite Loc by discriminate;exact Ce|].
split;[unfold has_word;rewrite Loc by discriminate;exact Ke|].
split.
{ intros key I;destruct(classic(key=strlit "csnap"))as[->|Ne].
- exists(n2w 0);unfold has_word,ordinary_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- destruct I as[<-|I];[congruence|destruct(Se key I)as(w & W);exists w;unfold has_word;rewrite(Loc key Ne);exact W]. }
split;[rewrite Gother by discriminate;exact Ev|].
split;[rewrite Gother by discriminate;exact Cur|].
split.
{ exists hp,fp,m;split.
- split;[rewrite Gother by discriminate;exact Hp|split;[rewrite Gother by discriminate;exact Fp|rewrite Glob,FLOOKUP_UPDATE;reflexivity]].
- destruct Ord as(B1 & B2 & B3 & B4 & B5 & H & F & _).
assert(Align:aligned 3 m=true).
{ apply ordinary_aligned_cell;rewrite <-(proj2 Mx);exact Dm0. }
unfold ordered_arenas;repeat split;assumption ||lia. }
split;[exists empty;rewrite Gother by discriminate;exact Empty|].
split;[rewrite Glob,FLOOKUP_UPDATE;reflexivity|].
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|]].
split;[exact Dm|].
split.
{ intro Q;exact(Quiet(quiet_arguments_at_binding g v Q(fun k I=>Slots k(or_intror(or_intror I))))). }
split.
{ intros a0 b0 A B;apply Addr;unfold has_word;rewrite Slots by(unfold transfer_keys;cbn;auto);assumption. }
split;[exact Gother|].
intros q Small;change(memory x q=memory g q);rewrite Keep by(left;lia);apply Foot.
intros off I E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia.
Qed.
(** Without a transfer *)
Theorem generic_quiet_cheap (g:S)ev rec sp:mapped g ->FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
empty_word g ->guest_arenas g ->frame_record ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
quiet_generic_arguments g ->cheap_destroys begin_generic g.
Proof.
intros M Ev Cur Em Ar Fr Sp Side Q.
refine(generic_cheap g ev rec sp M Ev Cur Em Ar Fr Sp Side _).
intros z m _ (Mz & Cm & Kd & Sc & Ez & Cz & Az & Emz & Pz & Room & Low & Dm & Qz & _).
exact(open_quiet_cheap z m(n2w 1)ev rec Mz Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Dm(Qz Q)).
Qed.
(** With a transfer *)
Section Pins.
Context (cacheTag:storage_pin).
Theorem generic_paid_cheap ws kb X input ctxt s0 k lower (g:S)ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start begin_generic g ->late_run lower begin_generic g ->
witness_cache_after_workspaces start ws ->w2n bs+80<=w2n log ->w2n log+journal_bytes<=w2n tx ->
FLOOKUP(globals g)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec) ->
empty_word g ->guest_arenas g ->frame_record ev ->FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n ev ->
pinned_bundle cacheTag g bs pl rows n bo arr tx log buf msg fence first ws kb X ->
indexed_transfer_tables g bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals g)(strlit "journal")=Some(ValWord log) ->
has_word g(strlit "caller")sender ->has_word g(strlit "to")recipient ->
readable_key bs tx msg fence first g sender ->readable_key bs tx msg fence first g recipient ->
cheap_destroys begin_generic g.
Proof.
intros D start builder U P Site Late Work Before After Ev Cur Em Ar Fr Sp Side Bundle Tbl Journal Caller To Sender Recipient.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Site)as M.
refine(generic_cheap g ev rec sp M Ev Cur Em Ar Fr Sp Side _).
intros z m R (Mz & Cm & Kd & Sc & Ez & Cz & Az & Emz & Pz & Room & Low & Dm & _ & Addr & Gother & Keep).
assert(Dz:memaddrs z=memaddrs g)by exact(reached_domain _ _ _ _ R).
assert(Bz:be z=be g)by exact(reached_byte_order _ _ _ _ R).
destruct(low_frame cacheTag g z bs pl rows n bo arr tx log buf msg fence first ws kb X Dz Bz Gother Keep Before After Tbl Bundle)as(Tz & Bdz & Pass).
destruct(Addr sender recipient Caller To)as(Cs & Cr).
exact(open_site_cheap cacheTag ws kb X input ctxt s0 k lower z m(n2w 1)ev rec bs pl rows n bo arr tx log buf msg fence first sender recipient
D U P(reached_trans _ _ _ _ _ _ Site R)(late_reached _ _ _ _ _ Late R)Work Before After Cm Kd Sc Ez Cz Az Emz Fr Pz Room Low Bdz Tz
ltac:(rewrite Gother by discriminate;exact Journal) Cs Cr
(readable_key_keep g z _ _ _ _ _ sender Pass Sender)(readable_key_keep g z _ _ _ _ _ recipient Pass Recipient)).
Qed.
End Pins.
End Qz41de.

Module Qz41df.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import HostMemory.
Import SourceSemantics.
Import ffi.
Import Base.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.


Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import Qz3269 Qz3169.
Import Qz1990 Qz20d3 Qz2448 Qz1a70 Qz2e78 Qz13eb Qz13e3 Qz1b30 Qz1f6e Qz136 Qz36a Qzfc5 Qz13b8 Qz1c59 Qz2ec8 Qz1c4a Qz2e75 Qz327d Qz31e6 Qz33c8 Qz33d1 Qz33ce Qz33cd Qz33d4 Qz3258 Qz2ec5 Qz30e6 Qz2f3e.
Import Qz2ec3 Qz2eee Qz304b.


Import Qz3cae.
Import Qz3772.

Import Qz18b7.
Import Qz1170.
Import Qz1197.
Import Qzf38.
Import Qz40c8 Qz403f Qz417f Qz4186.
Import Qz334e.
Import Qz3302 Qz32fb Qz2b8d Qz3300 Qz30e2 Qz3310.
Import BBCopy Qz30c.
Import Qz1e3 Qza0 Qz2faa.
Import Qz3349.
Import Qz3348.
Import Qz332e.
Import Qz32e3.
Import Qz265b.
Import Qzd80 Qz1f62 Qz20af Qz20b0 Qz1f71 Qzd77 Qzf1f Qz47c Qz47d Qzb Qz190f Qz474 Qz45e Qz200 Qz206 Qz207 Qzd9f Qz1923 Qz70 Qz1e Qz2c4 Qz2df Qz7ca Qz1928 Qz2008 Qz1ee8 Qz1b41 Qz1d0 Qza1 Qz3060 Qz31f3 Qz3216 Qz3043 Qz2ea6 Qz3212 Qz3217 Qz2ea5 Qz2eae Qz3040 Qz30e1 Qz31ec Qz3218 Qz31f1 Qz3050 Qz3052 Qz2db5 Qz18bb Qz1e33 Qz782 Qzf20 Qzf Qzd44 Qz15 Qz352 Qza01 Qz18b3.
Import Qz32bb Qz3020 Qz3292.
Import Qz208a Qz32da.
Import Qz32e0 Qz31a3 Qz31a2.
Import Qz334f Qz32ff Qz32e1 Qz9b Qz26 Qz20b7 Qz20b2 Qz2119 Qzf58 Qz2ef.
Import Qzd Qzd81 Qz3361 Qz3362 Qz3363 Qz3365 Qz3366 Qz3368 Qz336d Qz338a Qzd6c.
Import Qz338b Qz338c Qz13d6.
Import Qz2ea4.
Import Qz338d.




Import Qz9b Qz136.
Import Qz1b1a Qz1b20 Qz3019 Qz204d.
Import Qz2064 Qz475.


Import Qz1029.
Import Qz13ba Qz1f62.
Import Qz22 Qz1f Qz33d Qz47d Qz8a Qzf7a Qz7ad.
Import Qz351 Qzf63 Qz50f Qz1ebd Qzf5c.
Import Qzf61 Qzf62 Qz474 Qz18b3 Qz280 Qz2de Qz143.
Import Qz18bb Qz1011 Qz13b7 Qz13b6 Qz32e0.
Import Qz3081 Qz307d Qz3018 Qz3786 Qz3787 Qz3788 Qz1a98.
Import Qz2207 Qz1a99 Qz3017 Qz378d Qz1989 Qz3040 Qz378a.
Import Qz334f Qz3215 Qz338d Qz3541 Qz353f.
Import Qz353b Qz353c Qz378e.
Import Qz30c Qza01 Qz20e8.
Import Qz2744.
Import Qz20f6 Qz20f5 Qzd6c.
Import Qz20d7 Qz2746 Qz20cf Qz20d2 Qz20f2 Qz20ec Qz20f1.

Import Qz20bf.

Import Qzb.



Import Qzfa.

Import Qz207.
Import Qz1c19 Qz7cd Qz13d6.
Import Qz2083 Qz20d0 Qz120c Qz1b2b.
Import Qz1c25 Qz1bd9 Qz1c23 Qz1429 Qz4c7 Qz1c07 Qzf0e Qze74.
Import Qz1c2c Qz1c8c Qz1a0 Qz1ce7 Qzf30 Qzdff.
Import Qz2084 Qz1cb2 Qz45e Qz1ce8.
Import Qz20e4 Qz20b0 Qz20af Qz352 Qz121b Qz11e9 Qz199c Qz1928 Qz207e Qzf58 Qz274 Qz70 Qzc4 Qz1925 Qz774.
Import Qz274d Qzc46 Qz130e.
Import Qza02 Qz9b0 Qz9af Qz2c1 Qz1719 Qzcbd Qz9fb Qz342 Qz2e78 Qz846 Qz31a4.
Import Qz20b7 Qz20b2.

Import Qz2014 Qz12c Qzd Qz257 Qz4f8 Qz788 Qz125c Qz33e Qz2e6 Qz362 Qz37d Qz13c3 Qz96 Qz37c Qz13c4 Qzd9f Qz1eec Qz2010 Qzede Qz1cb9 Qz2012 Qz377 Qz483 Qz95b Qz2c4 Qz1ba0 Qz3ba Qz197c Qz2ef Qzeb Qz36b Qz78f Qz200a Qz2008 Qz1b4a Qz375 Qz1c62 Qz1ee8 Qz11bf Qzda3 Qzee1 Qz1dd Qz1b41 Qz95c Qz1930 Qz312 Qz1b3c Qz782 Qz1e3 Qz6f Qzda0 Qz1c64 Qz1b3b Qzee5 Qz13c7 Qz95d Qz1e2 Qzc7 Qz787.
Import Qz2faa Qz2f9a Qz209e Qz2098 Qz1f71 Qz45f Qz13e3 Qz2f9c Qz3049 Qz3024 Qz2f91 Qz2f99 Qz2fb3 Qz2fb4 Qz2fc5 Qz2fc9 Qz2f41 Qz2f43 Qz2f5c Qz2f80 Qz2f8d Qz2f8e.
Import Qz301f.
Import Qz31a5 Qz3020 Qz304a Qz2018 Qz1feb Qz780 Qz1f72 BBPc Qz201d BBJump BBSwap Qz2023 Qz2025 Qz2027 Qz2028 Qz202a BBCopy Qz2088 Qz208a Qzfc2 Qz1e33 Qz111c Qz13e8 Qz31a7 Qz31a8.
Import Qz3ba0 Qz3b99 Qz365f Qz378c Qz378b Qz378f Qz31a6 Qz3a9f Qz365d Qz20b3 Qz20eb Qz2119.
Import Qz3ba1.
Import Qz87e.
Import Qz304b.
Import Qz31c9.
Import Qz31a0.
Import Qz31c0.
Import Qz170e.
Import Qz248.
Import Qz12dc.
Import Qz417f Qz2e32 Qz2e33 Qz3f6c Qz3f6d Qz784 Qz87a.
Import Qz169f.
Import Qz202 Qzf5b Qz2df.
Import Qz4180 Qz4181 Qz4187 Qz4188 Qz418b.
Import Qz418a Qz4007 Qz403f Qz40c8.
Import Qz321a Qz3169.
Import Qz1ae5 Qz21cc Qz2448 Qz1a70 Qzd77 Qz1b30 Qzda6 Qz200 Qz206 Qz203 Qz36a Qzfc5 Qz26 Qz1e Qz13b8 Qz2ec8 Qz7ca Qz1d0 Qza0 Qz2e75 Qz32ac Qz2fee Qz31a3 Qz30e2 Qz30e6 Qz305f Qz31d2 Qz1ba7 Qz1a87 Qzf20 Qzf Qz15 Qz11ad Qz2f3e Qz2f5e Qzaf.
Import Qz31ce Qza12.
Import Qz30e5 Qz118b Qz1189 Qz17d9 Qz1d74 Qzf38 Qzf33 Qz31cd Qza14 Qz418c Qz41bf.
Import Qz490 Qz209c Qzf1f Qz1ae9 Qz2d0 Qz1197 Qz41c1 Qz41db Qz41de.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
(** * CALL and CALLCODE at a loop head, without premises about their own state *)
Section Heads.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem paid_round op input ctxt s0 k lower (x s h:S) bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
open_head start x bs pl rows n bo arr tx log buf msg fence first floor ->
(forall ev rec tail,current_chain x ev rec tail ->receipt_readable_target bs tx msg fence first x ev) ->
reached Qz15.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
late_run lower frame_dispatch_call s ->(op=241 \/op=242) ->
reached frame_dispatch_call s(function_body(opcode_decl op))h ->state_frame h=state_frame s ->cheap_destroys(function_body(opcode_decl op))h.
Proof.
intros D start U Prior(Geo & Bank & Keys & (Full & Stack & Owned & Order) & Journal0 & Store)Target Site Begin Late Op Hit Eq.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & Spill & _ & _ & Bf & _).
pose proof Journal0 as(Runtime0 & _ & Before & After & (e & rr & aa & ak & _ & _ & _ & L0) & Core0 & Links0 & Names0).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
assert(Eg:globals s=globals x)by exact(f_equal(@globals 64 _)Begin).
assert(Em:memory s=memory x)by exact(f_equal(@memory 64 _)Begin).
pose proof L0 as(Start0 & Runtime1 & (hq & Rows0) & Child0).
pose proof(proj1 Exec)as(Ev & Cur & _).
assert(e=ev)as ->by(pose proof(proj1 Start0)as E0;unfold active_child in E0,Ev;rewrite E0 in Ev;now injection Ev).
assert(rr=rec)as ->by(pose proof(proj1(proj2 Start0))as E0;rewrite E0 in Cur;now injection Cur).
assert(Chain:current_chain x ev rec tail)by exact(conj Ev(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l & X0) & _).
pose proof(xinv_data x s root stack ev rec tail l Nest (f_equal(@memory_globals _)Begin)(f_equal(@memaddrs 64 _)Begin)X0)as X.
assert(Buf:placed_frame_buffer s ev)by(change(placed_frame_buffer(state_frame s)ev);rewrite Begin;exact Bf).
pose proof(storage_head_eq bs pl rows n bo arr tx log buf msg fence first x s _ Begin (Store ev rec tail Chain))as Old.
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
pose proof(readable_target_frame bs tx msg fence first x s ev Begin(Target ev rec tail Chain))as Ta.
pose proof(packet_owner_reserved start x bs tx msg fence first Full Stack Owned)as(AllRes & Logs).
pose proof(reserved_chain_mg x s bs tx msg fence first _ Em Eg(f_equal(@memaddrs 64 _)Begin)(f_equal(@be 64 _)Begin)(proj2 AllRes ev rec tail Chain))as Res.
(* the tables at the dispatch *)
assert(Runtime:runtime_message_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ exact(storage_head_tables s bs pl rows n bo arr tx log buf msg fence first _ Old). }
assert(Core:live_lookup_core s)by exact(lookup_core_frame x s Begin Core0).
assert(Links:caller_table_links s)by exact(caller_table_links_frame x s Begin Links0).
pose proof Runtime as(hp & old & fresh & warm & Ptr & _ & Lim & Fit & Thp & Fm & Size & First & Bs & Ts & _).
pose proof(initialized_handler_layout input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first
D Site (handles_from_core s _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
assert(Ca:current_chain s ev rec tail).
{ unfold current_chain;rewrite Eg;exact(conj Ev(conj Cur(spill_chain_memory x s ev rec _ Em Spill))). }
assert(Reads:read_indexes s bs tx).
{ destruct Core as(b1 & t1 & B1 & T1 & _ & Rd);rewrite Bs in B1;injection B1 as <-;rewrite Ts in T1;injection T1 as <-;exact Rd. }
destruct(Links bs tx Bs Ts)as(Tf & Tl & _).
assert(Indexed:indexed_transfer_tables s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by exact(conj Runtime(conj Reads(conj Tf Tl))).
assert(Jn:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite Eg;exact(proj1 Names0)).
assert(Ls:linked_frame_state s ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak).
{ exact(linked_frame_transfer x s ev rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ Begin L0). }
(* the bundle at the dispatch *)
destruct(initialized_dispatch_key_bounds input ctxt s0 k s D Site)as(block & kb & _ & _ & _ & Key & _).
destruct(receipt_cache_at_dispatch input ctxt s0 k s bs pl rows n bo arr tx log (BuilderKeyBuffer buf) msg fence first kb D Site (proj1 Old) Key)
as(_ & ws & prior & _ & Work & _ & _ & _ & Cache & _).
assert(OwnerS:exists own,runtime_tables_owning s bs tx msg fence first own /\
forall p r,List.In(p,r)(cons (ev,rec) tail) ->forall b len,packet_allocations s p b len ->own b len /\w2n msg+176<=w2n b).
{ destruct Owned as(regions & Owner & All).
exists regions;split;[exact(preserve_reservations_frame x s bs tx msg fence first Begin regions Owner)|].
intros p r I b len Item.
change(packet_allocations (state_frame s)p b len)in Item;rewrite Begin in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)). }
destruct(store_bundle_entry s bs pl rows n bo arr tx log buf msg fence first _ ws prior kb Old OwnerS Res ltac:(lia) Cache)
as(Reg0 & item & address & inner & Place & Gaps & Loc & High & Rows & Sep).
destruct(evaluate(frame_dispatch_call,s))as[ow u]eqn:Run.
pose proof(Late _ _ Run)as Low.
pose proof(evaluate_clock _ _ _ _ Run)as Less.
assert(Base:base_addr start=n2w sourceBase)by(unfold start;cbn[base_addr set_clock];rewrite(declaration_base _ _ _ D);reflexivity).
pose proof(cut_dispatch_arenas start s lower M Base U Prior Site ltac:(lia))as Arena.
pose proof Runtime as(_ & _ & _ & _ & _ & _ & _ & Fit0 & _).
pose proof(dispatch_key_gap input ctxt s0 k s bs tx log D M Site Bs Ts Jn Fit0)as KeyGap.
pose proof Ls as(_ & _ & Child & Wl).
pose proof(load_cell_word s ev 168)as C1;pose proof(load_cell_word s msg 152)as C2.
destruct(Child)as(floor0 & Access).
destruct(warm_links_from_rows s floor0 ev aa ak msg Access Wl)as(W1 & W2).
refine(paid_destroys(item,(0,address))input ctxt s0 k lower s u h op ev rec tail root stack l bs pl rows n bo arr tx log buf msg fence first ws kb(chain_regions s((ev,rec)::tail))
D Site Hit U Prior Run Low Op Eq Work KeyGap Before After (path_mapped _ _ _ _ M Site) Nest X _ Buf Arena Layout Wl W1 W2 Ta Jn
(tx_links_of s _ _ _ _ _ _ _ _ _ _ _ _ Indexed) _).
2:{ intros g sp sender recipient Rg Tg Ge Gc Gm Ga Gs Gt Gp Gi Gj Gf Gto K1 K2.
exact(generic_paid_cheap(item,(0,address))ws kb(chain_regions s((ev,rec)::tail))input ctxt s0 k lower g ev rec sp bs pl rows n bo arr tx log buf msg fence first sender recipient
D U Prior Rg Tg Work Before After Ge Gc Gm Ga (proj1(proj1(nested_frame_geometry _ _ _ Nest))) Gs Gt Gp Gi Gj Gf Gto K1 K2). }
split;[exact Reg0|].
exists item,address,inner.
refine(conj Place(conj Gaps(conj Loc(conj High(conj _(conj Sep(conj eq_refl eq_refl))))))).
unfold pin_floor;cbn[fst snd];rewrite N.max_0_r;exact Rows.
Qed.
End Heads.
Lemma paid_covered op f k:(op=241 \/op=242) ->bodyof f=function_body(opcode_decl op) ->opcode_cheap f k.
Proof.
intros Op B;unfold opcode_cheap,opcode_place;rewrite B.
refine(covered_map _ _ _(covered_both _ _ covered_ground_holds loop_head_targets)).
intros input ctxt s0 r ((D & _ & _ & U & P & _) & Targets)E head x s h (Hd & Open & Pre & On & Late & Site & Begin & _ & Hit & Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & O & Ta).
refine(paid_round op input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Ta Site Begin _ Op Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem call_covered:opcode_cheap(strlit "op_call")241.
Proof. apply(paid_covered 241);[now left|vm_compute;reflexivity]. Qed.
Theorem callcode_covered:opcode_cheap(strlit "op_callcode")242.
Proof. apply(paid_covered 242);[now right|vm_compute;reflexivity]. Qed.
End Qz41df.

Module Qz41e0.
Import byte.
Import Qz1d87 Qz2285 Qz24d8 Qz10bb Qz3270 Qz2241 Qz319a Qz1248 Qz1974 Qz785.
Import Qz487 Qz505 Qz1e81 Qz2585 Qz1f63 Qz228d Qz1518 Qzd1b Qzd02.
Import Qze13 Qz9fa Qz95a Qz1ee3 Qz1dcb Qz327b Qz819 Qz84f Qz2586 Qz2e0e.
Import Qz40c7 Qz4126 Qz40f9 Qz40fa Qz18e Qzddd Qz2d2 Qzf0c Qz4ae.
Import Qzecf Qz1c65 Qz4fb Qz23b6 Qzdfe Qz2438 Qz2440 Qz243a Qz29db Qz23fd.
Import Qz1f5e Qz2d0 Qz1ee4 Qz30b1 Qz31e1 Qz30ca Qz31cf Qz32a4 Qz32a5.
Import Qz32a6 Qz32a7 Qz89e Qz3bd6 Qz403e Qz40c6 Qz822 Qz1f79 Qz290b.
Import Qz2629 Qz2587 Qzf02 Qz258 Qz789 Qz30f Qz9d Qz9c Qz31d6 Qz31ca Qz2452.
Import Qz23ba Qz41b8 Qz21d6 Qze05 Qz2ce Qzf6e Qzf6a Qze08 Qz34d MessageFields.
Import Qzb0 Qz1db Qz250 Qzb4 Qz4cf Qz4d4 Qz11 Qz235d Qz241f Qz2416 Qz2412.
Import Qz2423 Qz2427 Qz235e Qz240a Qzd6e Qz1cc8 Qz2f82 Qz2f12 Qz2f08 Qz2f83 Qz2f81 Qz1f43.
Import Qz118c Qz1eda Qz1f41 Qz2f2a Qz2fa6 Qzb1 Qz17d Qz162 Qz17b Qz17c Qz17e Qz17f Qz41b5.
Import Qz972 Qz27c Qz8e Qze07 Qze09 Qz169b Qz4f7 Qz277 Qz27b Qz27d Qz37e.
Import Qzf70 Qz2d4 Qz1d8 Qz196e Qz21d7 Qzf05 Qzf69 Qz41dd Qzed Qz469 Qz11b3.
Import Qz382 Qz464 Qz11b1 Qz963 Qz1d1 Qz24e Qz2da Qz163 Qz256 Qzd6 Qz99.
Import Qz981 Qz769 Qz133 Qz24b Qz15d Qz160 Qzf6b Qze06 Qz31d4 Qz22cc Qz226d Qz262a.
Import Qz245f Qz17f3 Qze0d Qz490 Qz2efa Qz32b6 Qz10c0 Qz3296 Qz3012 Qz1a68.
Import Qz982 Qz209 Qz1ae9.
Import string.
Import mlstring.
Import panLang.
Import ffi.
Import Base.
Import extra.
Import GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import finite_map alist.
Import panProps.
Import words alignment.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SubmissionModel.
Import pan_commonProps.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import SourceSemantics Parameters.
Import Qz3269 Qz1990 Qz20d3 Qz13eb Qz1f6e Qz1c59 Qz1c4a Qz327d Qz31e6 Qz33c8 Qz33d1.
Import Qz33ce Qz33cd Qz33d4 Qz3258 Qz2ec5 Qz2ec3 Qz2eee Qz3cae Qz3772.
Import Qz18b7 Qz1170 Qz1197 Qz4186 Qz334e Qz3302 Qz32fb Qz2b8d Qz3300.
Import Qz3310 Qz3349 Qz3348 Qz332e Qz32e3 Qz265b Qzd80 Qzf1f Qz47c.
Import Qz190f Qz1923 Qza1 Qz3060 Qz31f3 Qz3216 Qz3043 Qz2ea6 Qz3212 Qz3217.
Import Qz2ea5 Qz2eae Qz30e1 Qz31ec Qz3218 Qz31f1 Qz3050 Qz3052 Qz2db5 Qzd44.
Import Qz32bb Qz3292 Qz32da Qz31a2 Qz32ff Qz32e1 Qzd81.
Import Qz3361 Qz3362 Qz3363 Qz3365 Qz3366 Qz3368 Qz336d Qz338a.
Import Qz338b Qz338c Qz2ea4 Qz9b Qz136 Qz1b1a Qz1b20 Qz3019 Qz204d Qz2064.
Import Qz475 Qz1029 Qz13ba Qz1f62 Qz22 Qz1f Qz33d Qz47d Qz8a Qzf7a Qz7ad Qz351.
Import Qzf63 Qz50f Qz1ebd Qzf5c Qzf61 Qzf62 Qz474 Qz18b3 Qz280 Qz2de Qz143.
Import Qz18bb Qz1011 Qz13b7 Qz13b6 Qz32e0 Qz3081 Qz307d Qz3018 Qz3786 Qz3787 Qz3788.
Import Qz1a98 Qz2207 Qz1a99 Qz3017 Qz378d Qz1989 Qz3040 Qz378a Qz334f Qz3215.
Import Qz338d Qz3541 Qz353f Qz353b Qz353c Qz378e Qz30c Qza01 Qz20e8.
Import Qz2744 Qz20f6 Qz20f5 Qzd6c Qz20d7 Qz2746 Qz20cf Qz20d2 Qz20f2 Qz20ec Qz20f1.
Import Qz20bf Qzb Qzfa Qz207 Qz1c19 Qz7cd Qz13d6 Qz2083 Qz20d0 Qz120c Qz1b2b.
Import Qz1c25 Qz1bd9 Qz1c23 Qz1429 Qz4c7 Qz1c07 Qzf0e Qze74 Qz1c2c Qz1c8c Qz1a0 Qz1ce7 Qzf30.
Import Qzdff Qz2084 Qz1cb2 Qz45e Qz1ce8 Qz20e4 Qz20b0 Qz20af Qz352 Qz121b Qz11e9.
Import Qz199c Qz1928 Qz207e Qzf58 Qz274 Qz70 Qzc4 Qz1925 Qz774 Qz274d Qzc46.
Import Qz130e Qza02 Qz9b0 Qz9af Qz2c1 Qz1719 Qzcbd Qz9fb Qz342.
Import Qz2e78 Qz846 Qz31a4 Qz20b7 Qz20b2 Qz2014 Qz12c Qzd Qz257 Qz4f8 Qz788 Qz125c.
Import Qz33e Qz2e6 Qz362 Qz13c3 Qz96 Qz37c Qz13c4 Qzd9f Qz1eec Qz2010.
Import Qzede Qz1cb9 Qz2012 Qz377 Qz483 Qz95b Qz2c4 Qz1ba0.
Import Qz3ba Qz197c Qz2ef Qzeb Qz36b Qz78f Qz200a Qz2008 Qz1b4a.
Import Qz375 Qz1c62 Qz1ee8 Qz11bf Qzda3 Qzee1 Qz1dd Qz1b41 Qz95c Qz1930.
Import Qz312 Qz1b3c Qz782 Qz1e3 Qz6f Qzda0 Qz1c64 Qz1b3b Qzee5 Qz13c7 Qz95d.
Import Qz1e2 Qzc7 Qz787 Qz2faa Qz2f9a Qz209e Qz2098 Qz1f71 Qz45f Qz2f9c Qz3049 Qz3024.
Import Qz2f91 Qz2f99 Qz2fb3 Qz2fb4 Qz2fc5 Qz2fc9 Qz2f41 Qz2f43 Qz2f5c Qz2f80 Qz2f8d Qz2f8e Qz301f.
Import Qz31a5 Qz3020 Qz304a Qz2018 Qz1feb.
Import Qz780 Qz1f72 BBPc Qz201d BBJump BBSwap Qz2023 Qz2025 Qz2027 Qz2028 Qz202a BBCopy Qz2088 Qz208a Qzfc2 Qz1e33 Qz111c Qz13e8.
Import Qz31a7 Qz31a8 Qz3ba0 Qz3b99 Qz365f Qz378c Qz378b Qz378f Qz31a6 Qz3a9f.
Import Qz365d Qz20b3 Qz20eb Qz2119 Qz3ba1 Qz87e Qz304b Qz31c9 Qz31a0 Qz31c0.
Import Qz170e Qz248 Qz12dc Qz417f Qz2e32 Qz2e33 Qz3f6c Qz3f6d Qz784 Qz87a Qz169f.
Import Qz202 Qzf5b Qz2df Qz4180 Qz4181 Qz4187 Qz418b Qz418a Qz4007.
Import Qz403f Qz40c8 Qz321a Qz3169 Qz1ae5 Qz209c Qz21cc Qz2448 Qz1a70 Qzd77.
Import Qz1b30 Qzda6 Qz200 Qz206 Qz203 Qz36a Qzfc5 Qz26 Qz1e Qz13b8 Qz2ec8 Qz7ca.
Import Qz1d0 Qza0 Qz2e75 Qz32ac Qz2fee Qz31a3 Qz30e2 Qz30e6 Qz305f Qz31d2 Qz1ba7.
Import Qz1a87 Qzf20 Qzf Qz15 Qz11ad Qz2f3e Qz2f5e Qzaf Qz31ce Qza12 Qz30e5 Qz118b.
Import Qz1189 Qz17d9 Qz1d74 Qzf38 Qzf33 Qz31cd Qza14 Qz41bf Qz2260 Qzf7c Qz279.
Import Qz986 Qz37d Qz27a Qz1d85 Qz13e3 Qz419d Qz169d Qz4188 Qz418c.

Import Qz41dc Qz41de.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
(** * DELEGATECALL and STATICCALL: no transfer, so no destroy_storage at all *)
Definition quiet_op(b:bool):N:=if b then 244 else 250.
Local Abbreviation quiet_body b:=(function_body(opcode_decl(quiet_op b))).
Definition quiet_tail b:prog 64:=match prefix_target started_mark[](quiet_body b)with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Example quiet_shape b:
prefix_target started_mark[](quiet_body b)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(started_parts(operand_suffix(quiet_op b))))(quiet_tail b)) /\
hasc(strlit "generic_call")(quiet_tail b)=false /\
excludes_site(calls_one[strlit "generic_call"])(fun _=>true)(started_prefix(quiet_body b))=true /\
excludes_site destroy_mark(fun f=>named[strlit "generic_call"]f||safe f)(quiet_body b)=true /\
keeps_key(strlit "cur_cont")leaves_active(started_prefix(quiet_body b))=true.
Proof. destruct b;vm_compute;repeat split;reflexivity. Qed.
Theorem quiet_site b(h x:S)c a:lreach(quiet_body b)h c x ->calls_here c(strlit "generic_call")a ->
a=fst(started_parts(operand_suffix(quiet_op b))) /\exists pre,evaluate(started_prefix(quiet_body b),h)=(None,pre) /\memory_globals pre=memory_globals x.
Proof.
intros L Here.
destruct(quiet_shape b)as(Cut & N1 & Fr & _).
destruct(cut_state (calls_one[strlit "generic_call"]) started_mark ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)(quiet_body b)_ h c x Cut Fr
(calls_one_here[strlit "generic_call"]_ _ _ Here eq_refl)L)as(v & pre & In & _ & _ & Run & Same).
destruct(lreach_deccall_inv _ _ _ _ _ _ _ _ In)as[(-> & ->)|(b0 & ls & rt & val & t & _ & _ & _ & _ & Tail)].
- destruct Here as[_ E];split;[first[exact E|exact(eq_sym E)]|exists pre;auto].
- exfalso;exact(no_call_reach _ _ _ _ _ _ Tail Here N1).
Qed.
Theorem quiet_round b input ctxt s0 k lower (x s h:S) bs pl rows n bo arr tx log buf msg fence first floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
open_head start x bs pl rows n bo arr tx log buf msg fence first floor ->
reached Qz15.entry_call start frame_dispatch_call s ->state_frame s=state_frame x ->
late_run lower frame_dispatch_call s ->
reached frame_dispatch_call s(quiet_body b)h ->state_frame h=state_frame s ->cheap_destroys(quiet_body b)h.
Proof.
intros D start U Prior(_ & Bank & _)Site Begin Late Hit Eq.
pose proof Bank as(ev & rec & tail & root & stack & Exec & Nest & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain _ _ _ D)).
destruct(nested_frame_geometry _ _ _ Nest)as((Fr & Gap & _) & _).
assert(Eh:state_frame h=state_frame x)by(rewrite Eq;exact Begin).
assert(Dh:memory_globals h=memory_globals x)by exact(f_equal(@memory_globals _)Eh).
pose proof(executing_stack_data x h ev rec Dh Exec)as Ex.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct(executing_scratch_ptr h ev rec Ex)as(sp & Sp & _ & Side).
pose proof(proj1(proj1 Ex))as Ev.
pose proof(proj1(proj2(proj1 Ex)))as Cur.
destruct(quiet_shape b)as(_ & _ & _ & Ok & Kc).
refine(cheap_lexical [strlit "generic_call"](quiet_body b)h(proj1 Mh)Ok _).
intros f c y args p ls rt N L Here En.
unfold named in N;cbn[existsb]in N;apply orb_true_iff in N as[N|N];[|discriminate N];apply bool_decide_spec in N;subst f.
destruct(quiet_site b h y c args L Here)as(Ea & pre & Run & Same).
pose proof(lreach_reached _ _ _ _ L)as Ry.
pose proof(entry_reached _ _ _ _ _ _ _ _ _ Ry Here En)as Rg.
pose proof(path_mapped _ _ _ _ Mh Ry)as My.
assert(p=begin_generic)as ->.
{ rewrite(Qz125c.entry_body y _ _ _ _ _(proj1 My)En);reflexivity. }
set(g:=set_locals ls(dec_clock y))in *.
pose proof(reached_trans _ _ _ _ _ _ Rh Rg)as Rsg.
assert(Lg:late_run lower begin_generic g)by exact(late_reached _ _ _ _ _ Late(reached_trans _ _ _ _ _ _ Hit Rg)).
assert(Time:lower<=clock g).
{ destruct(evaluate(begin_generic,g))as[o u]eqn:E;exact(N.le_trans _ _ _(Lg _ _ E)(evaluate_clock _ _ _ _ E)). }
pose proof(generic_arenas input ctxt s0 k lower g D U Prior Rsg Time)as Ar.
assert(Kind:opcode_decl(quiet_op b)=guestFn_op_staticcall \/opcode_decl(quiet_op b)=guestFn_op_delegatecall)by(destruct b;[right|left];reflexivity).
destruct(prefix_room(opcode_decl(quiet_op b))h pre g ev rec Kind Mh Ev(ex_intro _ sp(conj Sp Side))Run Same Ar)
as(fp & sp1 & Eg & _ & Sg & _ & Sr).
assert(Cg:FLOOKUP(globals g)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite <-(f_equal snd Same:globals pre=globals g),(run_keeps_key _ _ (proj2 active_writer_table)(started_prefix(quiet_body b),h)(proj1 Mh)Kc _ _ Run);exact Cur. }
assert(Q:quiet_generic_arguments g).
{ pose proof En as(vs & Args & Look & _);rewrite Ea in Args;rewrite(proj1 My)in Look.
destruct(handler_generic_arguments(quiet_op b)y vs begin_generic ls rt ltac:(destruct b;auto)Args Look)as(tr & addr & a0 & c0 & d & e & size & Tr & Ca & V & _ & Z);exists tr,addr,a0,c0,d,e;auto 6. }
refine(generic_quiet_cheap g ev rec sp1(path_mapped _ _ _ _ Mh Rg)Eg Cg _ Ar Fr Sg ltac:(lia)Q).
exact(installed_frame_words input ctxt s0 k _ _ g(strlit "evm_empty")D Rsg(or_introl eq_refl)).
Qed.
Lemma quiet_covered b f k:bodyof f=quiet_body b ->opcode_cheap f k.
Proof.
intros B;unfold opcode_cheap,opcode_place;rewrite B.
refine(covered_map _ _ _(covered_both _ _ covered_ground_holds loop_head_targets)).
intros input ctxt s0 r ((D & _ & _ & U & P & _) & Targets)E head x s h (Hd & Open & Pre & On & Late & Site & Begin & _ & Hit & Eq).
destruct(Targets head x Hd Open Pre On Late)as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & O & _).
refine(quiet_round b input ctxt s0 r 1 x s h bs pl rows n bo arr tx log buf msg fence first floor D U P O Site Begin _ Hit Eq).
intros o t Run;pose proof(late_everywhere 3 s0 r E _ s Site o t Run);lia.
Qed.
Theorem delegatecall_covered:opcode_cheap(strlit "op_delegatecall")244.
Proof. apply(quiet_covered true);vm_compute;reflexivity. Qed.
Theorem staticcall_covered:opcode_cheap(strlit "op_staticcall")250.
Proof. apply(quiet_covered false);vm_compute;reflexivity. Qed.
End Qz41e0.

Module IRPhaseSeventh.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import Qz0 Qz417e Qz418d Qz418c Qz41c0 Qz41df Qz41e0.
Open Scope N_scope.
Definition phase_literal : N := 56784793591395183282833555009925031301.
Theorem phase_literal_certificate:Certificate(with_budget baselineSubmission phase_literal)(finite phase_literal).
Proof.
apply next_certificate.
apply destroy_inside_rounds;unfold launch_codes.
repeat (apply List.Forall_cons;[cbn [fst snd]|]);[| | | | | |apply List.Forall_nil].
- exact create_covered.
- exact call_covered.
- exact callcode_covered.
- exact delegatecall_covered.
- exact create2_covered.
- exact staticcall_covered.
Qed.
End IRPhaseSeventh.
