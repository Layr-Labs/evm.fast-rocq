From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0007 ProofBatch0006 ProofBatch0008 ProofBatch0010 ProofBatch0014 ProofBatch0011 ProofBatch0005 ProofBatch0001 ProofBatch0002 ProofBatch0017 ProofBatch0018 ProofBatch0019 ProofBatch0068 ProofBatch0154 ProofBatch0041 ProofBatch0044 ProofBatch0043 ProofBatch0020 ProofBatch0042 ProofBatch0026 ProofBatch0032 ProofBatch0052 ProofBatch0024 ProofBatch0023 ProofBatch0038 ProofBatch0013 ProofBatch0003 ProofBatch0155 ProofBatch0076 ProofBatch0009 ProofBatch0029 ProofBatch0012 ProofBatch0040 ProofBatch0021 ProofBatch0025 ProofBatch0034 ProofBatch0070 ProofBatch0047 ProofBatch0039 ProofBatch0087 ProofBatch0145 ProofBatch0146 ProofBatch0015 ProofBatch0063 ProofBatch0022 ProofBatch0045 ProofBatch0035 ProofBatch0120 ProofBatch0119 ProofBatch0162 ProofBatch0159 ProofBatch0164 ProofBatch0174 ProofBatch0053 ProofBatch0187 ProofBatch0167 ProofBatch0054 ProofBatch0046 ProofBatch0165 ProofBatch0085 ProofBatch0090 ProofBatch0051 ProofBatch0037 ProofBatch0075 ProofBatch0036 ProofBatch0061 ProofBatch0152 ProofBatch0163 ProofBatch0157 ProofBatch0059 ProofBatch0072 ProofBatch0049 ProofBatch0028 ProofBatch0166 ProofBatch0065 ProofBatch0016 ProofBatch0170 ProofBatch0171 ProofBatch0158 ProofBatch0173 ProofBatch0160 ProofBatch0060 ProofBatch0172 ProofBatch0050 ProofBatch0156 ProofBatch0175 ProofBatch0169 ProofBatch0186 ProofBatch0176 ProofBatch0183.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte bitstring.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist sptree.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang pan_common crepLang loopLang crep_to_loop pan_simp pan_globals pan_to_crep crep_arith.
From Galette.cakeml.pancake.semantics Require panSem panProps crepSem crepProps pan_commonProps loopSem loopProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast GasLimit HostMemory Basic.
From Galette.HOL.src.list.src.list Require extra list_to_set.
From InitE.InitE Require SourceSemantics Challenge NatE SubmissionModel Observations Parameters SourceDeclarations SourceOrder SourceFacts SourceAllocation.
From Galette.HOL.src.list.src Require list rich_list.
From Stdlib Require Classical_Prop ZArith.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission BaselineCertificate.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.num.theories Require arithmetic.
From Galette.HOL.src.coretypes Require option pair.
From Galette.HOL.src.combin Require combin.
From Galette.HOL.src.pred_set.src Require pred_set.
From Galette.HOL.src.coalgebras Require llist.
From Galette.HOL.examples.pl_semantics.lprefix_lub Require lprefix_lub.
From Galette.cakeml.misc Require misc.
From Galette.cakeml.compiler.backend Require wordLang backend_common.
From Galette.cakeml.pancake.proofs Require loop_liveProof crep_arithProof crep_to_loopProof pan_to_wordProof pan_globalsProof pan_simpProof pan_structsProof pan_to_crepProof.
From Galette.cakeml.compiler.encoders.riscv Require riscv_target.
From InitE.Compilation Require FrontendCrep FrontendLoops FrontendSimplify FrontendStructs FrontendGlobals.
From Galette.HOL.src.num.extra_theories Require bit.
From Galette.cakeml.compiler.backend.semantics Require targetProps targetSem.
From Galette.cakeml.semantics.proofs Require semanticsProps.
From Galette.cakeml.semantics Require ast.
Module QewQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qao QQ QN QbM Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QxV.
Import list.
Import Qsx QoT Qhj Qem Qzm.
Import QJ QeQ Qao QaN Qg2 QaP Qm0 Qcz.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate Yi root_lookup.
  Import QJ QcL Qcg Qcz.
Section Credit.
Context {F:Type}.
Variables C Extra:N.
Variable root:prog 64.
Variable start:state 64 F.
  Definition credits(p:prog 64) (b:N):=forall s,reached root start p s ->mapped s ->has_heap s ->forall v t k,evaluate(p,s)=(Some(panSem.Return v),t) ->source_work YA p s=Some k ->k+C*room t+C*Extra<=b+C*room s/\has_heap t.
Lemma YmvN key sh f args q a b: (forall ps body rt,FLOOKUP Yi f=Some(ps,(body,rt)) ->Ybt C root start body a) ->credits q b ->credits(DecCall key sh f args q) (YA(DecCall key sh f args q)+(a+b)).
Proof.
intros P Q s Re M H v0 t k E W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
assert(Body:Ybt C root start body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yi f)as[[ps[b0 r0]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact(P _ _ _ eq_refl). }
pose proof(Body(set_locals ls(dec_clock s)) (reached_child _ _ _ _ _ _ Re(bound_run key sh f args q s body ls rt En))M H)as Bd.
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;discriminate E).
destruct(Yaz YA body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X&Y);change(room(set_locals ls(dec_clock s)))with(room s)in X.
assert(Mz:mapped z)by exact(YI _ _ _ _ B M).
destruct o as[res|];[destruct res as[| | | |v|eid exn|ev]|];cbn beta iota in W;cbn[owed resumes]in X;try discriminate E.
destruct(andb _ _)eqn:Sh;[|discriminate E].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>destruct(Yaz YA q entry)as[h Hw];rewrite Hw in W;destruct(evaluate(q,entry))as[o2 y]eqn:Qe;injection E as -> <-;destruct(Q entry(reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption))Mz(Y eq_refl)v0 y h Qe Hw)as(X2&Z2);change(room entry)with(room z)in X2 end.
injection W as<-.
lazymatch goal with|-context[room ?w]=>change(room w)with(room y)end.
split;[nia|exact Z2].
Qed.
Lemma YmvO p q a b:falls_through p=true ->Ybt C root start p a ->credits q b ->credits(Seq p q) (1+(a+b)).
Proof.
intros Fall P Q s Re M H v t k E0 W;rewrite YaO in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E0;cbn[evaluate_body]in E0;rewrite fix_clock_evaluate in E0.
pose proof(P s(reached_child _ _ _ _ _ _ Re(seq_left_run p q s))M H)as Ps.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaO in W;destruct(Yaz YA p s)as[j J];rewrite J in W.
- injection E0 as ->_;exact(False_rect _(YiM p Fall _ _ _ L)).
- destruct(Yaz YA q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate)J)as(X&Y);cbn[owed resumes]in X.
destruct(Q u(reached_child _ _ _ _ _ _ Re(seq_right_run p q s u L)) (YI _ _ _ _ L M) (Y eq_refl)_ _ _ E0 Hw)as(X2&Y2).
injection W as<-;split;[change(1+(j+h)+C*room t+C*Extra<=1+(a+b)+C*room s);lia|exact Y2].
Qed.
  Section Chain.
Variable plain:prog 64 ->option N.
Variable prices rate:mlstring ->option N.
Variable is_rest:prog 64 ->bool.
Hypothesis plain_ok:forall p n,plain p=Some n ->YbZ root start p n.
Hypothesis prices_ok:Yhi root start prices.
Hypothesis rate_ok:forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->rate f=Some n ->Ybt C root start body n.
Fixpoint chain fuel(p:prog 64):option(N*prog 64):=match fuel with O=>None|S fuel=>if is_rest p then Some(0,p)else match p with|Seq a b=>if falls_through a then match rate_quote plain prices rate 400%nat a,chain fuel b with Some x,Some(y,r)=>Some(1+(x+y),r)|_,_=>None end else None|DecCall _ _ f _ b=>match YkUu prices rate f,chain fuel b with Some x,Some(y,r)=>Some(YA p+(x+y),r)|_,_=>None end|_=>None end end.
Lemma YmvP fuel:forall p n r m,chain fuel p=Some(n,r) ->credits r m ->credits p(n+m).
Proof.
induction fuel as[|fuel IH];intros p n r m Q R;[discriminate Q|cbn[chain]in Q].
destruct(is_rest p);[injection Q as<- <-;rewrite N.add_0_l;exact R|].
destruct p;try discriminate Q.
- destruct(falls_through p1)eqn:Fall;[|discriminate Q].
destruct(rate_quote plain prices rate 400%nat p1)as[x|]eqn:X;[|discriminate Q].
destruct(chain fuel p2)as[[y r0]|]eqn:Y;[|discriminate Q].
assert(Hn:n=1+(x+y))by congruence;assert(Hr:r=r0)by congruence;subst n r.
replace(1+(x+y)+m)with(1+(x+(y+m)))by lia.
exact(YmvO _ _ _ _ Fall(YkUv C plain prices rate root start plain_ok prices_ok rate_ok _ _ _ X)(IH _ _ _ _ Y R)).
- destruct(YkUu prices rate _)as[x|]eqn:X;[|discriminate Q].
destruct(chain fuel p)as[[y r0]|]eqn:Y;[|discriminate Q].
lazymatch type of Q with Some(?u,_)=_=>assert(Hn:n=u)by congruence end;assert(Hr:r=r0)by congruence;subst n r.
lazymatch goal with|-credits ?q(?st+(x+y)+m)=>replace(st+(x+y)+m)with(st+(x+(y+m)))by lia end.
refine(YmvN _ _ _ _ _ _ _ _(IH _ _ _ _ Y R)).
exact(YYt C prices rate root start prices_ok rate_ok _ _ X).
Qed.
End Chain.
End Credit.
End QewQ.
Module QewR.
Import Classical_Prop.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QaQ QaT Qlc QaF1 QiF Qab QeN.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx.
Import Qsy Qa2 Qem Qcl Qcn Q7t Qa8.
Import string.
Import QSF QdJ4 QdJ5 Qfl QdJG.
Import QtK Qad Qcg Qff QrN QnR.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdWB.
  Import Qdtr.
Import QewQ Qdfd Qdg1 Qdg0 QaE Qbm.
Local Abbreviation init_body:=(Yh guestFn_state_init).
Local Abbreviation quick:=(YaI Qdce.capped_prices).
  Definition journal_credit:N:=16777280.
Definition is_tail(p:prog 64):bool:=match p with Seq(panLang.Call(Some(Some(Global,k),None))_ _)_=>bool_decide(k=strlit "sk_buf")|_=>false end.
Definition init_chain:=Eval vm_compute in chain(Yda quick)quick(Ybh funded_prices)is_tail 80 init_body.
Definition tail_flat:=Eval vm_compute in match Yda quick journal_tail with Some n=>n|None=>0 end.
Definition init_flat:=Eval vm_compute in match init_chain with Some(n,_)=>n+tail_flat|None=>0 end.
Print init_flat.
Lemma chain_checked:chain(Yda quick)quick(Ybh funded_prices)is_tail 80 init_body=Some(init_flat-tail_flat,journal_tail).
Proof. vm_compute;reflexivity. Qed.
Lemma tail_checked:Yda quick journal_tail=Some tail_flat.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Qdce.capped_prices init_flat tail_flat journal_tail witness_rate funded_prices.
Lemma tail_credit {F} (root:prog 64) (start:state 64 F):credits witness_rate journal_credit root start journal_tail tail_flat.
Proof.
intros s R M(low&H)v t k E W.
assert(K:k<=tail_flat).
{ refine(Ydr _ _ _ _(YdY _(Qdce.capped_prices_sound F)_ _ tail_checked)s _ _ _ R M E _ W);discriminate. }
destruct H as(buf&Hp&Lo&Hi).
destruct(Ycxo s t buf v M Hp Hi E)as(log&stop& (_&_&_&Stop) &Gap&Span&Top).
split;[|exists 0;exists stop;split;[exact Stop|split;[apply N.le_0_l|exact Top]]].
rewrite(Ytr s buf Hp Hi),(Ytr t stop Stop Top).
change YP with 16777216 in Span;unfold journal_credit.
assert(Rm:1+(w2n Yy-w2n stop)+16777280<=1+(w2n Yy-w2n buf))by lia.
pose proof(N.mul_le_mono_l _ _ witness_rate Rm)as Mu;rewrite N.mul_add_distr_l in Mu;lia.
Qed.
Theorem YmvQ:covered_starts(fun _ _ s0 k=>forall i,reached QG.entry_call(set_clock k s0)init_body i ->Y9Q init_body i ->credits witness_rate journal_credit init_body i init_body init_flat).
Proof.
refine(Ya8 _ _ _ Qdg1.funded_environment);intros input ctxt s0 k Prices i Ri Scope.
replace init_flat with(init_flat-tail_flat+tail_flat)by(vm_compute;reflexivity).
refine(YmvP witness_rate journal_credit _ _(Yda quick)quick(Ybh funded_prices)is_tail _ _ _ 80 _ _ _ _ chain_checked(tail_credit _ _)).
- intros p n Q;apply Ydr;exact(YdY _(Qdce.capped_prices_sound _)_ _ Q).
- intros f ps p sh m L Q;apply Ydr;exact(Qdce.capped_prices_sound _ f ps p sh m L Q).
- exact(Prices _ _ Ri Scope).
Qed.
End QewR.
Module QewS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import lemmas.
Import extra.
Import QaB QbY QT Qbl Qb2D QeT QaX QbN QQ Qac QJ QN QG Qak Qiz Q71.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb8 Qcz Qdy QaM Qcg Qdtu Qdts Qa4x Qdtv.
Import finite_map.
Local Abbreviation init_body:=(Yh guestFn_state_init).
  Definition YmvR(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "is_valid_versioned_hashes")|_=>false end.
Definition YmvS:=YavE "state_init" attempt_body.
Definition init_call:=match YmvS with Seq a _=>a|_=>panLang.Skip end.
Definition YmvT:=match YmvS with Seq _ b=>b|_=>panLang.Skip end.
Definition YmvU:=match init_call with panLang.Call _ _ a=>a|_=>[]end.
Definition YmvV:=spine_route YmvR YmvT.
Lemma YkkY:YmvS=Seq init_call YmvT/\init_call=panLang.Call(Some(None,None))(strlit "state_init")YmvU.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YmvW:unique_route(seq_second::YmvV)YmvR YmvS YsF/\ unique_route YmvV YmvR YmvT YsF/\ spine_check YmvV YmvR YmvR YmvT=true/\ floor_ok(before_mark YmvR YmvT)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YmvX:exists ps,FLOOKUP Yi(strlit "state_init")=Some(ps,(init_body,One)).
Proof. eexists;vm_compute;reflexivity. Qed.
Lemma YmvY {F} f args(z y:state 64 F):evaluate(panLang.Call(Some(None,None))f args,z)=(None,y) ->exists body ls rt v mid,QJ.entry_call z f args body ls rt/\ evaluate(body,set_locals ls(dec_clock z))=(Some(panSem.Return v),mid) /\globals y=globals mid.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock z=?0)eqn:Z;[discriminate E|];rewrite ?fix_clock_evaluate in E;apply N.eqb_neq in Z.
destruct(evaluate(body,set_locals ls(dec_clock z)))as[[[| | | |v|eid exn|ev]|]mid]eqn:B;try discriminate E.
exists body,ls,rt,v,mid;split;[exists vs;split;[exact Args|split;[exact L|exact Z]]|split;[exact B|]].
cbn beta iota in E;repeat match type of E with context[if ?c then _ else _]=>destruct c end;try discriminate E;injection E as<-;reflexivity.
Qed.
Theorem YmvZ {F} (start b:state 64 F):mapped start ->reached QG.entry_call start YsF b ->exists i v mid,reached QG.entry_call start init_body i/\ evaluate(init_body,i)=(Some(panSem.Return v),mid) /\(has_heap mid ->room b<=room mid/\has_heap b).
Proof.
intros M R;destruct YmvW as(U&U1&Ch&Fl).
destruct(YeX _ _ _ _ start b U(proj1 M)R)as(z&Z&q&y&Q&Edge&Rest).
pose proof(path_mapped _ _ _ _ M Z)as Mz.
rewrite(proj1 YkkY)in Q,Edge,Z;injection Q as<-.
assert(Run:evaluate(init_call,z)=(None,y)).
{ inversion Edge;subst;first[assumption|exfalso;match goal with H:_=_|-_=>vm_compute in H;discriminate H end]. }
rewrite(proj2 YkkY)in Run.
destruct(YmvY _ _ _ _ Run)as(body&ls&rt&v&mid&En&E&G).
destruct YmvX as(ps&D);destruct En as(vs&Args&L&Nz).
pose proof(Yal z _ _ _ _ _ _ _ _(proj1 Mz)D L)as ->.
exists(set_locals ls(dec_clock z)),v,mid;split;[|split;[exact E|]].
{ assert(Q:reached QG.entry_call start init_call z)by(eapply reached_child;[exact Z|apply seq_left_run]).
rewrite(proj2 YkkY)in Q;eapply reached_child;[exact Q|].
eapply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact L|exact Nz]]. }
intros H.
assert(Hy:has_heap y)by(unfold has_heap;rewrite G;exact H).
pose proof(YI _ _ _ _ Run Mz)as My.
destruct(prefix_room _ _ _ _ _ _ U1 Ch Fl My Hy Rest)as(Le&Hb).
split;[|exact Hb];unfold room in*;rewrite G in Le;exact Le.
Qed.
Lemma Ymva {F} (start b:state 64 F):mapped start ->reached QG.entry_call start YaM b ->exists w e,reached QG.entry_call start YsF w/\reached QG.entry_call start YAb e/\globals e=globals w.
Proof.
intros M R;destruct Ylgg as(B&S&T).
destruct(YeX _ _ _ _ start b B(proj1 M)R)as(en&Entry&Path).
destruct(ProofBatch0076.Qb2D.timed_execute_caller start en M Entry)as(c&Call&Time&G&_).
destruct(YeX _ _ _ _ start c(proj1 execute_from_setup) (proj1 M)Call)as(z&Z&q&y& [= <-] &Edge&_& ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
destruct Ylgf as(U&Ch&Fl).
destruct(YeX _ _ _ _ start c U(proj1 M)Z)as(s&Visit&V).
destruct count_validation_path as(_&U2&_).
destruct(YeX _ _ _ _ _ _ U2(proj1 M)Visit)as(w&Rw&Steps);pose proof(path_mapped _ _ _ _ M Rw)as Mw.
destruct Steps as(q2&c2& [= <-] &Bound&_).
destruct(Ymq[seq_second;seq_second;seq_second] (Ylo "validate_header")_ _ _ _ _ Yn2 w c2 U2(proj1 Mw)Bound)as(pc&ls&rt&rv&mid& (vs&Args&Look&Nz) &Run&_).
assert(Fn:FLOOKUP Yi(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(Yh guestFn_is_valid_versioned_hashes,One)))by(vm_compute;reflexivity).
pose proof(Yal w _ _ _ _ _ _ _ _(proj1 Mw)Fn Look)as ->.
exists w,(set_locals ls(dec_clock w));split;[exact Rw|split;[|reflexivity]].
eapply reached_child;[exact Rw|].
change(child_run(DecCall(strlit "vvh")One(strlit "is_valid_versioned_hashes") [Var Local(strlit "si")]Ycqe)w YAb(set_locals ls(dec_clock w))).
eapply bound_run with(rt:=rt);exists vs;auto.
Qed.
  Theorem Ymvb {F} (start b:state 64 F):mapped start ->reached QG.entry_call start YaM b ->exists e rv mid i v last,reached QG.entry_call start YAb e/\evaluate(YAb,e)=(Some(panSem.Return rv),mid) /\(has_heap mid ->room b<=room mid) /\ reached QG.entry_call start init_body i/\evaluate(init_body,i)=(Some(panSem.Return v),last) /\(has_heap last ->room e<=room last).
Proof.
intros M R.
destruct(Ylgh start b M R)as(e&rv&mid&Re&Ee&Le).
destruct(Ymva start b M R)as(w&e2&Rw&R2&Gw).
pose proof(Ylgb _ _ _(proj1 M)R2 Re)as ->.
destruct(YmvZ start w M Rw)as(i&v&last&Ri&Ei&Li).
exists e,rv,mid,i,v,last;repeat(split;[assumption|]).
intros H;destruct(Li H)as(X&_);unfold room in*;rewrite Gw;exact X.
Qed.
End QewS.
Module QewT.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaVs QaVt QHC QaNU QE3 Qfn QcB Qbl QaM QJ QaS Qo8 Qae Qad QQ QN QT QU QaZ Qda QaO Qac Qdd Qar.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition state_init_guest:=Yh guestFn_state_init.
Local Definition world_store off key:prog 64:=Store(YRF(strlit "ws")(n2w off))(loc key).
Local Definition world_root_prefix:=before_mark YcRn state_init_guest.
Local Lemma world_root_prefix_shape:world_root_prefix=Seq(Ymm(strlit "ws")40) (Seq(world_store 0 "nodedb")(Seq(world_store 8 "state_root") (Seq(world_store 16 "codedb")panLang.Skip))).
Proof. reflexivity. Qed.
Local Lemma world_witness_prefix_keeps {F}(s t:state 64 F) (hp a:word 64):mapped s ->Yn s hp ->w2n a+8<=w2n hp<=w2n Yy ->evaluate(world_root_prefix,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Hp Range Run;rewrite world_root_prefix_shape in Run.
destruct(Ya5 _ _ _ _ Run)as(u&Alloc&Tail).
destruct(Ya5 _ _ _ _ Tail)as(v&PutDb&Rest).
destruct(Ya5 _ _ _ _ Rest)as(w&PutHash&Last).
destruct(Ya5 _ _ _ _ Last)as(z&PutCode&End).
rewrite evaluate_eqn in End;injection End as<-.
destruct(Ytu s u(strlit "ws")40 hp(proj1 M)Hp(proj2 Range)eq_refl Alloc)as(Room&Top&Aligned&G).
assert(Ws:FLOOKUP(globals u)(strlit "ws")=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(H:YaJ(w2n a+8)(globals u)).
{ exists(Yac hp(n2w 40));rewrite G,!FLOOKUP_UPDATE;split;[reflexivity|lia]. }
destruct(Ybr _ _ _ _ PutDb)as(_&Gv).
destruct(Ybr _ _ _ _ PutHash)as(_&Gw).
pose proof(YI _ _ _ _ Alloc M)as Mu.
pose proof(YI _ _ _ _ PutDb Mu)as Mv.
pose proof(YI _ _ _ _ PutHash Mv)as Mw.
rewrite(Ybo8(strlit "ws")(n2w 16)(loc "codedb")eq_refl w z a hp Mw ltac:(rewrite Gw,Gv;exact H)ltac:(rewrite Gw,Gv;exact Ws)(proj1 Range)(proj2 Range)PutCode).
rewrite(Ybo8(strlit "ws")(n2w 8)(loc "state_root")eq_refl v w a hp Mv ltac:(rewrite Gv;exact H)ltac:(rewrite Gv;exact Ws)(proj1 Range)(proj2 Range)PutHash).
rewrite(Ybo8(strlit "ws")(n2w 0)(loc "nodedb")eq_refl u v a hp Mu H Ws(proj1 Range)(proj2 Range)PutDb).
exact(Ybo4 Global(strlit "ws")(strlit "alloc")[Const(n2w 40)] (or_intror eq_refl)s u a M(ex_intro _ hp(conj Hp Range))Alloc).
Qed.
Import Qaq QdDo Qdfd Qdfh QdYM QAM QuF Qav SiteTracker Qdfq.
Definition Ymvc(f:funname):bool:=bool_decide(f=strlit "decode_witness_to_mpt").
Lemma Ymvd {F}(s:state 64 F) (hp fp sp db hash descriptors:word 64)n lo hi:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->w2n descriptors+16*n<=w2n hp ->hi<=w2n hp ->Parameters.sourceBase<=lo ->Ya s(strlit "nodedb")db ->Ya s(strlit "state_root")hash ->YoM s db descriptors n lo hi ->Y9Q state_init_guest s.
Proof.
intros M A O Descs Cap Base Db Hash Owner w W.
pose proof(proj1 A)as Hp.
assert(Top:w2n hp<=w2n Yy)by exact(proj1(proj2 O)).
assert(Sc:excludes_site scan_mark(fun f=>Ymvc f||YlPJ f)state_init_guest=true)by(vm_compute;reflexivity).
destruct(Yh9 scan_mark Ymvc YlPJ decoder_closed state_init_guest s _ w(proj1 M)Sc W eq_refl)as(f&c&pos&args&pc&ls&rt&N&L&Here&En&Inside).
unfold Ymvc in N;apply bool_decide_spec in N;subst f.
change(lreach(Seq(Ymm(strlit "ws")40)(Seq(world_store 0 "nodedb")(Seq(world_store 8 "state_root") (Seq(world_store 16 "codedb")root_binding))))s c pos)in L.
destruct(Yza _ _ _ _ _ _ _ L Here eq_refl)as(x&Alloc&Lx).
destruct(Yza _ _ _ _ _ _ _ Lx Here eq_refl)as(y&PutDb&Ly).
destruct(Yza _ _ _ _ _ _ _ Ly Here eq_refl)as(z&PutHash&Lz).
destruct(Yza _ _ _ _ _ _ _ Lz Here eq_refl)as(u&PutCode&Lu).
destruct(QdDo.lreach_first _ _ _ _ Lu)as[(-> & ->)|(p&v&E&Ll)].
2:{ change(lchild(DecCall(strlit "root")One(strlit "decode_witness_to_mpt") [loc "nodedb";loc "state_root"]YcRR)u p v)in E.
inversion E;subst;pose proof(Y5N _ _ _ _ _ _ Ll Here)as Bad;vm_compute in Bad;discriminate. }
change(YJ(DecCall(strlit "root")One(strlit "decode_witness_to_mpt") [loc "nodedb";loc "state_root"]YcRR) (strlit "decode_witness_to_mpt")args)in Here.
destruct Here as[_<-].
assert(At:reached state_init_guest s root_binding u).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ PutCode)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ PutHash)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ PutDb)].
eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Alloc)]. }
assert(Cut:evaluate(world_root_prefix,s)=(None,u)).
{ rewrite world_root_prefix_shape.
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,Alloc.
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,PutDb.
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,PutHash.
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,PutCode.
rewrite evaluate_eqn;reflexivity. }
assert(Keep:forall a,w2n a+8<=w2n hp ->memory u a=memory s a).
{ intros a Low;exact(world_witness_prefix_keeps s u hp a M Hp(conj Low Top)Cut). }
pose proof(Y4D s u world_root_prefix None(w2n hp)eq_refl M ltac:(exists hp;split;[exact Hp|lia])Cut(or_introl eq_refl))as Floor.
destruct(evaluate_invariants _ _ _ _ Cut)as(Dom&_&Endian&_).
assert(OwnerU:YoM u db descriptors n lo hi).
{ apply(Yckz s u db descriptors n lo hi hp Owner Hp Floor).
- exact Dom.
- exact Endian.
- intros a Above Below;exact(Keep a Below).
- apply(Ycl0 s u descriptors hp n lo hi Descs(proj2(Yckw s db descriptors n lo hi Owner))).
intros a Above Below;exact(Keep a Below). }
assert(Locs:locals u=locals s).
{ rewrite(proj1(Ybr _ _ _ _ PutCode)),(proj1(Ybr _ _ _ _ PutHash)), (proj1(Ybr _ _ _ _ PutDb)).
exact(YavD _ _ _ _ _ Alloc). }
assert(DbU:Ya u(strlit "nodedb")db)by(unfold Ya;rewrite Locs;exact Db).
assert(HashU:Ya u(strlit "state_root")hash)by(unfold Ya;rewrite Locs;exact Hash).
assert(Visit:reached state_init_guest s pc(set_locals ls(dec_clock u))).
{ eapply reached_child;[exact At|eapply bound_run;exact En]. }
destruct En as(vals&Args&Look&_).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite DbU,HashU in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(Yh guestFn_decode_witness_to_mpt,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Inside with reached _ ?entry _ _=>set(en:=entry)in*end.
destruct(Ytu s x(strlit "ws")40 hp(proj1 M)Hp Top eq_refl Alloc)as(Room&Limit&Aligned&G).
assert(Global:globals en=(globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 40)))) |+ (strlit "ws",ValWord hp)).
{ unfold en;cbn[set_locals dec_clock set_clock globals].
rewrite(proj2(Ybr _ _ _ _ PutCode)), (proj2(Ybr _ _ _ _ PutHash)),(proj2(Ybr _ _ _ _ PutDb)).
exact G. }
assert(Map:mapped en)by exact(path_mapped _ _ _ _ M Visit).
assert(Arenas:forall fp sp,YaH s hp fp sp ->YbD hp fp sp ->YaH en(Yac hp(n2w 40))fp sp/\YbD(Yac hp(n2w 40))fp sp).
{ intros fp1 sp1 Ptr(Base1&_&FpFloor&Between&High&_&FpAligned&SpAligned).
split.
- unfold YaH;rewrite Global,!FLOOKUP_UPDATE;exact(conj eq_refl(proj2 Ptr)).
- split;[lia|exact(conj Limit(conj FpFloor(conj Between(conj High(conj Aligned(conj FpAligned SpAligned))))))]. }
destruct(Arenas fp sp A O)as(Ptr&Ord).
exact(YlOn en _ _ _ db hash descriptors n lo hi Map Ptr Ord OwnerU ltac:(lia)ltac:(lia)Base eq_refl eq_refl w Inside).
Qed.
End QewT.
Module QewU.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaVs Qg8 Qae QQ QN QT QU Qdd QJ QaWi QTP QxR Qar QaWd QAr.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition witness_root_body:=Yh guestFn_decode_witness_to_mpt.
Import Qav Qbs Qhz QhI.
Local Abbreviation init_body:=(Yh guestFn_state_init).
Definition Ymve {F}(i:state 64 F):Prop:=exists hp fp sp db hash descriptors n lo hi,mapped i/\YaH i hp fp sp/\YbD hp fp sp/\ w2n descriptors+16*n<=w2n hp/\hi<=w2n hp/\Parameters.sourceBase<=lo/\ Ya i(strlit "nodedb")db/\Ya i(strlit "state_root")hash/\ YoM i db descriptors n lo hi.
Lemma Ymvf {F}(s i:state 64 F)(hp db descriptors:word 64)n lo hi:mapped s ->YZ s ->Yn s hp ->hi<=w2n hp ->Parameters.sourceBase<=lo ->w2n descriptors+16*n<=w2n hp ->Ya s(strlit "nodedb")db ->YoM s db descriptors n lo hi ->reached YcRM s init_body i ->Ymve i.
Proof.
intros M(base&fp&sp&Arena&Ord)Hp Hi Low Descs Db Owner Path.
assert(base=hp)by(pose proof(proj1 Arena)as H;rewrite Hp in H;now injection H).
subst base.
rewrite state_setup_shape in Path.
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&t&E&R)];[discriminate Bad|].
inversion E;subst.
2:{ assert(X:excludes_site YAA YmX YcRr=true)by(vm_compute;reflexivity).
match goal with H:evaluate(_,_)=_|- _=>pose proof(YaR _ _ state_init_exclusions _ _ _ _(proj1(YI _ _ _ _ H M))X R)as Bad;discriminate Bad end. }
destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(pc&t1&Edge&More)];[discriminate Bad|].
inversion Edge;subst. rename t into s.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(args&Args&Look&_)end.
pose proof Args as ActualArgs.
cbn[YFS extra.OPT_MMAP]in Args.
change(eval s(Var Local(strlit "nodedb")))with(FLOOKUP(locals s)(strlit "nodedb"))in Args.
change(eval s(Var Local(strlit "codedb")))with(FLOOKUP(locals s)(strlit "codedb"))in Args.
rewrite Db in Args;cbn[option.OPTION_BIND]in Args.
destruct(eval s(YjY(strlit "parent")32))as[h|]eqn:H in Args;[|discriminate Args].
destruct(YgT _ _ _ H)as(hash& ->).
destruct(FLOOKUP(locals s)(strlit "codedb"))as[c|]eqn:C in Args;[|discriminate Args].
injection Args as<-.
pose proof Look as EntryLook.
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)], (Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of More with reached _ ?entry _ _=>set(en:=entry)in*end.
assert(Same:en=i).
{ exact(YcdA YAA YmX state_init_exclusions init_body en en i init_body ltac:(vm_compute;reflexivity) (proj1 M)eq_refl(reached_root _ _)More). }
subst i;exists hp,fp,sp,db,hash,descriptors,n,lo,hi.
exact(conj M(conj Arena(conj Ord(conj Descs(conj Hi(conj Low(conj eq_refl(conj eq_refl Owner)))))))).
Qed.
End QewU.
Module QewV.
Import Qav.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qav QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QiB Qda QaM QaX QZ Qa2 Qax Qa7 Qar Qad Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaB QaS Qg2 QtU QbN Qpy Qbg QiP Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaS Qac QaQ QcB QaZ Qan Qaa QU.
Import asm.
Import QxR QaB.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Qaa Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QjN QaHG QaHK QaHH Qah Qaw Qbs QgN QaI9.
Example origin_setup_excluded_callers:forallb(YaD YAA YmX)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Ymvg(q:prog 64):=forall F root(start s u:state 64 F)p,mapped start ->reached root start q s ->reached q s p u ->YAA p=true ->exists d c,reached root start Yf4 d/\evaluate(Yf4,d)=(None,c) /\reached Ynw c p u.
Lemma Ymvh a b:YAA(Seq a b)=false ->excludes_site YAA YmX a=true ->Ymvg b ->Ymvg(Seq a b).
Proof.
intros Off X T F root start s u p M At Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(YaR _ _ origin_setup_excluded_callers _ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma Ymvi k sh e b:Ymvg b ->Ymvg(Dec k sh e b).
Proof.
intros T F root start s u p M At Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma Ymvj k sh args b:YAA(DecCall k sh(strlit "alloc")args b)=false ->Ymvg b ->Ymvg(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI _ _ origin_setup_excluded_callers _ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaR _ _ origin_setup_excluded_callers q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma Ymvk:Ymvg(Seq Yf4 Ynw).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaR _ _ origin_setup_excluded_callers Yf4 _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;eassumption.
Qed.
Theorem Ymvl:Ymvg(Yh guestFn_main).
Proof. repeat first[exact Ymvk|apply Ymvh;[reflexivity|reflexivity|]|apply Ymvj;[reflexivity|]|apply Ymvi]. Qed.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qav QaH QG.
Import asm.
Import panLang.
Import Qaf QU QiB Qda QaM QaX QZ Qa2 Qax Qa7 Qar Qad Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaB QaS Qg2 QtU QbN Qpy Qbg QiP Qae.
Import alignment.
Import Qag Qf0 QaS Qac QaQ QcB QaZ Qan Qaa QU.
Import asm.
Import QxR QaB QaGV Qa6l.
Import Qaa Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QjN QaHG QaHK QaHH Qah Qaw Qbs QaHn QaHq QgN QaHo QaHp.
Lemma Ymvm {F}(c u:state 64 F)p si low:mapped c ->Ya c(strlit "si")si ->YaJ low(globals c) ->reached Ynw c p u ->YAA p=true ->exists h t root,Ya h(strlit "si")si/\Ya h(strlit "root")root/\memory h=memory c/\ low<=w2n root/\Yn h(Yac root(n2w 32)) /\w2n root+32<=w2n(Yac root(n2w 32)) /\ w2n(Yac root(n2w 32))<=w2n Yy/\reached Ynw c payload_hash_call h/\ evaluate(payload_hash_call,h)=(None,t) /\reached Ya1m t p u.
Proof.
intros M Si(root&Ptr&Low&Fit)Path Mark;pose proof(proj1 M)as C.
destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&en&Edge&Tail)];[discriminate Mark|].
unfold Ynw in Edge;inversion Edge;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI _ _ origin_setup_excluded_callers _ _ _ _ _ _ C En eq_refl)as X end.
lazymatch type of Tail with reached ?body ?st _ _=>pose proof(YaR _ _ origin_setup_excluded_callers body st p u C X Tail);congruence end.
- lazymatch goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&Args&L&Tick)end.
injection Args as<-;unfold lookup_code in L;rewrite C,Yey in L;destruct(_&&_)%bool in L;[injection L as B S T;rewrite<- B,<- S in*|discriminate L].
lazymatch goal with Run:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>destruct(Yd8 st z(n2w 32)v C eq_refl Run)as(r&Hp&Room&Ceiling& -> &Mem&G)end.
change(FLOOKUP(globals c)(strlit "heap_ptr")=Some(ValWord r))in Hp;rewrite Ptr in Hp;injection Hp as<-.
specialize(Room Fit);change(w2n root+32<=w2n(Yac root(n2w 32)))in Room.
lazymatch type of Tail with reached _ ?st _ _=>set(h:=st)in*end.
assert(Here:reached Ynw c hash_then_verify h)by(eapply reached_child;[apply reached_root|exact Edge]).
change(reached hash_then_verify h p u)in Tail.
assert(Ch:code h=Yi)by exact(YN _ _ C _ _ Here).
destruct(Ya3 _ _ _ _ Tail)as[(<- &_)|(q&v&Step&More)];[discriminate Mark|].
unfold hash_then_verify in Step;inversion Step;subst.
+lazymatch type of More with reached ?body ?st _ _=>pose proof(YaR _ _ origin_setup_excluded_callers payload_hash_call st p u Ch eq_refl More);congruence end.
+exists h,v,root;split;[unfold h,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|].
split;[apply YaS|];split;[exact Mem|];split;[exact Low|];split.
*unfold h,Yn;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
*split;[exact Room|];split;[exact Ceiling|];split;[eapply reached_child;[exact Here|apply seq_left_run]|];split;eassumption.
Qed.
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
Import QN QT QU Qaa QaM Qda Qbg QJ QQ Qad Q3a Q2t Q5i QaZ QaX Q13 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QgN Qav QjN Qac QxR Qbs QbN QaHQ QaVS.
Definition Ymvn(q:prog 64):=forall F(s u:state 64 F)p si,code s=Yi ->Ya s(strlit "si")si ->reached q s p u ->YAA p=true ->exists b,reached attempt_body b p u/\Ya b(strlit "si")si/\memory b=memory s/\globals b=globals s/\code b=code s/\ memaddrs b=memaddrs s.
Lemma Ymvo:Ymvn attempt_body.
Proof. intros F s u p si C Si Path _;exists s;repeat split;assumption. Qed.
Lemma Ymvp k sh e q:k<>strlit "si" ->Ymvn q ->Ymvn(Dec k sh e q).
Proof.
intros Ne Next F s u p si C Si Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u p si C ltac:(apply Yat;assumption)Tail Mark)end.
Qed.
Lemma Ymvq q rest:YAA(Seq q rest)=false ->excludes_site YAA YmX rest=true ->Ymvn q ->Ymvn(Seq q rest).
Proof.
intros Off Ex Next F s u p si C Si Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[congruence|].
assert(Cz:code z=Yi)by(eapply YfE;eassumption).
inversion Edge;subst;[eapply Next;eassumption|].
pose proof(YaR _ _ origin_setup_excluded_callers _ _ _ _ Cz Ex Tail);congruence.
Qed.
Lemma Ymvr {F} f child sh(s u:state 64 F)si pc ls rt p:FLOOKUP Yi f=Some([(strlit "si",One)],(child,sh)) ->Ymvn child ->code s=Yi ->Ya s(strlit "si")si ->QJ.entry_call s f[loc "si"]pc ls rt ->reached pc(set_locals ls(dec_clock s))p u ->YAA p=true ->exists b,reached attempt_body b p u/\Ya b(strlit "si")si/\memory b=memory s/\globals b=globals s/\code b=code s/\ memaddrs b=memaddrs s.
Proof.
intros Fn Next C Si(vs&Args&Look&_)Tail Mark;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as Body L S;subst pc ls rt|discriminate].
lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u p si C eq_refl Tail Mark)end.
Qed.
Lemma Ymvs dst tag key handler f child sh:FLOOKUP Yi f=Some([(strlit "si",One)],(child,sh)) ->Ymvn child ->excludes_site YAA YmX handler=true ->Ymvn(panLang.Call(Some(dst,Some(tag,(key,handler))))f[loc "si"]).
Proof.
intros Fn Next Ex F s u p si C Si Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[discriminate Mark|].
assert(Cz:code z=Yi)by(eapply YfE;eassumption).
inversion Edge;subst;[eapply Ymvr;eassumption|pose proof(YaR _ _ origin_setup_excluded_callers _ _ _ _ Cz Ex Tail);congruence].
Qed.
Lemma Ymvt key sh f child rt q:FLOOKUP Yi f=Some([(strlit "si",One)],(child,rt)) ->Ymvn child ->YAA(DecCall key sh f[loc "si"]q)=false ->excludes_site YAA YmX q=true ->Ymvn(DecCall key sh f[loc "si"]q).
Proof.
intros Fn Next NotHere Ex F s u p si C Si Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[congruence|].
assert(Cz:code z=Yi)by(eapply YfE;eassumption).
inversion Edge;subst;[eapply Ymvr;eassumption|pose proof(YaR _ _ origin_setup_excluded_callers _ _ _ _ Cz Ex Tail);congruence].
Qed.
Lemma Ymvu:Ymvn(Yh guestFn_attempt_l1).
Proof.
apply Ymvp;[discriminate|].
apply Ymvq;[reflexivity|reflexivity|].
eapply Ymvs with(child:=Yh guestFn_run_attempt)(sh:=One);[vm_compute;reflexivity|exact Ymvo|reflexivity].
Qed.
Lemma Ymvv:Ymvn(Yh guestFn_attempt_l2).
Proof.
apply Ymvp;[discriminate|].
apply Ymvq;[reflexivity|reflexivity|].
eapply Ymvs with(child:=Yh guestFn_attempt_l1)(sh:=One);[vm_compute;reflexivity|exact Ymvu|reflexivity].
Qed.
Lemma Ymvw:Ymvn(Yh guestFn_attempt_l3).
Proof.
apply Ymvp;[discriminate|].
apply Ymvq;[reflexivity|reflexivity|].
eapply Ymvs with(child:=Yh guestFn_attempt_l2)(sh:=One);[vm_compute;reflexivity|exact Ymvv|reflexivity].
Qed.
Lemma Ymvx:Ymvn(Yh guestFn_attempt_l4).
Proof.
apply Ymvp;[discriminate|].
apply Ymvq;[reflexivity|reflexivity|].
eapply Ymvs with(child:=Yh guestFn_attempt_l3)(sh:=One);[vm_compute;reflexivity|exact Ymvw|reflexivity].
Qed.
Lemma Ymvy:Ymvn(Yh guestFn_attempt_l5).
Proof.
apply Ymvp;[discriminate|].
apply Ymvq;[reflexivity|reflexivity|].
eapply Ymvs with(child:=Yh guestFn_attempt_l4)(sh:=One);[vm_compute;reflexivity|exact Ymvx|reflexivity].
Qed.
Lemma Ymvz:Ymvn(Yh guestFn_attempt_l6).
Proof.
apply Ymvp;[discriminate|].
apply Ymvq;[reflexivity|reflexivity|].
eapply Ymvs with(child:=Yh guestFn_attempt_l5)(sh:=One);[vm_compute;reflexivity|exact Ymvy|reflexivity].
Qed.
Lemma Ymw0:Ymvn(Yh guestFn_attempt_l7).
Proof.
apply Ymvp;[discriminate|].
apply Ymvq;[reflexivity|reflexivity|].
eapply Ymvs with(child:=Yh guestFn_attempt_l6)(sh:=One);[vm_compute;reflexivity|exact Ymvz|reflexivity].
Qed.
Lemma Ymw1:Ymvn(Yh guestFn_verify_stateless_new_payload).
Proof.
do 2(apply Ymvp;[discriminate|]).
apply Ymvq;[reflexivity|reflexivity|].
eapply Ymvs with(child:=Yh guestFn_attempt_l7)(sh:=One);[vm_compute;reflexivity|exact Ymw0|reflexivity].
Qed.
Lemma Ymw2:Ymvn Ya1m.
Proof.
eapply Ymvt with(child:=Yh guestFn_verify_stateless_new_payload)(rt:=One); [vm_compute;reflexivity|exact Ymw1|reflexivity|reflexivity].
Qed.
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
Import QN QT QU Qaa QaM Qda Qbg QJ QQ Qad Q3a Q2t Q5i QaZ QaX Q13 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGm QaH7 QaH6 QaH8 QaM QgI Qax QaGn QaGo Qac QaB QLW Qad Qae QZ QaGp QaGk QaGi Qaf Qaa QaGa Q1U Q13 QaLX.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaHC QaHB QLW QxR QaHF QaHE QjN QaHn QaHK QaHH Qah Qaw Qbs QaHs QaHr Qag QaZ QaUv QaUw QaI9 QaLX QaJ7 QaIU QaI7 QaS.
Local Opaque guestAst evaluate_decls.
Import QaUx QaHq QaHp QaHo QaV0 QcB Qan Qar QaV5 QkH Qag QaB QaVR QaVL QaVS Qd4 QaHQ QaVu QaVw Qmf.
Theorem Ymw3 input ctxt s0 k d c p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yf4 d ->evaluate(Yf4,d)=(None,c) ->reached Ynw c p u ->YAA p=true ->exists si pl fin key b,reached attempt_body b p u/\mapped b/\YaJ(w2n fin)(globals b) /\ Ya b(strlit "si")si/\memory b si=Word pl/\w2n si+96<=w2n pl/\ FLOOKUP(globals(YcC start))(strlit "mpt_key_scratch")=Some(ValWord key) /\ w2n YG<=w2n key/\w2n key+16<=w2n si/\YciV b pl fin/\YZ b/\Yb5 b YcZ YcY YG/\ (exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ FLOOKUP(globals(YcC start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\ (exists n m,Yl b si 48=Word(n2w n) /\n<1073741824/\Yl b si 64=Word(n2w m) /\m<1073741824) /\ w2n si+96<=w2n fin/\ (forall digits,Yn(YcC start)digits ->w2n digits+640<=w2n si) /\ (exists lo arr count,w2n YG+16<=lo/\Ycl2 b si arr count lo/\w2n arr+16*count<=w2n fin).
Proof.
intros D start At Dec Path Mark.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YI _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(Ycio input ctxt s0 k d c D At Dec)as(base&key&endp&Hp&Key&Front&KBase&HpD&Dc&Hsi&Obj&Desc).
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yac si(n2w 96))in*.
destruct(YchF input ctxt s0 k d c D At Dec)as(other&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
unfold Yn in Hp,Hb;rewrite Hp in Hb;injection Hb as<-;fold si in Si,Layout.
unfold Yn in HpD,Hfin;rewrite Hfin in HpD;injection HpD as<-.
assert(Floor:YaJ(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(Ymvm c u p si(w2n fin)Mc Si Floor Path Mark)as(h&t&root&Sih&Rth&Mem&Above&Heap&Room&Hi&Rh&Hash&Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yaf _ _ Post Ynw c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(YchI h t si root(Yac root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)ltac:(pose proof(w2n_lt(Yac root(n2w 32)));lia)ltac:(rewrite Mem;apply(YchG _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss&SiRoom&pl' &rq&n&P&_&_&_&_&_&_&Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as<-.
destruct Input as(Sp&PlRoom&_).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite<-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(Yc4F input ctxt s0 k d c D At Dec)as(base' &Hb' &hp' &G' &Span&_).
unfold Yn in Hb';rewrite Hp in Hb';injection Hb' as<-.
change(Yn c hp')in G';unfold Yn in G';rewrite Hfin in G';injection G' as<-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaJ(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(YchK h t _ Mh);[exists(Yac root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yaa _ _ _ D).
destruct(YchY start d c h t base M Base At Dec Rh Hash Hp)as(AtArena&Sponge&FrontSi&BaseCap).
destruct(Yc41 input ctxt s0 k d c D At Dec)as(bb&PtrB&_&_&_&Gap).
unfold Yn in PtrB;rewrite Hp in PtrB;injection PtrB as<-;fold si in Gap.
rewrite Yq in Gap by(change(w2n Yy)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yy)by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(YaAF si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yy-w2n si);lia|apply WORD_LS;lia]))as Space;change(w2n si+96<=w2n(Yac si(n2w 96)))in Space;lia. }
assert(HsiT:Ya t(strlit "si")si)by(unfold Ya;rewrite(proj1(Yy4 _ _ _ _ Hash));exact Sih).
pose proof(YI _ _ _ _ Hash Mh)as Mt.
destruct(Ymw2 _ t u p si(proj1 Mt)HsiT Rt Mark)as(b&Reach&Sb&MemB&Gb&Cb&Db).
exists si,pl,fin,key,b;split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(YchK h t _ Mh);[exists(Yac root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split;[apply(YciW c b pl fin fin Desc(N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold YZ,YaH in*;rewrite Gb;exact AtArena|split;[unfold Yb5 in*;rewrite Gb;exact Sponge|split]].
+destruct(YcFo start d Yf4 M Base eq_refl At)as(out&Init&DOut&hp0&H0&R0).
rewrite Hp in H0;injection H0 as<-.
pose proof(Yao _ _(proj1 mpt_scratch_checks)(Yf4,d)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Dec)as DcOut.
pose proof(proj2(Yaf _ _(proj1 mpt_scratch_checks)Ynw c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(Yao _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|].
split;[exact Init|lia].
+split.
*destruct(Ychl input ctxt s0 k d c base(strlit "st0")40(or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns&N&Bn).
destruct(Ychl input ctxt s0 k d c base(strlit "cd")56(or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m&MM&Bm).
exists ns,m;unfold Yl in*;fold si in N,MM;rewrite MemB,!Saved by(rewrite Yq;pose proof(w2n_lt fin);lia);auto.
*split;[lia|split].
{ intros digits Before.
destruct(YclC start d Yf4 M Base(YHD _ _ D)eq_refl At)as(w&Startup&_&limit&DigitHeap&Fits&_).
unfold Yn in Before,Startup;rewrite Before in Startup;injection Startup as<-.
rewrite Hp in DigitHeap;injection DigitHeap as<-;lia. }
destruct(Ycl8 input ctxt s0 k d c D At Dec)as(original&Origin&_&arr&count&Rows&top&Top&Fit).
unfold Yn in Origin;rewrite Hp in Origin;injection Origin as<-.
rewrite Hfin in Top;injection Top as<-;fold si in Rows.
exists(w2n base),arr,count;split.
{ lia. }
split;[|lia].
apply(Ycl4 c b si arr fin count(w2n base)ltac:(lia)ltac:(lia));[|exact Rows].
intros a Below Until;rewrite MemB;apply Saved;lia.
Qed.
End QewV.
Module QewW.
Import Qav QewV.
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
Import QN QT QU QaM Qbg QJ QQ QaZ QaX Qa5 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qav QxR Qbs QaHQ QZ Qdd QTP QtK.
Import QaW0 QaHS QaHR.
Lemma Ymw4 {F}(s u:state 64 F)p si pl:reached attempt_body s p u ->YAA p=true ->Ya s(strlit "si")si ->memory s si=panSem.Word pl ->let v:=set_var(strlit "pl")(ValWord pl)s in reached attempt_validation v p u/\Ya v(strlit "pl")pl/\Ya v(strlit "si")si.
Proof.
intros Path Mark Si M v;rewrite attempt_validation_prefix in Path.
destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with H:eval _ _=Some ?w|-_=>destruct(YgT _ _ _ H)as(ptr& ->);pose proof(YlY _ _ _ _(Ybj _ _ _(n2w 0)Si)H)as X;rewrite(proj1 WORD_ADD_0),M in X;injection X as<- end.
split;[|split;[apply YaS|apply Yat;[discriminate|exact Si]]].
destruct(Ya3 _ _ _ _ Tail)as[(<- &_)|(a&t&Step&More)];[discriminate Mark|].
inversion Step;subst.
- destruct(Ya3 _ _ _ _ More)as[(<- &_)|(q&z&Impossible&_)];[discriminate Mark|inversion Impossible].
- match goal with H:evaluate(panLang.Skip,_)=_|-_=>rewrite evaluate_eqn in H;cbn[evaluate_body]in H;injection H as<- end;exact More.
Qed.
Theorem Ymw5 {F}(s u:state 64 F)p si:code s=Yi ->Ya s(strlit "si")si ->reached attempt_validation s p u ->YAA p=true ->exists arr n en mid ret,Yl s si 72=panSem.Word arr/\Yl s si 80=panSem.Word n/\w2n n<=256/\ code en=code s/\memaddrs en=memaddrs s/\memory en=memory s/\globals en=globals s/\Ya en(strlit "arr")arr/\Ya en(strlit "n")n/\ evaluate(headers_body,en)=(Some(panSem.Return ret),mid) /\ reached headers_after(set_var(strlit "vh")ret(set_locals(locals s)mid))p u.
Proof.
intros C Si Path Mark;rewrite headers_prefix in Path.
destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(YeI _ _ origin_setup_excluded_callers _ _ _ _ _ _ C E eq_refl)as X end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaR _ _ origin_setup_excluded_callers _ en p u C X Tail);congruence end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&_)end.
cbn[extra.OPT_MMAP]in Args.
destruct(eval s(YjY(strlit "si")72))as[a|]eqn:A;[|discriminate Args].
destruct(eval s(YjY(strlit "si")80))as[b|]eqn:B;[|discriminate Args].
destruct(YgT _ _ _ A)as(arr& ->);destruct(YgT _ _ _ B)as(n& ->);injection Args as<-.
rewrite C in Look;apply headers_source_lookup in Look as(-> & -> &Shape).
match goal with E:evaluate(headers_body,?en)=(Some(panSem.Return ?ret),?mid)|-_=>exists arr,n,en,mid,ret;destruct(returning_header_count _ _ _ E)as(v&V&Le);change(Some(ValWord n)=Some(ValWord v))in V;injection V as<- end.
split;[exact(YlY _ _ _ _(Ybj _ _ _ _ Si)A)|].
split;[exact(YlY _ _ _ _(Ybj _ _ _ _ Si)B)|].
repeat split;assumption||reflexivity.
Qed.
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
Import QN QT QU QaM Qbg QJ QQ QaZ QaX Qa5 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qav QxR Qbs QaHQ QZ Qdd QTP QaHS QQ QtU QaHU Qg2 QaB Qar.
Import Parameters.
Import QaB ProtectedGlobal.
Import alignment.
Import QaHR QaHS QaVy QmQ Qag.
Local Opaque guestAst evaluate functions.
Import QaVz QkH QaW0 QaNS.
Theorem Ymw6 {F}(s u:state 64 F)p si pl high st pad out:mapped s ->Yqp s high st pad out ->Ya s(strlit "si")si ->Ya s(strlit "pl")pl ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n si+8<=high ->reached QaHR.attempt_validation s p u ->YAA p=true ->exists v,reached QaHS.headers_after v p u/\mapped v/\Yqp v high st pad out/\ Ya v(strlit "si")si/\Ya v(strlit "pl")pl/\ forall a,w2n si<=w2n a ->w2n a+8<=high ->memory v a=memory s a.
Proof.
intros M((hp&fp&sp&P&O) & (other&Ptr&Floor&Cap) &St&Pad&Out)Si Pl As Ap S B Size Path Mark.
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(Ymw5 s u p si(proj1 M)Si Path Mark)as(arr&n&en&mid&ret&A&N&Count&C&D&Mem&G&Ae&Ne&Run&Suffix).
assert(Me:mapped en)by(split;[rewrite C;apply M|rewrite D;apply M]).
assert(Pe:YaH en hp fp sp)by(unfold YaH;rewrite G;exact P).
pose proof(fun a L R Top=>YclE en mid hp fp sp st pad a ret Me Pe O ltac:(rewrite G;exact St)ltac:(rewrite G;exact Pad)As Ap L R Top Run)as Keep.
destruct(Keep si S B ltac:(lia))as(fin&Grow&Pf&Of&SiMem).
lazymatch type of Suffix with reached _ ?v _ _=>exists v end.
split;[exact Suffix|];split;[exact(YI _ en _ _ Run Me)|].
split.
{ split;[exists fin,fp,sp;auto|];split.
- exists fin;split;[exact(proj1 Pf)|];destruct Of as(_&Bound&_);change(w2n fin<=scratchStart)in Bound;split;[lia|exact Bound].
- destruct(proj1(andb_true_iff _ _)headers_scratch_keys)as(Ks&Kp).
destruct(proj1(andb_true_iff _ _)checked_scratch_keys)as(Ts&Tp).
split;[etransitivity;[exact(Yao _ _ Ts(_,en) (proj1 Me)Ks _ _ Run)|cbn[snd];rewrite G;exact St]|].
split;[etransitivity;[exact(Yao _ _ Tp(_,en) (proj1 Me)Kp _ _ Run)|cbn[snd];rewrite G;exact Pad]|].
etransitivity;[exact(Yao _ _(proj1 mpt_scratch_checks)(headers_body,en)(proj1 Me)eq_refl _ _ Run)|cbn[snd];rewrite G;exact Out]. }
split;[apply Yat;[discriminate|exact Si]|];split;[apply Yat;[discriminate|exact Pl]|].
intros a Low High;destruct(Keep a ltac:(lia)ltac:(lia)ltac:(lia))as(_&_&_&_&Saved).
change(memory mid a=memory s a);rewrite Saved,Mem;reflexivity.
Qed.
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
Import QN QT QU QaM Qbg QJ QQ QaZ QaX Qa5 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qav QxR Qbs QaHQ QZ Qdd QTP QaHS QaNZ QAH QtK QaNa QaWG.
Definition Ymw7 {F}(a b:prog 64)(s:state 64 F)p u:YAA(Seq a b)=false ->code s=Yi ->excludes_site YAA YmX a=true ->reached(Seq a b)s p u ->YAA p=true ->exists z,evaluate(a,s)=(None,z) /\ reached b z p u.
Proof.
intros Off C X Path Mark;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(q&z&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(YaR _ _ origin_setup_excluded_callers _ _ _ _ C X Tail);congruence.
- eexists;split;eassumption.
Qed.
Definition Ymw8(b:prog 64) :=forall F(s u:state 64 F)p,code s=Yi ->reached b s p u ->YAA p=true ->exists v,reached payload_gas_suffix v p u/\layout_agrees v s.
Lemma Ymw9 k sh e b:(k=strlit "nh" \/k=strlit "parent") ->Ymw8 b ->Ymw8(Dec k sh e b).
Proof.
intros Ne Next F s u p C R Mark;destruct(Ya3 _ _ _ _ R)as[(<- &_)|(q&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?st _ _=>destruct(Next F st u p C Tail Mark)as(v&V&H)end.
exists v;split;[exact V|];intros l g N P B G;rewrite(H l g N P B G);destruct Ne as[->| ->];unfold layout_view;cbn[set_var set_locals locals globals memory memaddrs];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma YmwA a b:YAA(Seq a b)=false ->excludes_site YAA YmX a=true -> (forall F(s t:state 64 F),evaluate(a,s)=(None,t) ->layout_agrees t s) ->Ymw8 b ->Ymw8(Seq a b).
Proof.
intros Off X Keep Next F s u p C R Mark;destruct(Ymw7 _ _ _ _ _ Off C X R Mark)as(z&E&Tail).
destruct(Next F z u p ltac:(rewrite(evaluate_code_invariant _ _ _ _ E);exact C)Tail Mark)as(v&V&H).
exists v;split;[exact V|];intros l g N P B G;exact(eq_trans(H l g N P B G) (Keep F s z E l g N P B G)).
Qed.
Lemma YmwB k e b:(k=strlit "block_hashes" \/k=strlit "block_hashes_n") ->Ymw8 b ->Ymw8(Seq(Assign Global k e)b).
Proof.
intros Ne P;apply YmwA;[reflexivity|reflexivity| |exact P].
intros F s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];try discriminate E;injection E as<-.
intros l g N Fresh B G;destruct Ne as[->| ->];unfold layout_view;cbn[set_kvar set_global set_globals locals globals memory memaddrs];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma YmwC a b:YAA(Seq a b)=false ->excludes_site YAA YmX a=true ->is_raise_guard a=true ->Ymw8 b ->Ymw8(Seq a b).
Proof.
intros Off X G P;apply YmwA;[exact Off|exact X| |exact P];intros F s t E;destruct(YcRj _ G _ _ _ E(or_introl eq_refl))as(_& ->);red;reflexivity.
Qed.
Theorem YmwD:Ymw8 headers_after.
Proof.
unfold headers_after,QaHR.attempt_validation,attempt_body,Yh,guestFn_run_attempt;cbn iota.
apply Ymw9;[auto|];apply YmwC;[reflexivity|reflexivity|reflexivity|];apply Ymw9;[auto|].
apply YmwB;[auto|];apply YmwB;[auto|];apply YmwC;[reflexivity|reflexivity|reflexivity|];apply YmwC;[reflexivity|reflexivity|reflexivity|].
intros F s u p C R Mark;exists s;split;[exact R|red;reflexivity].
Qed.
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
Import QN QT QU QaM Qbg QJ QQ QaZ QaX Qa5 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qav QxR Qbs QaHQ QZ Qdd QTP QaHS QaNZ QAH QtK QaNa QaWE QaWF.
Theorem YmwE {F}(s u:state 64 F)p pl:code s=Yi ->Ya s(strlit "pl")pl ->reached payload_gas_suffix s p u ->YAA p=true ->exists v,reached db_bindings v p u/\memory v=memory s/\globals v=globals s/\Ya v(strlit "pl")pl/\ memaddrs v=memaddrs s/\(forall l,l<>strlit "gas_ok" ->FLOOKUP(locals v)l=FLOOKUP(locals s)l).
Proof.
intros C P Path Mark;rewrite gas_limit_to_database in Path;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(b&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(YeI _ _ origin_setup_excluded_callers _ _ _ _ _ _ C E eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaR _ _ origin_setup_excluded_callers _ en p u C No Tail);congruence end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&Clock)end.
cbn[gas_limit_args extra.OPT_MMAP]in Args;destruct(eval s(YjY(strlit "pl")88))as[a|]eqn:A;[|discriminate Args];destruct(eval s(YjY(strlit "parent")104))as[b|]eqn:B;[|discriminate Args];injection Args as<-.
destruct(YgT _ _ _ A)as(lim& ->);destruct(YgT _ _ _ B)as(parent& ->).
assert(Fn:FLOOKUP Yi(strlit "check_gas_limit")=Some([(strlit "gas_limit",One);(strlit "parent_gas_limit",One)],(Ycle,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as PC LS RT;subst|discriminate Look].
lazymatch type of Tail with reached _ ?st _ _=>set(bound:=st)in*end.
match goal with Body:evaluate(Ycle,?en)=(Some(panSem.Return ?rv),?mid)|-_=>pose proof(Yclk en mid parent rv C eq_refl Body)as Data;assert(Cb:code bound=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C));assert(Value:FLOOKUP(locals bound)(strlit "gas_ok")=Some rv)by(unfold bound;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity)end.
destruct(Ymw7 gas_ok_gate db_bindings bound p u eq_refl Cb eq_refl Tail Mark)as(v&Passed&R).
pose proof(YcRf _ _ _ _ _ Passed)as ->;exists bound;split;[exact R|];split;[exact(f_equal fst Data)|];split;[exact(f_equal snd Data)|];split;[apply Yat;[discriminate|exact P]|idtac].
split;[match goal with Body:evaluate(Ycle,_)=_|-_=>exact(proj1(evaluate_invariants _ _ _ _ Body))end|].
intros l Ne;unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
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
Import QN QT QU QaM Qbg QJ QQ QaZ QaX Qa5 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM QgI QaB Qdd QZ.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QxR Qbs Qag QaZ.
Local Opaque guestAst evaluate_decls.
Import Qar QaHQ QaHR QaHS QaVz QaNa QaWF QaWG QaNS.
Theorem YmwF {F}(h u:state 64 F)p si pl high st pad out:mapped h ->Yqp h high st pad out ->Ya h(strlit "si")si ->Ya h(strlit "pl")pl ->reached QaHS.headers_after h p u ->YAA p=true ->exists b,reached db_bindings b p u/\mapped b/\Yqp b high st pad out/\Ya b(strlit "si")si/\Ya b(strlit "pl")pl/\memory b=memory h.
Proof.
intros M(Arena&Floor&St&Pad&Out)Si Pl Rest Mark.
destruct(YmwD _ h u p(proj1 M)Rest Mark)as(v&R&View).
assert(L:forall l,strlit "nh"<>l ->strlit "parent"<>l ->FLOOKUP(locals v)l=FLOOKUP(locals h)l).
{ intros l N P;exact(f_equal(fun x=>fst(fst(fst x))) (View l(strlit "heap_ptr")N P ltac:(discriminate)ltac:(discriminate))). }
assert(G:forall g,strlit "block_hashes"<>g ->strlit "block_hashes_n"<>g ->FLOOKUP(globals v)g=FLOOKUP(globals h)g).
{ intros g B N;exact(f_equal(fun x=>snd(fst(fst x))) (View(strlit "si")g ltac:(discriminate)ltac:(discriminate)B N)). }
pose proof(View(strlit "si")(strlit "heap_ptr")ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate))as Fixed.
pose proof(f_equal(fun x=>snd(fst x))Fixed)as Mem;change(memory v=memory h)in Mem.
pose proof(f_equal snd Fixed)as Dom;change(memaddrs v=memaddrs h)in Dom.
assert(Cv:code v=Yi)by(rewrite<-(YlT _ _ _ _ R),(YlT _ _ _ _ Rest);apply M).
assert(Pv:Ya v(strlit "pl")pl)by(unfold Ya;rewrite L by discriminate;exact Pl).
destruct(YmwE v u p pl Cv Pv R Mark)as(b&Rb&Mb&Gb&Pb&Db&Lb).
exists b;split;[exact Rb|].
assert(Cb:code b=Yi)by(rewrite<-(YlT _ _ _ _ Rb),(YlT _ _ _ _ R);exact Cv).
split;[split;[exact Cb|rewrite Db,Dom;apply M]|].
split.
{ split.
- destruct Arena as(hp&fp&sp& (H&Fp&Sp) &A);exists hp,fp,sp;split;[unfold YaH;rewrite Gb;repeat rewrite G by discriminate;auto|exact A].
- split;[destruct Floor as(hp&H&Span);exists hp;rewrite Gb,G by discriminate;auto|].
rewrite Gb;repeat rewrite G by discriminate;auto. }
split;[unfold Ya;rewrite Lb,L by discriminate;exact Si|];split;[exact Pb|exact(eq_trans Mb Mem)].
Qed.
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
Import QT QU QN Qbg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import QQ QaZ QZ QTP Qdd QJ QaNL.
Import alignment.
Import Qar QaNS Qbs Qav.
Lemma YmwG {F}(s u:state 64 F)key off q p:code s=Yi ->YAA p=true ->reached(DecCall key One(strlit "nodedb_build")(witness_database_args off)q)s p u ->exists pc ls rt ret t,QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)pc ls rt/\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) /\reached q(set_var key ret(set_locals(locals s)t))p u.
Proof.
intros C Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- &_)|(pc&b&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(YeI _ _ origin_setup_excluded_callers _ _ _ _ _ _ C H eq_refl)as Ex end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaR _ _ origin_setup_excluded_callers _ en _ _ C Ex Tail);congruence end.
- do 5 eexists;split;[eassumption|];split;eassumption.
Qed.
End QewW.
Module QewX.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QZ QU QaNT QaNS Qbg Qaa QQ QaWO Qhz QJ QaWN QN QaNL Qae QaVb Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma witness_workspace_frontier {F}(s:state 64 F)low st pad out:Yqp s low st pad out ->exists hp,Yn s hp/\sourceBase<=w2n hp<=w2n Yy/\low<=w2n hp/\w2n hp mod 8=0.
Proof.
intros((hp&fp&sp& (Hp&_) &Base&_&_&_&_&Al&_) & (q&Q&Floor&Top) &_).
rewrite Hp in Q;injection Q as<-.
apply aligned_iff in Al.
exists hp;exact(conj Hp(conj(conj Base Top)(conj Floor Al))).
Qed.
Import QdeS.
Import Qav QewU QewW QT.
Local Abbreviation init_body:=(Yh guestFn_state_init).
Theorem database_seed {F}(s u:state 64 F) (si descriptors st pad out:word 64)n m lo hi high:mapped s ->Yqp s high st pad out ->Ya s(strlit "si")si ->Yl s si 40=panSem.Word descriptors ->Yl s si 48=panSem.Word(n2w n) ->Yl s si 64=panSem.Word(n2w m) ->n<1073741824 ->m<1073741824 ->YG2 s descriptors n lo hi ->sourceBase<=w2n si ->hi<=high ->w2n descriptors+16*n<=high -> (0<n ->w2n si+96<=w2n descriptors) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n out+32<=w2n si ->w2n si+96<=high ->reached(YcR8(strlit "nodedb"))s init_body u ->sourceBase<=lo ->Ymve u.
Proof.
intros M W Si Ptr N Code SmallN SmallM Rows InputBase Hi Extent Older As Ap St Pad Out Size At Low.
assert(Marker:YAA init_body=true)by reflexivity.
destruct(witness_workspace_frontier _ _ _ _ _ W)as(tab&Tab&TabRange&High&Al).
pose proof(proj2(proj2 W))as Scratch;destruct Scratch as(StG&PadG&OutG).
rewrite database_bindings_shape in At.
destruct(YmwG s u(strlit "nodedb")40 _ init_body(proj1 M)Marker At)as(pc&ls&rt&val&t&Entry&Run&R1).
destruct(Ycm0 s t si descriptors tab st pad out 40 n lo hi pc ls rt val M Si Ptr N SmallN ltac:(lia)Rows Tab TabRange Al StG PadG OutG As Ap ltac:(intro Positive;specialize(Older Positive);repeat split;lia)ltac:(lia)Entry Run)as(-> &Owner).
lazymatch type of R1 with reached _ ?v _ _=>set(b:=v)in*end.
destruct(YcRL s t si 40 n(w2n si)high st pad out(strlit "nodedb")pc ls rt(ValWord tab)M W Si N SmallN As Ap St Pad Out Entry Run)as(Mb&Wb&Frame&Locals).
assert(Sib:Ya b(strlit "si")si)by(unfold Ya;rewrite Locals by discriminate;exact Si).
assert(Count:Yl b si 64=panSem.Word(n2w m)).
{ unfold Yl;rewrite Frame;[exact Code| |];rewrite Yq by(pose proof(w2n_lt tab);lia);lia. }
destruct(witness_workspace_frontier _ _ _ _ _ Wb)as(codebase&Base&CodeRange&CodeHigh&CodeAlign).
pose proof(proj2(proj2 Wb))as ScratchB;destruct ScratchB as(StB&PadB&OutB).
destruct(YmwG b u(strlit "codedb")56 _ init_body(proj1 Mb)Marker R1)as(pc2&ls2&rt2&codevalue&t2&Entry2&Run2&R2).
pose proof(Ycm1 b t2 si tab descriptors codebase st pad out n m lo hi pc2 ls2 rt2 codevalue Mb Sib Base CodeRange CodeAlign Count SmallM StB PadB OutB As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(intro Positive;specialize(Older Positive);repeat split;lia)ltac:(lia)Owner Entry2 Run2)as Owner2.
lazymatch type of R2 with reached _ ?v _ _=>set(z:=v)in*end.
assert(Mz:mapped z)by exact(YI _ _ _ _ Run2 Mb).
pose proof(YcRK b t2 high st pad out _ pc2 ls2 rt2 codevalue(strlit "codedb")Mb Wb Entry2 Run2)as Wz.
destruct(witness_workspace_frontier _ _ _ _ _ Wz)as(hp&Hp&HpRange&HpHigh&_).
assert(DbZ:Ya z(strlit "nodedb")tab).
{ apply Yat;[discriminate|].
unfold Ya;change(FLOOKUP(locals b)(strlit "nodedb")=Some(ValWord tab)).
apply YaS. }
exact(Ymvf z u hp tab descriptors n lo hi Mz(proj1 Wz)Hp ltac:(lia)Low ltac:(lia)DbZ Owner2 R2).
Qed.
End QewX.
Module QewY.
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
Import QZ QaNS Qan Qaa Qah Qbs QaVu QQ QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Import QdeT.
Import QewU QewW QT QewV QewX Qav.
Local Abbreviation init_body:=(Yh guestFn_state_init).
Theorem YmwH input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)init_body u ->Ymve u.
Proof.
intros D Path;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Mk:YAA init_body=true)by reflexivity.
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(Ymvl HostMemory _ start _ u _ M Site Tail Mk)as(d&c&At&Run&Suffix).
destruct(Ymw3 input ctxt s0 k d c _ u D At Run Suffix Mk)as(si&pl&fin&key&b&Reach&Mb&F&Si&Obj&Gap&Key&Front&Room&Desc&Arena& (St&Pad&As&Ap&SL&PL) & (out&Out&OutStart&OutRoom) & (n&m&N0&BoundN&M0&BoundM) &SiSpan&DigitFit& (lo&arr&count&Lo&Rows&Extent)).
destruct(Ymw4 b u _ si pl Reach Mk Si Obj)as(R&Pv&Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in*.
assert(W:Yqp v(w2n fin)YcZ YcY out)by(unfold Yqp;change(Yqp b(w2n fin)YcZ YcY out);unfold Yqp;auto 8).
pose proof(proj1 Desc)as Size.
destruct(Ymw6 v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)as(h&Rh&Mh&Wh&Sh&Ph&Kh).
destruct(YmwF h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)as(db&Rdb&Mdb&Wdb&Sdb&Pdb&Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yl db si 48=Word(n2w n))by(unfold Yl;rewrite Slots;[exact N0| |];rewrite Yq by lia;lia).
assert(Cdb:Yl db si 64=Word(n2w m))by(unfold Yl;rewrite Slots;[exact M0| |];rewrite Yq by lia;lia).
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia).
pose proof(Ycl4 b db si arr fin count lo ltac:(lia)Extent Slots Rows)as(Small&RowPtr&RowCount&RowData&RowOrder).
refine(database_seed db u si arr YcZ YcY out count m lo(w2n si) (w2n fin)Mdb Wdb Sdb RowPtr RowCount Cdb Small BoundM RowData Base ltac:(lia)Extent RowOrder As Ap ltac:(lia)ltac:(lia)ltac:(lia)SiSpan Rdb _).
assert(Frontier:sourceBase<=w2n YG)by(vm_compute;discriminate||reflexivity);lia.
Qed.
End QewY.
Module QewZ.
Import Classical_Prop.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QaQ QaT Qlc QaF1 QiF Qab QeN.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qgr Qay QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx.
Import Qsy Qa2 Qem Qcl Qcn Q7t Qa8.
Import string.
Import QSF QdJ4 QdJ5 Qg3 Qfl QdJG.
Import QtK Qcg Qff QrN QnR.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdWB.
  Import Qdtr.
Import Qdfd Qdg1 Qdg0.
Local Abbreviation init_body:=(Yh guestFn_state_init).
Local Abbreviation quick:=(YaI Qdce.capped_prices).
Definition quote:=Eval vm_compute in rate_quote(Yda quick)quick(Ybh funded_prices)80 init_body.
Print quote.
Definition flat:=Eval vm_compute in match quote with Some n=>n|None=>0 end.
Lemma quoted:rate_quote(Yda quick)quick(Ybh funded_prices)80 init_body=Some flat.
Proof. vm_compute;reflexivity. Qed.
Theorem priced:covered_starts(fun _ _ s0 k=>forall i,reached QG.entry_call(set_clock k s0)init_body i ->Y9Q init_body i ->Ybt witness_rate init_body i init_body flat).
Proof.
refine(Ya8 _ _ _ Qdg1.funded_environment);intros input ctxt s0 k Prices i Ri Scope.
refine(YkUv witness_rate(Yda quick)quick(Ybh funded_prices)init_body i _ _(Prices _ _ Ri Scope)80%nat _ _ quoted).
- intros p n Q;apply Ydr;exact(YdY _(Qdce.capped_prices_sound _)_ _ Q).
- intros f ps p sh m L Q;apply Ydr;exact(Qdce.capped_prices_sound _ f ps p sh m L Q).
Qed.
End QewZ.
Module Qewa.
Import Classical_Prop.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QaQ QaT Qlc QaF1 QiF Qab QeN.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx.
Import Qsy Qa2 Qem Qcl Qcn Q7t Qa8.
Import string.
Import QSF QdJ4 QdJ5 Qfl QdJG.
Import QtK Qad Qcg Qff QrN QnR.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdWB.
  Import Qdtr.
Import QewQ QdYN QdYL QaE Qbm.
Local Abbreviation init_body:=(Yh guestFn_state_init).
Local Abbreviation quick:=(YaI Qdce.capped_prices).
  Definition journal_credit:N:=16777280.
Definition is_tail(p:prog 64):bool:=match p with Seq(panLang.Call(Some(Some(Global,k),None))_ _)_=>bool_decide(k=strlit "sk_buf")|_=>false end.
Definition init_chain:=Eval vm_compute in chain(Yda quick)quick(Ybh funded_prices)is_tail 80 init_body.
Definition tail_flat:=Eval vm_compute in match Yda quick journal_tail with Some n=>n|None=>0 end.
Definition init_flat:=Eval vm_compute in match init_chain with Some(n,_)=>n+tail_flat|None=>0 end.
Print init_flat.
Lemma chain_checked:chain(Yda quick)quick(Ybh funded_prices)is_tail 80 init_body=Some(init_flat-tail_flat,journal_tail).
Proof. vm_compute;reflexivity. Qed.
Lemma tail_checked:Yda quick journal_tail=Some tail_flat.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Qdce.capped_prices init_flat tail_flat journal_tail witness_rate funded_prices.
Lemma tail_credit {F} (root:prog 64) (start:state 64 F):credits witness_rate journal_credit root start journal_tail tail_flat.
Proof.
intros s R M(low&H)v t k E W.
assert(K:k<=tail_flat).
{ refine(Ydr _ _ _ _(YdY _(Qdce.capped_prices_sound F)_ _ tail_checked)s _ _ _ R M E _ W);discriminate. }
destruct H as(buf&Hp&Lo&Hi).
destruct(Ycxo s t buf v M Hp Hi E)as(log&stop& (_&_&_&Stop) &Gap&Span&Top).
split;[|exists 0;exists stop;split;[exact Stop|split;[apply N.le_0_l|exact Top]]].
rewrite(Ytr s buf Hp Hi),(Ytr t stop Stop Top).
change YP with 16777216 in Span;unfold journal_credit.
assert(Rm:1+(w2n Yy-w2n stop)+16777280<=1+(w2n Yy-w2n buf))by lia.
pose proof(N.mul_le_mono_l _ _ witness_rate Rm)as Mu;rewrite N.mul_add_distr_l in Mu;lia.
Qed.
Theorem YmwI:covered_starts(fun _ _ s0 k=>credits witness_rate journal_credit QG.entry_call(set_clock k s0)init_body init_flat).
Proof.
refine(Ya8 _ _ _ funded_environment);intros input ctxt s0 k Prices.
replace init_flat with(init_flat-tail_flat+tail_flat)by(vm_compute;reflexivity).
refine(YmvP witness_rate journal_credit _ _(Yda quick)quick(Ybh funded_prices)is_tail _ _ _ 80 _ _ _ _ chain_checked(tail_credit _ _)).
- intros p n Q;apply Ydr;exact(YdY _(Qdce.capped_prices_sound _)_ _ Q).
- intros f ps p sh m L Q;apply Ydr;exact(Qdce.capped_prices_sound _ f ps p sh m L Q).
- exact Prices.
Qed.
End Qewa.
Module Qewb.
Import Classical_Prop.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QaQ QaT Qav Qlc Qac QaF1 QiF Qab Qaw Qcy Qb6 Qai QeN.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qgr Qay Qao QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork.
Import Qsy Qa2 Qem Qcl Qcn QcR Q7t.
Import string.
Import QSF QdJ4 QdJ5 Qfl QdJG.
Import QtK Qad Qcc Qar Qcz Qcg QrN QnR.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdWB Qa4x.
  Import Qdtr Qb8 Qdts Qdtw.
Import Qewa QewS QdYL Qav QG2 QaW QHj QbY.
Local Abbreviation init_body:=(Yh guestFn_state_init).
  Example init_unique_check:forallb(YaD YAA YmX)(functions guestAst)=true/\ QaW.Ye1(fun p=>negb(separated YAA YmX p))QG.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem YmwJ {F}(start s t:state 64 F):panSem.code start=Yi ->reached QG.entry_call start init_body s ->reached QG.entry_call start init_body t ->s=t.
Proof.
intros C A B;destruct init_unique_check as[Closed Static].
exact(YdZd _ _ Closed QG.entry_call start init_body s t C Static eq_refl A B).
Qed.
Theorem YmwK {F}(start u:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start init_body u ->has_heap u/\ room u<=251658241.
Proof.
intros M B U P Site.
assert(A:YZ u).
{ refine(Yld YAA start u init_body 0 _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;vm_compute;reflexivity. }
destruct A as(h&fp&sp& (Ph&_) & (Low&High&_)).
split;[exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]|].
change(2701131776<=w2n h)in Low;change(w2n h<=2952790016)in High.
rewrite(Ytr u h Ph High);change(w2n Yy)with 2952790016;lia.
Qed.
  Definition early_flat:N:=Eval vm_compute in init_flat+QewK.Ymux.
Definition early_price cap:=early_flat+witness_rate*(234880961-cap).
Print early_flat.
Local Opaque init_flat QewK.Ymux.
Theorem spare_early cap:covered_starts(fun _ _ s0 k=> ~limited(set_clock k s0)cap ->exists si vh,si+vh<=early_price cap/\ YbZ QG.entry_call(set_clock k s0)init_body si/\ YbZ QG.entry_call(set_clock k s0)YAb vh).
Proof.
refine(Ya8 _ _ _(Yab _ _ YmwI(Yab _ _ Ye5 Ycn))).
intros input ctxt s0 k(Credit&D&Facts)Many.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(classic(exists b,reached QG.entry_call(set_clock k s0)YaM b/\cap<room b))as[(b&Visit&Plenty)|No].
2:{ exfalso;apply Many;intros b R;apply N.le_ngt;intro G;apply No;exists b;auto. }
destruct(Ymvb _ b M Visit)as(e&rv&mid&i&v&last&Re&Ee&Le&Ri&Ei&Li).
destruct(YmwK _ i M B U P Ri)as[Hi Ci].
pose proof(path_mapped _ _ _ _ M Ri)as Mi.
pose proof(path_mapped _ _ _ _ M Re)as Me.
destruct(Yaz YA init_body i)as[ki Ki].
destruct(Yaz YA YAb e)as[ke Ke].
destruct(Credit i Ri Mi Hi v last ki Ei Ki)as[Xi Hl].
specialize(Li Hl).
destruct(QewK.Ymuy input ctxt s0 k e D U P M Re _ _ _ Ee ltac:(discriminate)Ke)as[Xe He].
specialize(Le(He eq_refl)).
change(ke+QewJ.scan_rate*room mid<=QewK.Ymux+QewJ.scan_rate*room e)in Xe.
destruct(Qdau.hashes_heap _ e M B U P Re)as[Hh _].
pose proof(proj1(YdS YAb e mid _ ltac:(vm_compute;reflexivity)Me Hh Ee eq_refl))as Fall.
exists ki,ke;split;[|split].
- unfold early_price;change early_flat with(init_flat+QewK.Ymux).
change witness_rate with 1600000000000 in*;change QewJ.scan_rate with 76590653138 in Xe;unfold journal_credit in Xi.
clear -Xi Xe Li Le Ci Plenty Fall;lia.
- intros u r z j At _ E _ W;pose proof(YmwJ _ _ _(proj1 M)At Ri)as ->.
rewrite Ki in W;injection W as<-;apply N.le_refl.
- intros u r z j At _ E _ W;pose proof(Ylgb _ _ _(proj1 M)At Re)as ->.
rewrite Ke in W;injection W as<-;apply N.le_refl.
Qed.
End Qewb.
Module Qewc.
Import Classical_Prop.
Import words alignment.
Import lemmas.
Import extra.
Import asm.
Import QaQ QaT Qlc Qac QaF1 QiF Qab Qaw Qcy Qb6 QeN.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qgr Qay Qao QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork.
Import Qsy Qa2 Qem Qcl Qcn QcR Q7t.
Import string.
Import QSF QpK QdJ4 QdJ5 Qg3 Qfl QdJG.
Import QtK Qcz Qcg QrN QnR.
Import ListNotations. Open Scope N_scope. Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QdWB Qa4x.
  Import Qdtr Qb8 Qdts Qdtw.
Import QewR QewS Qdg0 QG2 QHj QbY.
Local Abbreviation init_body:=(Yh guestFn_state_init).
Import Qdfd QewT QewY QewU Qfl.
Lemma YmwL input ctxt s0 k i:start_setup input ctxt s0 k ->reached QG.entry_call(set_clock k s0)init_body i ->Y9Q init_body i.
Proof.
intros D R;destruct(YmwH input ctxt s0 k i D R)as(hp&fp&sp&db&hash&descriptors&n&lo&hi&M&A&O&Fit&Cap&Low&Db&Hash&Owner).
exact(QewT.Ymvd _ _ _ _ _ _ _ _ _ _ M A O Fit Cap Low Db Hash Owner).
Qed.
Definition capped_state_init:=Eval vm_compute in QewZ.flat+Qdg0.witness_rate*251658241.
Print capped_state_init.
Theorem init_capped:phase_ok Init capped_state_init.
Proof.
refine(Ya8 _ _ _(Yab _ _ QewZ.priced(Yab _ _ Ye5 Ycn))).
intros input ctxt s0 k(Price&D&Facts)i r t n Ri Mi E Nt W.
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Qewb.YmwK _ i M B U P Ri)as[Hi Ci].
pose proof(proj1(Price i Ri(YmwL input ctxt s0 k i D Ri)i(reached_root _ _)Mi Hi r t n E Nt W))as Bound.
change(n<=QewZ.flat+300000000000*251658241);change Qdg0.witness_rate with 300000000000 in Bound.
pose proof(N.mul_le_mono_l _ _ 300000000000 Ci)as C.
eapply N.le_trans;[|eapply N.le_trans;[exact Bound|apply N.add_le_mono_l;exact C]];apply N.le_add_r.
Qed.
  Definition early_flat:N:=Eval vm_compute in init_flat+QewK.Ymux.
Definition early_price cap:=early_flat+witness_rate*(234880961-cap).
Print early_flat.
Local Opaque init_flat QewK.Ymux.
Theorem spare_early cap:covered_starts(fun _ _ s0 k=> ~limited(set_clock k s0)cap ->exists si vh,si+vh<=early_price cap/\ YbZ QG.entry_call(set_clock k s0)init_body si/\ YbZ QG.entry_call(set_clock k s0)YAb vh).
Proof.
refine(Ya8 _ _ _(Yab _ _ YmvQ(Yab _ _ Ye5 Ycn))).
intros input ctxt s0 k(Credit&D&Facts)Many.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(classic(exists b,reached QG.entry_call(set_clock k s0)YaM b/\cap<room b))as[(b&Visit&Plenty)|No].
2:{ exfalso;apply Many;intros b R;apply N.le_ngt;intro G;apply No;exists b;auto. }
destruct(Ymvb _ b M Visit)as(e&rv&mid&i&v&last&Re&Ee&Le&Ri&Ei&Li).
destruct(Qewb.YmwK _ i M B U P Ri)as[Hi Ci].
pose proof(path_mapped _ _ _ _ M Ri)as Mi.
pose proof(path_mapped _ _ _ _ M Re)as Me.
destruct(Yaz YA init_body i)as[ki Ki].
destruct(Yaz YA YAb e)as[ke Ke].
destruct(Credit i Ri(YmwL input ctxt s0 k i D Ri)i(reached_root _ _)Mi Hi v last ki Ei Ki)as[Xi Hl].
specialize(Li Hl).
destruct(QewK.Ymuy input ctxt s0 k e D U P M Re _ _ _ Ee ltac:(discriminate)Ke)as[Xe He].
specialize(Le(He eq_refl)).
change(ke+QewJ.scan_rate*room mid<=QewK.Ymux+QewJ.scan_rate*room e)in Xe.
destruct(Qdau.hashes_heap _ e M B U P Re)as[Hh _].
pose proof(proj1(YdS YAb e mid _ ltac:(vm_compute;reflexivity)Me Hh Ee eq_refl))as Fall.
exists ki,ke;split;[|split].
- unfold early_price;change early_flat with(init_flat+QewK.Ymux).
change witness_rate with 300000000000 in*;change QewJ.scan_rate with 76590653138 in Xe;unfold journal_credit in Xi.
clear -Xi Xe Li Le Ci Plenty Fall;lia.
- intros u r z j At _ E _ W;pose proof(Qewb.YmwJ _ _ _(proj1 M)At Ri)as ->.
rewrite Ki in W;injection W as<-;apply N.le_refl.
- intros u r z j At _ E _ W;pose proof(Ylgb _ _ _(proj1 M)At Re)as ->.
rewrite Ke in W;injection W as<-;apply N.le_refl.
Qed.
End Qewc.
Module Qewd.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QaY QT Qa8 Qn0 QbT Qao QQ QN QbA Qbx QjN QbM Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import Qj4 QdA QJ Qfl QewP QaFA Qty Qog QG Qj3 Qah QfC Qa38 QaF7 QaF9 QaF8 Qva Qg2.
Import ffi.
Import HostMemory.
Lemma YmwM(prices:YoP) (Sound:@Ydq HostMemory(YaI prices))input fuel p tail a b:prefix_host_check fuel p=true ->fine_prefix fuel(YaI prices)p=(Some a,tail) ->Ybs0 input tail b ->Ybs0 input p(a+b).
Proof.
revert p tail a b;induction fuel as[|n IH];intros p tail a b Safe Q Right.
- injection Q as<- <-;exact Right.
- destruct p;try(injection Q as<- <-;exact Right).
cbn[prefix_host_check]in Safe;apply Bool.andb_true_iff in Safe as[Left Rest].
cbn[fine_prefix]in Q;destruct(fine_prefix n(YaI prices)p2)as[[v|]q]eqn:T;destruct(Yda(YaI prices)p1)as[w|]eqn:V;try discriminate Q;injection Q as<- <-.
change(Ybs0 input(Seq p1 p2) (1+(w+v)+b)).
replace(1+(w+v)+b)with(1+(w+(v+b)))by lia.
intros s M Big;apply Yr1.
+intros r t k;exact(YdY _ Sound _ _ V s r t k M).
+intros u E;destruct(evaluate_invariants _ _ _ _ E)as(_&Sh&_).
apply(IH _ _ _ _ Rest T Right u(YI _ _ _ _ E M)).
apply(Ybrz _ s u Big);[exact(Ybru _ _(Ybry(panSem.ffi s))p1 Left s u None M eq_refl E I)|exact Sh].
Qed.
Lemma YmwN input:Ybs0 input(Yh guestFn_main) (short_price+1845).
Proof.
apply(YmwM YmvJ YmvK input 14 _ _ _ _ startup_host_checked short_checked).
change(Ybs0 input Ya1o(2+(84+(2+(84+(1+(299+(2+(2+Ybrn))))))))).
unfold Ya1o;apply Ybs2,Ybs2.
intros s M Big;apply(Yr1 _ _ _ 299(2+(2+Ybrn))).
- exact(YaX8 s(local_arg "z32") (panLang.Const(words.n2w 32))32 M eq_refl ltac:(vm_compute;reflexivity)).
- intros u E;destruct(evaluate_invariants _ _ _ _ E)as(_&Sh&_).
pose proof(Ybrz input s u Big(Ybru _ _(Ybry(panSem.ffi s))_ clear_host_checked s u None M eq_refl E I)Sh)as Hu.
exact(Ybs3 input _ _ _(Ybs3 input _ _ _(fun st Map B=>Ybro input st Ynw Map B))u(YI _ _ _ _ E M)Hu).
Qed.
Definition YmwO:=1+(short_price+1845).
Import list.
Local Opaque YpZ guestAst short_price.
Lemma YmwP input(s:state 64 HostMemory):mapped s ->Y5Z input s ->QbT.Ybq s QG.entry_call YmwO.
Proof.
intros M Big r t k E Good W;unfold QG.entry_call in E,W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;cbn[extra.OPT_MMAP]in W.
unfold lookup_code in E,W;rewrite(proj1 M),entry_declaration in E,W.
cbn[LENGTH MAP ZIP List.map]in E,W.
lazymatch type of W with context[if ?test then Some(YpZ,_)else None]=>destruct test eqn:Valid end;[|injection W as<-;change(1<=1+(short_price+1845));lia].
destruct(clock s=?0);[injection W as<-;change(1<=1+(short_price+1845));lia|].
rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(YpZ,?st)]=>set(callee:=st)in*end.
destruct(evaluate(YpZ,callee))as[res u]eqn:Run.
destruct(Yaz YA YpZ callee)as[j J];rewrite J in W.
assert(NT:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(YmwN input callee M Big res u j Run NT J)as B.
destruct res as[exit|];[destruct exit|];injection W as<-;change(1+(j+0)<=1+(short_price+1845));lia.
Qed.
Theorem YmwQ input out:1073741808<Yy6 input ->Yajn input out YmwO.
Proof.
intros Big ctxt s0 k res t j C D E O W.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(Ybs6 _ _ _ D)as Ffi.
assert(H:Y5Z input(set_clock k s0)).
{ unfold Y5Z;change(panSem.ffi(set_clock k s0))with(panSem.ffi s0);rewrite Ffi;repeat split;[exact(YamC _ _ _ D)|exact Big]. }
exact(YmwP input _ M H res t j E ltac:(intros ->;exact O)W).
Qed.
Theorem YmwR:phase_ok Oversized YmwO.
Proof. exact YmwQ. Qed.
Eval vm_compute in YmwO.
End Qewd.
Module Qewe.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.
Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.
Import pan_commonProps loopSem loopProps.
Open Scope N_scope.
Import crep_to_loopProof.
Import Qa46.
Import Qa48 Qa49 Qa4B Qa4D.
Local Open Scope fmap_scope.
Import Qdn7 Qew3 Qdnk Qew5.
Section Free.
Context {a:N} {F:Type}.
Fixpoint ticks_only(p:crepLang.prog a):bool:=match p with|crepLang.Tick=>true|crepLang.Seq x y=>ticks_only x&&ticks_only y|_=>false end.
Definition rebate(p:crepLang.prog a):N:=if ticks_only p then 1 else 0.
Fixpoint free_layer(lower:grader) (p:crepLang.prog a) (s:crepSem.state a F) {struct p} :N:=match p with|crepLang.Dec v e q=>Yakw s v e(free_layer lower q) |crepLang.Seq q r=>sequence_price q s(free_layer lower q s-rebate q) (free_layer lower r) |crepLang.If e q r=>Ymtt s e q r(free_layer lower q s) (free_layer lower r s) |crepLang.While e q=>loop_grade(free_layer lower q) (lower p)e q s|crepLang.Call k name es=>let '(bc,hc):=call_parts lower s k name es in comparisons es+(if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee name))+bc+YCY k hc|_=>match crep_block_ticks p with Some b=>b|None=>0 end end.
Fixpoint free_grade(fuel:nat) :grader:=match fuel with|Datatypes.O=>free_layer(fun _ _=>0) |Datatypes.S n=>free_layer(free_grade n)end.
Definition free_steps p(s:crepSem.state a F) :=free_grade(N.to_nat(crepSem.clock s))p s.
End Free.
End Qewe.
Module Qewf.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.
Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.
Import pan_commonProps loopSem loopProps.
Open Scope N_scope.
Import crep_to_loopProof.
Import Qa46.
Import Qa48 Qa49 Qa4B Qa4C Qa4D.
Local Open Scope fmap_scope.
Import Qdn7 Qew3 Qew5.
Import string.
Import mlstring.
Open Scope hol_string_scope.
  Import Qewe.
Section Segments.
Context {a:N}.
Variable fee:funname ->N.
Variable rate:N.
Fixpoint span(p:crepLang.prog a):N:=match p with|crepLang.Tick=>rate|crepLang.Seq x y=>span x+span y|_=>0 end.
Fixpoint seg(p:crepLang.prog a) (post:N) :N:=match p with|crepLang.Tick=>1+(post-rate) |crepLang.Dec _ e q=>comparison_cost e+seg q post|crepLang.Seq q r=>if ticks_only q then seg r post-span q else seg q(seg r post) |crepLang.If e q r=>comparison_cost e+N.max(seg q(post+1)) (seg r(post+1)) |crepLang.While e q=>comparison_cost e+2+N.max rate post|crepLang.Call k name es=>comparisons es+match k with|None=>fee name-rate|Some(_,None)=>(1+fee name+(post-rate)-rate) |Some(_,Some(_,h))=>(3+fee name+N.max(post-rate) (seg h post)-rate)end|crepLang.Return es=>comparisons es+rate|crepLang.Raise _=>0|crepLang.Break _|crepLang.Continue _=>rate|_=> (match crep_block_ticks p with Some x=>x|None=>0 end)+post end.
Fixpoint surplus(p:crepLang.prog a)(post:N):N:=match p with|crepLang.Tick=>rate-post|crepLang.Seq x y=>if ticks_only x then span x-seg y post+surplus y post else surplus x(seg y post) |crepLang.Dec _ _ x=>surplus x post|_=>0 end.
Definition invoice n p:=seg p 0+(N.of_nat(entry_fee n)-surplus p 0).
Fixpoint cycles(p:crepLang.prog a) :N:=match p with|crepLang.Dec _ _ q=>cycles q|crepLang.Seq q r|crepLang.If _ q r=>N.max(cycles q) (cycles r) |crepLang.While e q=>N.max(comparison_cost e+seg q rate-rate) (cycles q) |crepLang.Call(Some(_,Some(_,h)))_ _=>cycles h|_=>0 end.
Definition due(r:option(crepSem.result a))post:N:=match r with None=>post|Some(crepSem.Return _|crepSem.Break _|crepSem.Continue _)=>rate|_=>0 end.
Context {F:Type}.
Variable code0:fmap funname(list N*crepLang.prog a).
Definition table_rate:=forall name ns p,FLOOKUP code0 name=Some(ns,p) ->invoice name p<=fee name/\ cycles p<=rate.
Lemma ticks_none p(s:crepSem.state a F)r t:ticks_only p=true ->crepSem.evaluate(p,s)=(r,t)->r<>Some crepSem.TimeOut ->r=None.
Proof.
revert s r t;induction p;intros st z u H E G;try discriminate H;rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E.
- apply Bool.andb_true_iff in H as[L R];rewrite crepSem.fcl_evaluate in E.
destruct(crepSem.evaluate(p1,st))as[[w|]v]eqn:A.
+injection E as<- <-;exact(IHp1 _ _ _ L A G).
+exact(IHp2 _ _ _ R E G).
- destruct(crepSem.clock st=?0);injection E as<- _;congruence.
Qed.
Definition segment_bound(g: @grader a F)cap:=forall p s r u post,crepSem.code s=code0 ->cycles p<=rate ->crepSem.clock s<cap ->crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->g p s+due r post+surplus p post<=seg p post+rate*(crepSem.clock s-crepSem.clock u).
Lemma call_segment lower cap s k name es r u post:table_rate ->segment_bound lower cap ->crepSem.code s=code0 ->cycles(crepLang.Call k name es)<=rate ->crepSem.clock s<=cap ->crepSem.evaluate(crepLang.Call k name es,s)=(r,u) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->free_layer lower(crepLang.Call k name es)s+due r post<=seg(crepLang.Call k name es)post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros tab small C loop_ok lim E ok nt.
cbn[free_layer];unfold call_parts;cbn[seg].
rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E.
destruct(OPT_MMAP(crepSem.eval s)es)as[args|]eqn:args_ok; [|injection E as<- _;congruence].
unfold crepSem.lookup_code in E.
destruct(FLOOKUP(crepSem.code s)name)as[[ns p]|]eqn:L; [|injection E as<- _;congruence].
destruct(andb _ _)eqn:valid; [|injection E as<- _;congruence].
cbv beta iota in E;rewrite ?crepSem.fix_clock_evaluate in E.
destruct(match k with None=>false|Some(rts,_)=>negb(ALL_DISTINCT rts)end)eqn:ret_ok; [injection E as<- _;congruence|].
destruct(crepSem.clock s=?0)eqn:fuel.
{ injection E as<- <-;congruence. }
apply N.eqb_neq in fuel.
set(sb:=crepSem.set_locals(FEMPTY|++ZIP(ns,args)) (crepSem.dec_clock s))in*.
rewrite crepSem.fcl_evaluate in E. destruct(crepSem.evaluate(p,sb))as[br mid]eqn:body_run.
assert(body_ok:br<>Some crepSem.Error)by(intros ->;injection E as<- _;congruence).
rewrite C in L;destruct(tab _ _ _ L)as[base_p loops_p].
assert(clock_b:crepSem.clock sb=crepSem.clock s-1)by reflexivity.
pose proof(crepSem.evaluate_clock _ _ _ _ body_run)as monotone.
pose proof(small p sb br mid 0 C loops_p ltac:(lia)body_run body_ok ltac:(intros ->;injection E as<- _;congruence))as bound.
unfold invoice in base_p.
assert(paid:N.of_nat(entry_fee name)+lower p sb+due br 0+rate<=fee name+rate*(crepSem.clock s-crepSem.clock mid)).
{ replace(crepSem.clock s-crepSem.clock mid)with(1+(crepSem.clock sb-crepSem.clock mid))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia. }
destruct br as[[ | |n|n|vs|eid|f]|];try(injection E as<- _;congruence).
all:destruct k as[[rts[[tag h]|]]|];cbn[YCY due]in*.
all:repeat match type of E with context[if ?test then _ else _] =>destruct test eqn:? in E|- *end.
all:repeat match type of E with context[match OPT_MMAP ?f ?xs with _=>_ end] =>destruct(OPT_MMAP f xs)eqn:? in E|- *end.
all:try solve[injection E as<- _;congruence].
all:try solve[injection E as<- <-;cbn[crepSem.empty_locals crepSem.set_locals crepSem.clock due];lia].
set(sh:=crepSem.set_locals(crepSem.locals s)mid)in*.
assert(Cmid:crepSem.code sh=code0)by(rewrite<-C;exact(crepProps.evaluate_code_invariant _ _ _ _ body_run)).
pose proof(small h sh r u post Cmid loop_ok ltac:(change(crepSem.clock mid<cap);lia)E ok nt)as bound_h.
pose proof(crepSem.evaluate_clock _ _ _ _ E)as left_h.
change(crepSem.clock sh)with(crepSem.clock mid)in*.
replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock mid)+(crepSem.clock mid-crepSem.clock u))by lia.
rewrite N.mul_add_distr_l;lia.
Qed.
Lemma YmwS lower p(s:crepSem.state a F)st:ticks_only p=true ->crepSem.evaluate(p,s)=(None,st) ->free_layer lower p s=1/\ rate*(crepSem.clock s-crepSem.clock st)=span p.
Proof.
revert s st;induction p;intros s st T E;try discriminate T;rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E.
- cbn[ticks_only]in T;apply Bool.andb_true_iff in T as[L R]. rewrite crepSem.fcl_evaluate in E.
destruct(crepSem.evaluate(p1,s))as[[v|]m]eqn:A;[discriminate|].
destruct(IHp1 _ _ L A)as[X Y];destruct(IHp2 _ _ R E)as[U V].
cbn[free_layer span];unfold sequence_price,rebate;rewrite A,X,U,L;split;[reflexivity|].
pose proof(crepSem.evaluate_clock _ _ _ _ A);pose proof(crepSem.evaluate_clock _ _ _ _ E).
rewrite<-Y,<-V,<-N.mul_add_distr_l;f_equal;lia.
- destruct(crepSem.clock s=?0)eqn:Z;[discriminate|]. apply N.eqb_neq in Z;injection E as<-.
split;[reflexivity|]. change(rate*(crepSem.clock s-(crepSem.clock s-1))=rate).
replace(crepSem.clock s-(crepSem.clock s-1))with 1 by lia;apply N.mul_1_r.
Qed.
Lemma layer_segment lower cap:table_rate ->segment_bound lower cap ->forall p s r u post,crepSem.code s=code0 ->cycles p<=rate ->crepSem.clock s<=cap ->crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->free_layer lower p s+due r post+surplus p post<=seg p post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros table small p. induction p using crepProps.cprog_nested_ind;intros s outcome u post C R cap_ok E ok nt;try solve[cbn[surplus seg free_layer crep_block_ticks];destruct outcome;cbn[due];generalize(rate*(crepSem.clock s-crepSem.clock u));lia];try solve[cbn[surplus];rewrite N.add_0_r;eapply call_segment;eassumption].
all:cbn[surplus seg free_layer cycles]in*;rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E;rewrite ?crepSem.fcl_evaluate in E.
all:try solve[repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;injection E as<- _;cbn[due free_layer seg crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
all:try solve[unfold crepSem.sh_mem_op,crepSem.sh_mem_load,crepSem.sh_mem_store in E;repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;injection E as<- _;cbn[due crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
- unfold Yakw. destruct(crepSem.eval s e)as[w|]; [|injection E as<- _;congruence].
set(st:=crepSem.set_locals(crepSem.locals s|+ (v,w))s)in*.
destruct(crepSem.evaluate(p,st))as[x t]eqn:run. injection E as<- <-.
specialize(IHp st x t post C R cap_ok run ok nt). change(crepSem.clock st)with(crepSem.clock s)in IHp.
cbn[crepSem.clock crepSem.set_locals];lia.
- unfold sequence_price. destruct(crepSem.evaluate(p1,s))as[o st]eqn:A.
assert(okay:o<>Some crepSem.Error)by(intros ->;injection E as<- _;congruence).
unfold rebate.
pose proof(IHp1 _ _ _(seg p2 post)C ltac:(lia)cap_ok A okay ltac:(intros ->;injection E as<- _;congruence))as left.
destruct o as[o|].
{ assert(Hfalse:ticks_only p1=false).
{ destruct(ticks_only p1)eqn:TT;[|reflexivity].
pose proof(ticks_none _ _ _ _ TT A ltac:(intros[= ->];injection E as<- _;congruence));discriminate. }
rewrite Hfalse. destruct o;injection E as<- <-;cbn[due]in*;lia. }
destruct(ticks_only p1)eqn:T;[destruct(YmwS lower _ _ _ T A)as[One Paid]|].
all:cbn[due]in left;pose proof(crepSem.evaluate_clock _ _ _ _ A);pose proof(crepSem.evaluate_clock _ _ _ _ E).
all:assert(cs:crepSem.code st=code0)by(rewrite<-C;exact(crepProps.evaluate_code_invariant _ _ _ _ A)).
all:specialize(IHp2 _ _ _ post cs ltac:(lia)ltac:(lia)E ok nt);replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u))by lia;rewrite N.mul_add_distr_l;lia.
- unfold Ymtt. destruct(crepSem.eval s e)as[[w]|]; [|injection E as<- _;congruence].
destruct(negb _)eqn:T;rewrite E; [specialize(IHp1 _ _ _(post+1)C ltac:(lia)cap_ok E ok nt)|specialize(IHp2 _ _ _(post+1)C ltac:(lia)cap_ok E ok nt)];destruct outcome as[[| | | | | | ]|];cbn[due]in*;lia.
- unfold loop_grade. destruct(crepSem.eval s e)as[[w]|]; [|injection E as<- _;congruence].
destruct(negb _)eqn:guard; [|injection E as<- <-;cbn[due];generalize(rate*(crepSem.clock s-crepSem.clock s));lia].
destruct(crepSem.clock s=?0)eqn:fuel; [injection E as<- <-;reflexivity|| (cbn[due];rewrite N.add_0_r;apply N.le_0_l)|]. apply N.eqb_neq in fuel.
set(entry:=crepSem.dec_clock s)in*.
destruct(crepSem.evaluate(p,entry))as[x st]eqn:body.
assert(body_ok:x<>Some crepSem.Error)by(intros ->;injection E as<- _;congruence).
assert(entry_clock:crepSem.clock entry=crepSem.clock s-1)by reflexivity.
pose proof(crepSem.evaluate_clock _ _ _ _ body)as monotone.
pose proof(IHp entry x st rate C ltac:(lia)ltac:(lia)body body_ok ltac:(intros ->;injection E as<- _;congruence))as body_bound.
assert(paid:comparison_cost e+free_layer lower p entry+due x rate<=rate*(crepSem.clock s-crepSem.clock st)+rate).
{ replace(crepSem.clock s-crepSem.clock st)with(1+(crepSem.clock entry-crepSem.clock st))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia. }
assert(cs:crepSem.code st=code0)by(rewrite<-C;exact(crepProps.evaluate_code_invariant _ _ _ _ body)).
destruct x as[[ | | [|j] | [|j] | | | ]|];cbn[YKH due]in*;try solve[injection E as<- <-;cbn[due];lia].
all:pose proof(small(crepLang.While e p)_ _ _ post cs R ltac:(lia)E ok nt)as more;cbn[seg]in more;pose proof(crepSem.evaluate_clock _ _ _ _ E)as monotone2;replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u))by lia;rewrite N.mul_add_distr_l;lia.
- destruct(crepSem.clock s=?0)eqn:Z;injection E as<- <-;cbn[due crep_block_ticks].
+congruence.
+apply N.eqb_neq in Z. change(crepSem.clock(crepSem.dec_clock s))with(crepSem.clock s-1).
replace(crepSem.clock s-(crepSem.clock s-1))with 1 by lia;rewrite N.mul_1_r;lia.
Qed.
Theorem free_steps_bound:table_rate ->forall p(s:crepSem.state a F)r u,crepSem.code s=code0 ->cycles p<=rate ->crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->free_steps p s<=seg p 0+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intro tab. assert(all:forall n,segment_bound(free_grade n) (N.of_nat(Datatypes.S n))).
{ induction n as[|n IH];intros p s r u post C R cap_ok E ok nt;cbn[free_grade].
- eapply(layer_segment _ 0 tab);try eassumption; [intros p0 st rr t H1 H2 H3;lia|lia].
- eapply(layer_segment _ _ tab IH);try eassumption;lia. }
intros p s r u C R E ok nt. specialize(all(N.to_nat(crepSem.clock s))p s r u 0 C R ltac:(lia)E ok nt). unfold free_steps;lia.
Qed.
End Segments.
End Qewf.
Module Qewg.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import QeQ QaP.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Definition levy(f:funname):nat:=if bool_decide(f=strlit "bswap64")then 1%nat else if bool_decide(f=strlit "st_le32")then 1%nat else if bool_decide(f=strlit "st_be32")then 1%nat else if bool_decide(f=strlit "u256_from_word")then 1%nat else if bool_decide(f=strlit "u256_is_zero")then 1%nat else if bool_decide(f=strlit "u256_bit")then 0%nat else if bool_decide(f=strlit "u256_add_carry")then 1%nat else if bool_decide(f=strlit "u256_add")then 1%nat else if bool_decide(f=strlit "u256_sub")then 2%nat else if bool_decide(f=strlit "mul64x64")then 1%nat else if bool_decide(f=strlit "u256_mul")then 2%nat else if bool_decide(f=strlit "u256_mul_full")then 4%nat else if bool_decide(f=strlit "u256_divmod")then 1%nat else if bool_decide(f=strlit "u256_div")then 1%nat else if bool_decide(f=strlit "u256_to_be32")then 1%nat else if bool_decide(f=strlit "sha256_block")then 66%nat else if bool_decide(f=strlit "sha256_pair")then 107%nat else if bool_decide(f=strlit "keccak_f1600")then 242%nat else if bool_decide(f=strlit "htab_item")then 1%nat else if bool_decide(f=strlit "fp_mul")then 20%nat else if bool_decide(f=strlit "fp_sqr")then 13%nat else if bool_decide(f=strlit "mod_half")then 1%nat else if bool_decide(f=strlit "ec_double")then 1%nat else if bool_decide(f=strlit "ec_add_affine")then 1%nat else if bool_decide(f=strlit "lst_push")then 1%nat else if bool_decide(f=strlit "stack_pop")then 1%nat else if bool_decide(f=strlit "rmd_f")then 2%nat else if bool_decide(f=strlit "blake2_g")then 1%nat else if bool_decide(f=strlit "p256_fp_mul")then 19%nat else if bool_decide(f=strlit "p256_fp_sqr")then 11%nat else if bool_decide(f=strlit "p256_ec_double")then 1%nat else if bool_decide(f=strlit "p256_ec_add_affine")then 1%nat else if bool_decide(f=strlit "fq_mul")then 35%nat else if bool_decide(f=strlit "bls_fp_add_raw")then 1%nat else if bool_decide(f=strlit "bls_fp_sub_raw")then 1%nat else if bool_decide(f=strlit "bls_fp_add")then 1%nat else if bool_decide(f=strlit "bls_fp_sub")then 1%nat else if bool_decide(f=strlit "bls_fp_mul")then 22%nat else if bool_decide(f=strlit "bls_fp_shr1")then 1%nat else if bool_decide(f=strlit "bls_fp_half_can")then 1%nat else if bool_decide(f=strlit "bls_fp_from_be48")then 2%nat else if bool_decide(f=strlit "fp2_set_one")then 1%nat else if bool_decide(f=strlit "fp2_add")then 2%nat else if bool_decide(f=strlit "fp2_mul")then 1%nat else if bool_decide(f=strlit "fp2_mul_xi")then 1%nat else if bool_decide(f=strlit "fp2_scale")then 1%nat else if bool_decide(f=strlit "fp6_sub")then 1%nat else if bool_decide(f=strlit "g1_add")then 1%nat else if bool_decide(f=strlit "withdrawal_rlp_len")then 2%nat else if bool_decide(f=strlit "fn_mul")then 1%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["extract_deposit_data";"bal_sort_gt";"keccak256";"_collapse_branch";"bal_sort_gt";"bn_divmnu";"_node_rlp_begin";"ssz_check_offsets";"ssz_fixed_list_count"]then 1%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["ssz_split_var_list"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["nlz32";"rlp_read_length"]then 3%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["tx_scalar_word";"hdr_word_field";"tx_scalar_u256";"hdr_u256_field"]then 1%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["bal_sort_gt";"tx_scalar_item";"hdr_uint_field"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["_decode_step";"_resolve_step";"finish_child"]then 1%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["is_valid_delegation";"finish_child"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["bswap64";"u256_from_word";"u256_add_carry";"u256_divmod";"ec_set_infinity";"ec_set_affine";"p256_set_infinity";"bls_fp_add_raw";"bls_fp_sub_raw";"bls_fp_shr1"]then 1%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["rmd_f"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["bls_fp_mul"]then 6%nat else if bool_decide(f=strlit "u256_sub")then 1%nat else if bool_decide(f=strlit "mul64x64")then 1%nat else if bool_decide(f=strlit "sha256_block")then 49%nat else if bool_decide(f=strlit "sha256_pair")then 79%nat else if bool_decide(f=strlit "keccak_f1600")then 137%nat else if bool_decide(f=strlit "fp_mul")then 15%nat else if bool_decide(f=strlit "fp_sqr")then 11%nat else if bool_decide(f=strlit "blake2_g")then 1%nat else if bool_decide(f=strlit "p256_fp_mul")then 13%nat else if bool_decide(f=strlit "p256_fp_sqr")then 7%nat else if bool_decide(f=strlit "fq_mul")then 27%nat else if bool_decide(f=strlit "op_dispatch")then 5%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["memcpy";"memzero";"memeq";"rlp_item";"htab_find_leaf";"u256_lt"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["sha256_pair";"sha256_block";"memcpy";"memzero";"u256_is_zero";"u256_lt";"nlz32";"bit_length64";"rlp_read_length";"rlp_item_header";"htab_find_leaf";"_collapse_branch";"_node_rlp_finish";"rmd_f";"bls_fp_lt_raw"]then 1%nat else O.
Definition reserve(f:funname) :nat:=if List.existsb(fun n=>bool_decide(f=strlit n))["modexp"]then 5%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["sort_elems";"is_valid_versioned_hashes";"_rlp_validate_items_body";"_node_rlp_fill";"run_frames";"execute_block";"u256_exp";"htab_first_diff";"htab_truncate";"fp_pow";"fn_pow";"_node_rlp_finish";"state_restore";"set_delegation";"ripemd160_block";"fq12_sqr";"ecp_mul"]then 1%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["_decode_witness_node_body";"htr_request_list";"encode_execution_requests"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["bn254_pairing_check";"bn254_pairing_check";"bls_fp_inv_raw";"run_frames"]then 3%nat else if bool_decide(f=strlit "merkleize")then 4%nat else if bool_decide(f=strlit "compute_jumpdests")then 3%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["divmnu";"bn_divmnu";"modinv_bin";"trie_walk";"bls_fp_inv_raw";"modexp";"merkleize_progressive";"_decode_witness_node_body"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["_mpt_insert_node";"bn254_pairing_check";"block_rlp_length";"is_valid_versioned_hashes";"u256_from_be";"ssz_check_offsets";"ssz_split_var_list";"fq12_mul";"memeq";"divmnu";"run_frames";"_rlp_validate_items_body";"modinv_bin";"htr_request_list";"trie_walk";"_node_rlp_fill";"sort_elems";"bn_divmnu";"bls_fp_inv_raw";"encode_execution_requests"]then 1%nat else O.
Fixpoint prefix(n:nat)(p:prog 64):=match n with O=>p|Datatypes.S i=>Seq Tick(prefix i p)end.
Fixpoint calls_pair(p:prog 64):bool:=match p with|Dec _ _ _ q=>calls_pair q|Seq a b|If _ a b=>calls_pair a||calls_pair b|Call _ f _=>bool_decide(f=strlit "sha256_pair") |DecCall _ _ f _ q=>bool_decide(f=strlit "sha256_pair") ||calls_pair q|_=>false end.
Definition cheap(q:prog 64):bool:=match q with|Seq(Assign _ x _)_=>bool_decide(x=strlit "again") |Seq(Store(Op _(Var _ x::_))_)_=>bool_decide(x=strlit "q") |Dec x _ _ _=>bool_decide(x=strlit "left") |_=>false end.
Fixpoint short_go(q:prog 64):bool:=match q with|If _ p r=>short_go p||short_go r|Assign _ x _=>bool_decide(x=strlit "go") |_=>false end.
Fixpoint delay(q:prog 64):prog 64:=match q with|If e p r=>If e(delay p)(delay r) |Assign _ _ _=>q|_=>Seq Tick q end.
Definition later_tick(q:prog 64):prog 64:=match q with|Seq(If e(panLang.Return v)panLang.Skip)t=>Seq(If e(panLang.Return v)panLang.Skip)(Seq Tick t) |_=>Seq Tick q end.
Fixpoint late_many(i:nat) (q:prog 64):=match i with O=>q|Datatypes.S j=>later_tick(late_many j q)end.
Definition sparse(l:nat)(q:prog 64):prog 64:=match l with O=>q|Datatypes.S i=>if short_go q then prefix i(delay q)else late_many l q end.
Definition extra_loop(p:prog 64):bool:=match p with|Dec x _ _ _=>bool_decide(x=strlit "mid") |Seq(If _(panLang.Return _)panLang.Skip) (Seq(If _(panLang.Return _)panLang.Skip)_)=>true|_=>false end.
Definition toll n q:=if cheap q then O else if match q with Dec x _ _ _=>bool_decide(x=strlit "nd")|_=>false end then 2%nat else if Nat.eqb n 2&&extra_loop q then 3%nat else if Nat.eqb n 1&&extra_loop q then 3%nat else if Nat.eqb n 5 then 4%nat else if Nat.eqb n 4 then(if calls_pair q then 2%nat else O)else n.
Definition settle(p:prog 64):nat:=match p with|If(Cmp asm.NotEqual(Var Local x)_)_ _=>if bool_decide(x=strlit "result")then 2%nat else O|If(Cmp asm.Lower(Var Local x) (panLang.Const v))_ _=>if bool_decide(x=strlit "op") &&N.leb(w2n v)96 then 1%nat else O|Assign Local x(panLang.Const v)=>if bool_decide(x=strlit "adv") &&N.eqb(w2n v)2 then 1%nat else O|If(Cmp asm.NotEqual(panLang.Load _(Var Local x)) (panLang.Load _(Var Local y))) (panLang.Return _)panLang.Skip=>if bool_decide(x=strlit "a") &&bool_decide(y=strlit "b")then 2%nat else O|If(Cmp asm.Equal(Op asm.And(Op asm.Or _::_))_)_ _=>O|If(Cmp asm.Equal(Var Local x) (panLang.Const v))_ _=>if bool_decide(x=strlit "child")then 1%nat else if bool_decide(x=strlit "result")then 2%nat else if(bool_decide(x=strlit "k") &&N.eqb(w2n v)0)then 2%nat else if(bool_decide(x=strlit "op") &&List.existsb(fun k=>N.eqb(w2n v)k) [2;5;8;10;16;21;26;49;52;55;57;65;69;74;80;82;87;92;241;245]) || (bool_decide(x=strlit "n") && (N.eqb(w2n v)20||N.eqb(w2n v)32))then 1%nat else O|If _(Seq(Assign _ x _)_)_=>if bool_decide(x=strlit "adv")then 1%nat else O|_=>O end.
Fixpoint mark(n:nat)(p:prog 64):prog 64:=match p with|Dec v sh e q=>Dec v sh e(mark n q) |Seq a b=>Seq(mark n a)(prefix(settle a) (mark n b)) |If e a b=>If e(mark n a)(mark n b) |While e q=>While e(sparse(toll n q)(mark n q)) |Call(Some(o,Some(k,(v,q))))f es=>Call(Some(o,Some(k,(v,mark n q))))f es|DecCall v sh f es q=>DecCall v sh f es(mark n q) |_=>p end.
Definition stamp(d:decl 64):=match d with|Function f=>Function {|name:=name f;inline:=inline f;export:=export f;params:=params f;body:=prefix(levy(name f))(mark(reserve(name f))(body f));fun_decl_return:=fun_decl_return f|}
|_=>d end.
Definition shadow:=List.map stamp sourceDeclarations.
Definition early:=pan_simp.compile_prog shadow.
Definition later:=pan_globals.compile_top early(strlit "main").
Definition down:=pan_to_crep.compile_prog later.
End Qewg.
Module Qewh.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.
Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.
Import pan_commonProps loopSem loopProps.
Open Scope N_scope.
Import crep_to_loopProof.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qewf Qewg.
Definition prgs:=List.map(fun f=>(fst f,crep_arith.simp_prog(snd(snd f))))Qewg.down.
Definition fee_step r(f:funname->N):=let m:=alist_to_fmap(List.map(fun p=>(fst p,invoice f r(fst p) (snd p)))prgs)in fun n=>match FLOOKUP m n with Some k=>k|None=>0 end.
Fixpoint fees r(n:nat):funname->N:=match n with O=>fun _=>0|Datatypes.S k=>fee_step r(fees r k)end.
Definition fee5:=fees 5 26.
Definition entry_ok(f:funname->N) (p:funname*crepLang.prog 64):=andb(N.leb(invoice f 5(fst p) (snd p)) (f(fst p))) (N.leb(cycles f 5(snd p))5).
Lemma checked_table:List.forallb(entry_ok fee5)prgs=true/\ fee5(strlit "main")<=5.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Lemma rate5:table_rate fee5 5(FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap Qewg.down)).
Proof.
intros name ns p H;rewrite FLOOKUP_FMAP_MAP2,FLOOKUP_alist_to_fmap in H.
destruct(ALOOKUP Qewg.down name)as[[args body]|]eqn:L; [|discriminate]. injection H as<- <-.
apply ALOOKUP_In in L.
pose proof(proj1 checked_table)as T.
rewrite List.forallb_forall in T.
specialize(T(name,crep_arith.simp_prog body) (List.in_map(fun f=>(fst f,crep_arith.simp_prog(snd(snd f))))_ _ L)).
unfold entry_ok in T. rewrite Bool.andb_true_iff,!N.leb_le in T. exact T.
Qed.
End Qewh.
Module Qewi.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import QeQ QaP.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Definition reserve(f:funname) :nat:=if bool_decide(f=strlit "merkleize")then 4%nat else if bool_decide(f=strlit "run_frames")then 3%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["merkleize_progressive";"process_general_purpose_requests"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["memeq";"validate_headers";"_decode_witness_node_body";"trie_walk";"sort_elems";"compute_jumpdests";"is_valid_versioned_hashes"]then 1%nat else O.
Fixpoint prefix(n:nat)(p:prog 64):=match n with O=>p|Datatypes.S i=>Seq Tick(prefix i p)end.
Fixpoint calls_pair(p:prog 64):bool:=match p with|Dec _ _ _ q=>calls_pair q|Seq a b|If _ a b=>calls_pair a||calls_pair b|Call _ f _=>bool_decide(f=strlit "sha256_pair") |DecCall _ _ f _ q=>bool_decide(f=strlit "sha256_pair") ||calls_pair q|_=>false end.
Definition toll n q:=if Nat.eqb n 4 then(if calls_pair q then 1%nat else O)else n.
Fixpoint mark(n:nat)(p:prog 64):prog 64:=match p with|Dec v sh e q=>Dec v sh e(mark n q) |Seq a b=>Seq(mark n a)(mark n b) |If e a b=>If e(mark n a)(mark n b) |While e q=>While e(prefix(toll n q)(mark n q)) |Call(Some(o,Some(k,(v,q))))f es=>Call(Some(o,Some(k,(v,mark n q))))f es|DecCall v sh f es q=>DecCall v sh f es(mark n q) |_=>p end.
Definition stamp(d:decl 64):=match d with|Function f=>Function {|name:=name f;inline:=inline f;export:=export f;params:=params f;body:=mark(reserve(name f))(body f);fun_decl_return:=fun_decl_return f|}
|_=>d end.
Definition shadow:=List.map stamp sourceDeclarations.
Definition early:=pan_simp.compile_prog shadow.
Definition later:=pan_globals.compile_top early(strlit "main").
Definition down:=pan_to_crep.compile_prog later.
End Qewi.
Module Qewj.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.
Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.
Import pan_commonProps loopSem loopProps.
Open Scope N_scope.
Import crep_to_loopProof.
Import Qa47 Qa48.
Local Open Scope fmap_scope.
Import string.
Import mlstring.
Open Scope hol_string_scope.
Section Meter.
Context {a:N} {F:Type}.
Definition entry_fee(n:funname):nat:=if bool_decide(n=strlit "sha256_block")then 25%nat else if bool_decide(n=strlit "sha256_pair")then 43%nat else if bool_decide(n=strlit "fq_mul")then 8%nat else O.
Fixpoint cticks(k:nat)(p:crepLang.prog a) :=match k with O=>p|Datatypes.S j=>crepLang.Seq crepLang.Tick(cticks j p)end.
Definition billed(m:fmap funname(list N*crepLang.prog a)):=FMAP_MAP2(fun '(name,(ns,p))=>(ns,cticks(entry_fee name)p))m.
Definition charge(s:crepSem.state a F):=crepSem.set_code(billed(crepSem.code s))s.
Definition code_rel ctxt m:=crep_to_loopProof.code_rel ctxt(billed m).
Definition rels(s:crepSem.state a F) (t:loopSem.state a F)ctxt l:=state_rel s t/\ mem_rel(crepSem.memory s) (memory t) (crepSem.memaddrs s) /\ globals_rel(crepSem.globals s) (globals t) /\ code_rel ctxt(crepSem.code s) (code t) /\ locals_rel ctxt l(crepSem.locals s) (locals t).
Lemma rels_clock s t ctxt l:rels s t ctxt l ->crepSem.clock s=clock t.
Proof. intros(S&_);apply S. Qed.
Lemma billed_lookup m f ns p:FLOOKUP m f=Some(ns,p) ->FLOOKUP(billed m)f=Some(ns,cticks(entry_fee f)p).
Proof. intros H;unfold billed;rewrite FLOOKUP_FMAP_MAP2,H;reflexivity. Qed.
Lemma eval_charge s:crepSem.eval(charge s)=crepSem.eval s.
Proof. apply crepProps.eval_set_code. Qed.
End Meter.
Definition simulation_within {a F} (p:crepLang.prog a) (s:crepSem.state a F)budget:=forall res s1 t ctxt l,crepSem.evaluate(p,s)=(res,s1) ->res<>Some crepSem.Error ->rels s t ctxt l ->exists ck u,ck<=budget/\ evaluate(compile ctxt l p,set_clock(clock t+ck)t)=(nc_res res,u) /\ state_rel s1 u/\ mem_rel(crepSem.memory s1) (memory u) (crepSem.memaddrs s1) /\ globals_rel(crepSem.globals s1) (globals u) /\ code_rel ctxt(crepSem.code s1) (code u) /\ nc_post ctxt l res s1 u.
Definition atomic {a}(p:crepLang.prog a):Prop:=match p with|crepLang.Dec _ _ _|crepLang.Seq _ _|crepLang.If _ _ _|crepLang.While _ _|crepLang.Call _ _ _=>False|_=>True end.
Lemma atom_code {a F} p(s:crepSem.state a F)r u:atomic p ->crepSem.evaluate(p,s)=(r,u) ->crepSem.evaluate(p,charge s)=(r,charge u).
Proof.
destruct p;cbn[atomic];intros A E;try contradiction;rewrite crepSem.evaluate_eqn in E|-*;cbn[crepSem.evaluate_body]in E|-*;rewrite ?eval_charge;try unfold crepSem.sh_mem_op,crepSem.sh_mem_load,crepSem.sh_mem_store in E|-*;cbn[charge crepSem.set_code crepSem.locals crepSem.memory crepSem.memaddrs crepSem.sh_memaddrs crepSem.be crepSem.ffi crepSem.clock crepSem.globals];repeat match type of E with context[match ?v with _=>_ end]=>destruct v eqn:? end;try solve[injection E as<- <-;reflexivity].
Qed.
Section Source.
Context {a:N} {F:Type}.
Theorem source_block_simulation(p:crepLang.prog a)b:crep_block_ticks p=Some b ->atomic p ->forall s:crepSem.state a F,simulation_within p s b.
Proof.
intros P A s r u t ctx l E ok R.
destruct(Qa48.source_block_simulation p b P(charge s)r(charge u)t ctx l(atom_code _ _ _ _ A E)ok R)as(k&v&B&T&S&M&G&C&Post).
exists k,v;repeat(split;[assumption|]);destruct r as[[]|];exact Post.
Qed.
Theorem comp_exp_preserves_eval:forall(s:crepSem.state a F) (e:crepLang.exp a)v t ctxt tmp l p le ntmp nl,crepSem.eval s e=SOME v/\ state_rel s t/\ mem_rel(crepSem.memory s) (memory t) (crepSem.memaddrs s) /\ globals_rel(crepSem.globals s) (globals t) /\ code_rel ctxt(crepSem.code s) (code t) /\ locals_rel ctxt l(crepSem.locals s) (locals t) /\ compile_exp ctxt tmp l e= (p, (le, (ntmp,nl))) /\ vmax ctxt<tmp ->exists ck st,evaluate(nested_seq p,set_clock(clock t+ck)t) = (NONE,st) /\ eval st le=SOME(wlab_wloc v) /\ state_rel s st/\ mem_rel(crepSem.memory s) (memory st) (crepSem.memaddrs s) /\ globals_rel(crepSem.globals s) (globals st) /\ code_rel ctxt(crepSem.code s) (code st) /\ locals_rel ctxt nl(crepSem.locals s) (locals st).
Proof.
intros s e v t ctxt tmp l p le ntmp nl H.
pose proof(crep_to_loopProof.comp_exp_preserves_eval(charge s)e v t ctxt tmp l p le ntmp nl)as X.
rewrite eval_charge in X. exact(X H).
Qed.
End Source.
End Qewj.
Module Qewk.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.
Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.
Import pan_commonProps loopSem loopProps.
Open Scope N_scope.
Import crep_to_loopProof.
Import Qa46.
Import Qa47 Qa49 Qa4A Qa4B Qa4C.
Local Open Scope fmap_scope.
Import string.
Import mlstring.
Open Scope hol_string_scope.
Import Qewj.
Lemma expression_clock_witness {a F} ps price(s:crepSem.state a F)t ctxt l ck st:Yakg ps=Some price ->rels s t ctxt l ->evaluate(nested_seq ps,set_clock(clock t+ck)t)=(None,st) ->crepSem.clock s=clock st ->ck=price.
Proof. exact(Qa46.expression_clock_witness ps price(charge s)t ctxt l ck st). Qed.
Section Grades.
Context {a:N} {F:Type}.
Theorem sequence_simulation(c1 c2:crepLang.prog a) (s:crepSem.state a F)m n:simulation_within c1 s m -> (forall u,crepSem.evaluate(c1,s)=(None,u) ->simulation_within c2 u(n u)) ->simulation_within(crepLang.Seq c1 c2)s(sequence_price c1 s m n).
Proof.
intros first next res s1 t ctxt l H Hne Hr. unfold sequence_price.
rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H.
rewrite crepSem.fcl_evaluate in H.
destruct(crepSem.evaluate(c1,s))as[r1 st]eqn:E1.
assert(ok:r1<>Some crepSem.Error)by(intros ->;injection H as<- _;exact(Hne eq_refl)).
destruct(first r1 st t ctxt l E1 ok Hr)as(ck1&t1&B1&T1&R1&R2&R3&R4&P1).
destruct r1 as[r|].
- injection H as<- <-. exists ck1,t1;split; [exact B1|]. split.
+cbn[compile];rewrite ev_Seq,T1. destruct r;reflexivity.
+repeat(split; [assumption|]);exact P1.
- cbn[nc_res nc_post]in T1,P1.
destruct(next st eq_refl res s1 t1 ctxt l H Hne(conj R1(conj R2(conj R3(conj R4 P1)))))as(ck2&t2&B2&T2&S1&S2&S3&S4&P2).
exists(ck1+ck2),t2;split; [lia|]. split.
+assert(ok1: (None:option(result a))<>Some TimeOut)by discriminate.
pose proof(evaluate_add_clock_eq _ _ _ _ ck2(conj T1 ok1))as T.
rewrite set_clock_set_clock in T;cbn[clock set_clock]in T;rewrite<-N.add_assoc in T.
cbn[compile];rewrite ev_Seq,T;exact T2.
+repeat(split; [assumption|]);exact P2.
Qed.
End Grades.
Section Grades.
Context {a:N} {F:Type}.
Theorem branch_simulation(s:crepSem.state a F)e c1 c2 m n:simulation_within c1 s m ->simulation_within c2 s n ->simulation_within(crepLang.If e c1 c2)s(branch_price s e m n).
Proof.
intros yes no res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H. unfold branch_price.
destruct(crepSem.eval s e)as[[w]|]eqn:Ee; [|injection H as<- _;congruence].
set(c:=if negb(bool_decide(w=n2w 0))then c1 else c2)in H.
pose proof Hr as before. destruct Hr as(R1&R2&R3&R4&R5).
cbn[compile].
destruct(compile_exp ctxt(vmax ctxt+1)l e)as[np[le[tmp nl]]]eqn:C.
destruct(compile_exp_out_rel _ _ _ _ _ _ _ _ C)as(Ok&Le&El).
assert(Hv:vmax ctxt<vmax ctxt+1)by lia.
destruct(comp_exp_preserves_eval s e _ t ctxt(vmax ctxt+1)l np le tmp nl(conj Ee(conj R1(conj R2(conj R3(conj R4(conj R5(conj C Hv))))))))as(ck1&st&E&Hle&S1&S2&S3&S4&S5).
assert(fee:ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact(Yakl e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
cbn[wlab_wloc]in Hle.
rewrite El in S5. pose proof(locals_back ctxt l _ _ _ np R5 Ok S5)as Hl'.
set(st' :=set_var tmp(Word w)st).
assert(Hr' :rels s st' ctxt l).
{ split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply locals_rel_insert_gt_vmax. split; [exact Hl'|lia]. }
assert(choose:simulation_within c s(if negb(bool_decide(w=n2w 0))then m else n)).
{ unfold c;destruct(negb _);assumption. }
destruct(choose res s1 st' ctxt l H Hne Hr')as(ck2&t1&B&T&Q1&Q2&Q3&Q4&P).
assert(Hbr:forall k,evaluate(nested_seq(np++ [Assign tmp le;If NotEqual tmp(Imm(n2w 0)) (compile ctxt l c1) (compile ctxt l c2)l]),set_clock(clock t+ (ck1+k))t) =let '(r,s0) :=cut_res l(evaluate(compile ctxt l c,set_clock(clock st+k)st'))in match r with NONE=>evaluate(Skip,s0) |_=> (r,s0)end).
{ intros k. assert(Hnt: (NONE:option(result a)) <>SOME TimeOut)by discriminate.
rewrite(ev_nested_app _ _ _ _(ev_add1 _ _ _ _ _ E Hnt k)). cbn[nested_seq].
rewrite ev_Seq, (ev_Assign _ _ _(Word w))by(rewrite eval_set_clock;exact Hle).
cbv beta iota. rewrite ev_Seq. rewrite evaluate_eqn;cbn[evaluate_body].
cbn[set_var set_locals set_clock locals get_var_imm]. rewrite lookup_insert.
destruct(decide(tmp=tmp))as[_|]; [|congruence]. cbv beta iota zeta.
cbn[word_cmp]. unfold c. destruct(negb _);reflexivity. }
destruct res as[r|].
- exists(ck1+ck2),t1. split; [lia|]. split.
+rewrite Hbr. change(clock st)with(clock st'). rewrite T.
destruct r;reflexivity.
+repeat(split; [assumption|]). exact P.
- cbn[nc_res nc_post]in T,P.
assert(Hnt: (NONE:option(result a)) <>SOME TimeOut)by discriminate.
pose proof(ev_add1 _ _ _ _ _ T Hnt 1)as T1.
exists(ck1+ (ck2+1)), (dec_clock(set_locals(inter(locals t1)l) (set_clock(clock t1+1)t1))).
split; [lia|]. split.
+rewrite Hbr. change(clock st)with(clock st'). rewrite T1.
cbn[cut_res IS_SOME]. unfold cut_state. cbn[locals set_clock].
destruct(classical_dec _)as[_|Hn]; [|exfalso;apply Hn;apply P].
match goal with|- context[(clock ?x=? 0)] =>replace(clock x=? 0)with false by(symmetry;apply N.eqb_neq;cbn[clock set_clock set_locals];lia)end.
cbv beta iota. apply ev_Skip.
+split.
{ destruct Q1 as(A1&A2&A3&A4&A5&A6&A7). unfold state_rel. loop_cbn.
repeat split;try assumption. lia. }
split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
apply locals_rel_cut. exact P.
Qed.
End Grades.
Section Grades.
Context {a:N} {F:Type}.
Theorem declaration_simulation(s:crepSem.state a F)v e prog b: (forall w,crepSem.eval s e=Some w ->let u:=crepSem.set_locals(crepSem.locals s|+ (v,w))s in simulation_within prog u(b u)) ->simulation_within(crepLang.Dec v e prog)s(Yakw s v e b).
Proof.
intros IH res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H. unfold Yakw.
destruct(crepSem.eval s e)as[value|]eqn:Ee; [|injection H as<- _;congruence].
set(sv:=crepSem.set_locals(crepSem.locals s|+ (v,value))s)in H.
destruct(crepSem.evaluate(prog,sv))as[r0 st0]eqn:Ep. injection H as<- <-.
pose proof Hr as before. destruct Hr as(R1&R2&R3&R4&R5).
cbn[compile].
destruct(compile_exp ctxt(vmax ctxt+1)l e)as[p[le[tmp nl]]]eqn:C.
destruct(compile_exp_out_rel _ _ _ _ _ _ _ _ C)as(Ok&Le&El).
assert(Hv:vmax ctxt<vmax ctxt+1)by lia.
destruct(comp_exp_preserves_eval s e _ t ctxt(vmax ctxt+1)l p le tmp nl(conj Ee(conj R1(conj R2(conj R3(conj R4(conj R5(conj C Hv))))))))as(ck1&st&E&Hle&S1&S2&S3&S4&S5).
assert(fee:ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact(Yakl e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
rewrite El in S5. pose proof(locals_back ctxt l _ _ _ p R5 Ok S5)as Hl'.
set(st1:=set_var tmp(wlab_wloc value)st).
assert(Hvt:vmax ctxt<tmp)by lia.
assert(Hr1:rels sv st1(dec_ctxt ctxt v tmp) (insert tmp tt l)).
{ split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply dec_locals_rel;assumption. }
destruct(IH value eq_refl r0 st0 st1 _ _ Ep Hne Hr1)as(ck2&t1&bound&T&Q1&Q2&Q3&Q4&P).
exists(ck1+ck2),t1. split; [lia|]. split.
{ rewrite ev_Seq.
assert(Hnt: (NONE:option(result a)) <>SOME TimeOut)by discriminate.
rewrite(ev_add1 _ _ _ _ _ E Hnt ck2). cbv beta iota.
rewrite ev_Seq, (ev_Assign _ _ _(wlab_wloc value))by(rewrite eval_set_clock;exact Hle).
cbv beta iota. rewrite set_var_set_clock. change(clock st)with(clock st1).
exact T. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
assert(Hpost: (r0=NONE \/ (exists n,r0=SOME(crepSem.Break n)) \/ (exists n,r0=SOME(crepSem.Continue n))) ->locals_rel ctxt l(crepSem.res_var(crepSem.locals st0) (v,FLOOKUP(crepSem.locals s)v)) (locals t1)).
{ intros Hr0.
assert(P' :locals_rel(dec_ctxt ctxt v tmp) (insert tmp tt l) (crepSem.locals st0) (locals t1))by(destruct Hr0 as[->|[[n ->]|[n ->]]];exact P).
apply(dec_post ctxt l v tmp); [apply R5|apply R5|exact Hvt|exact P'|].
intros pv Hpv. destruct(proj2(proj2(proj2 R5))v pv Hpv)as(n0&Hn0&Hn0d&_).
exists n0. split; [exact Hn0|]. split; [exact Hn0d|].
pose proof(lookup_of_locals_rel ctxt l _ _ v pv n0 Hl' Hpv Hn0)as Hlk.
assert(Hn0t:n0<>tmp)by(pose proof(proj1(proj2 R5)_ _ Hn0);lia).
rewrite(unassigned_vars_evaluate_same(compile(dec_ctxt ctxt v tmp) (insert tmp tt l)prog) (set_clock(clock st1+ck2)st1) (nc_res r0)t1 n0(wlab_wloc pv)).
- cbn[set_clock locals st1 set_var set_locals]. rewrite lookup_insert.
destruct(decide(n0=tmp)); [contradiction|exact Hlk].
- split; [exact T|]. split.
{ destruct Hr0 as[->|[[n ->]|[n ->]]];cbn[nc_res]; [left;reflexivity|right;right;eexists;reflexivity|right;left;eexists;reflexivity]. }
split.
{ cbn[set_clock locals st1 set_var set_locals]. rewrite lookup_insert.
destruct(decide(n0=tmp)); [contradiction|exact Hlk]. }
split.
{ apply not_mem_context_assigned_mem_gt. split; [apply dec_ctxt_max; [apply R5|exact Hvt]|].
split; [|cbn[dec_ctxt vmax];pose proof(proj1(proj2 R5)_ _ Hn0);lia].
intros v' m Hf. cbn[dec_ctxt vars]in Hf. rewrite FLOOKUP_UPDATE in Hf.
destruct(decide(v=v'))as[->|Hne'].
- injection Hf as<-. exact Hn0t.
- intros Heq. apply Hne'. rewrite<- Heq in Hf.
exact(proj1 R5 v v' n0 n0(conj Hn0(conj Hf eq_refl))). }
apply member_cutset_survives_comp_prog. unfold pred_set.IN in*. rewrite domain_insert.
right;exact Hn0d. }
destruct r0 as[[]|];cbn[nc_post];try exact Logic.I.
- congruence.
- apply Hpost;right;left;eexists;reflexivity.
- apply Hpost;right;right;eexists;reflexivity.
- apply Hpost;left;reflexivity.
Qed.
End Grades.
Section WhilePrice.
Context {a:N} {F:Type}.
Variable e:crepLang.exp a.
Variable c:crepLang.prog a.
Variables budget body:crepSem.state a F ->N.
Theorem while_step s limit: (forall w,crepSem.eval s e=Some(panSem.Word w) ->w<>n2w 0 ->crepSem.clock s<>0 ->simulation_within c(crepSem.dec_clock s) (body(crepSem.dec_clock s))) -> (crepSem.eval s e=Some(panSem.Word(n2w 0)) ->comparison_cost e+2<=limit) -> (forall w r st,crepSem.eval s e=Some(panSem.Word w) ->w<>n2w 0 ->crepSem.clock s<>0 ->crepSem.evaluate(c,crepSem.dec_clock s)=(r,st) ->comparison_cost e+body(crepSem.dec_clock s)+YKH r(budget st)<=limit/\ ((r=None \/r=Some(crepSem.Continue 0)) ->simulation_within(crepLang.While e c)st(budget st))) ->simulation_within(crepLang.While e c)s limit.
Proof.
intros priced_body exit_price YaE4.
intros res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H;rewrite ?crepSem.fcl_evaluate in H.
destruct(crepSem.eval s e)as[[w]|]eqn:Ee; [|injection H as<- _;congruence].
assert(Hk:crepSem.clock s=clock t)by apply(rels_clock _ _ _ _ Hr).
assert(Hsub:domain l SUBSET domain(locals t))by apply Hr.
destruct Hr as(R1&R2&R3&R4&R5).
cbn[compile].
destruct(compile_exp ctxt(vmax ctxt+1)l e)as[np[le[tmp nl]]]eqn:C.
destruct(compile_exp_out_rel _ _ _ _ _ _ _ _ C)as(Ok&Le&El).
assert(Hv:vmax ctxt<vmax ctxt+1)by lia.
destruct(negb(bool_decide(w=n2w 0)))eqn:Ew.
- destruct(crepSem.clock s=? 0)eqn:Ec.
+injection H as<- <-. apply N.eqb_eq in Ec.
exists 0, (set_locals LN(set_locals(inter(locals t)l)t)).
split; [lia|]. rewrite set_clock_add0. split.
{ rewrite ev_Loop_eq. cbn[cut_res IS_SOME]. unfold cut_state.
destruct(classical_dec _)as[_|Hn]; [|contradiction].
match goal with|- context[(clock ?x=? 0)] =>replace(clock x=? 0)with true by(symmetry;apply N.eqb_eq;cbn[clock set_locals];lia)end.
reflexivity. }
split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
reflexivity.
+apply N.eqb_neq in Ec.
set(u:=dec_clock(set_locals(inter(locals t)l)t)).
assert(Hru:rels(crepSem.dec_clock s)u ctxt l).
{ split; [unfold u;pose proof R1 as R1';srel R1'|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
apply locals_rel_cut;exact R5. }
assert(Ee' :crepSem.eval(crepSem.dec_clock s)e=SOME(panSem.Word w))by(rewrite crepProps.eval_dec_clock;exact Ee).
pose proof Hru as before. destruct Hru as(U1&U2&U3&U4&U5).
destruct(comp_exp_preserves_eval(crepSem.dec_clock s)e _ u ctxt(vmax ctxt+1)l np le tmp nl(conj Ee' (conj U1(conj U2(conj U3(conj U4(conj U5(conj C Hv))))))))as(ck1&st&E&Hle&S1&S2&S3&S4&S5).
assert(fee:ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact(Yakl e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
cbn[wlab_wloc]in Hle.
rewrite El in S5. pose proof(locals_back ctxt l _ _ _ np U5 Ok S5)as Hl'.
set(st' :=set_var tmp(Word w)st).
assert(Hr' :rels(crepSem.dec_clock s)st' ctxt l).
{ split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply locals_rel_insert_gt_vmax. split; [exact Hl'|lia]. }
destruct(crepSem.evaluate(c,crepSem.dec_clock s))as[r s1']eqn:Ecv.
assert(Hrne:r<>SOME crepSem.Error)by(intros ->;cbn in H;injection H as<- _;congruence).
assert(nw:w<>n2w 0)by(unfold bool_decide in Ew;destruct(decide(w=n2w 0));cbn in Ew;congruence).
destruct(YaE4 _ _ _ eq_refl nw Ec eq_refl)as[cost next].
destruct(priced_body w eq_refl nw Ec r s1' st' ctxt l Ecv Hrne Hr')as(ck2&t2&B2&T&Q1&Q2&Q3&Q4&P).
set(q:=nc_res r)in T.
pose proof(ev_while_body np le tmp(compile ctxt l c)l u st w ck1 E Hle)as HB.
rewrite Ew in HB.
assert(Htop:forall K,evaluate(Loop l(nested_seq(np++ [Assign tmp le;If NotEqual tmp(Imm(n2w 0)) (Seq(compile ctxt l c) (loopLang.Continue 0)) (loopLang.Break 0)l]))l,set_clock(clock t+ (ck1+K))t) =match(let '(r,s0) :=cut_res l(evaluate(Seq(compile ctxt l c) (loopLang.Continue 0),set_clock(clock st' +K)st'))in match r with NONE=>evaluate(Skip,s0) |_=> (r,s0)end)with| (NONE,s) =>evaluate(Loop l(nested_seq(np++ [Assign tmp le;If NotEqual tmp(Imm(n2w 0)) (Seq(compile ctxt l c) (loopLang.Continue 0)) (loopLang.Break 0)l]))l,s) | (SOME(Continue 0),s) =>evaluate(Loop l(nested_seq(np++ [Assign tmp le;If NotEqual tmp(Imm(n2w 0)) (Seq(compile ctxt l c) (loopLang.Continue 0)) (loopLang.Break 0)l]))l,s) | (SOME(Break 0),s) =>cut_res l(NONE,s) | (res,s) => (exit_loop res,s)end).
{ intros K. rewrite ev_Loop_eq,cut_entry by(first[exact Hsub|rewrite<- Hk;exact Ec]).
cbv beta iota. change(dec_clock(set_locals(inter(locals t)l)t))with u.
rewrite HB. reflexivity. }
assert(Hnt:forall r',q=SOME r' ->r' <>TimeOut ->forall j,evaluate(compile ctxt l c,set_clock(clock st' + (ck2+j))st') = (q,set_clock(clock t2+j)t2))by(intros r' ->Hr'' j;apply ev_add1; [exact T|intros Hc;injection Hc as Hc;exact(Hr'' Hc)]).
destruct r as[[ | |k|k|vs|eid|f]|];subst q.
*congruence.
*injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YKH]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*destruct k as[|k].
-- injection H as<- <-.
exists(ck1+ (ck2+1)), (set_locals(inter(locals t2)l)t2). split; [cbn[YKH]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite(Hnt(Break 0)eq_refl ltac:(discriminate)1).
cbn beta iota. cbn[cut_res IS_SOME]. apply cut_exit. apply P. }
split; [srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
apply locals_rel_cut. exact P.
-- injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YKH]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. replace(clock st' +ck2)with(clock st' + (ck2+0))by lia.
rewrite(Hnt(Break(N.pos k))eq_refl ltac:(discriminate)0). rewrite N.add_0_r,set_clock_id. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
exact P.
*destruct k as[|k].
-- destruct(next ltac:(auto)res s1 t2 ctxt l H Hne(conj Q1(conj Q2(conj Q3(conj Q4 P)))))as(ck3&t3&B3&T3&W1&W2&W3&W4&P3).
exists(ck1+ (ck2+ck3)),t3. split; [cbn[YKH]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite(Hnt(Continue 0)eq_refl ltac:(discriminate)ck3).
cbn[nc_res cut_res IS_SOME]. cbv beta iota zeta. cbn[compile]in T3.
rewrite C in T3. exact T3. }
repeat(split; [assumption|]). exact P3.
-- injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YKH]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. replace(clock st' +ck2)with(clock st' + (ck2+0))by lia.
rewrite(Hnt(Continue(N.pos k))eq_refl ltac:(discriminate)0). rewrite N.add_0_r,set_clock_id. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
exact P.
*injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YKH]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YKH]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*injection H as<- <-. exists(ck1+ck2),t2. split; [cbn[YKH]in cost;lia|]. split.
{ rewrite Htop,ev_Seq. rewrite T. reflexivity. }
split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
reflexivity.
*destruct(next ltac:(auto)res s1 t2 ctxt l H Hne(conj Q1(conj Q2(conj Q3(conj Q4 P)))))as(ck3&t3&B3&T3&W1&W2&W3&W4&P3).
exists(ck1+ (ck2+ck3)),t3. split; [cbn[YKH]in cost;lia|]. split.
{ rewrite Htop,ev_Seq.
assert(Hnt0: (NONE:option(result a)) <>SOME TimeOut)by discriminate.
rewrite(ev_add1 _ _ _ _ _ T Hnt0 ck3). cbv beta iota.
unfold_eval. cbv beta iota. cbn[cut_res IS_SOME]. cbv beta iota zeta.
cbn[compile]in T3. rewrite C in T3. exact T3. }
repeat(split; [assumption|]). exact P3.
-   injection H as<- <-.
set(u:=set_locals(inter(locals t)l)t).
assert(Hru:rels s u ctxt l).
{ split; [exact R1|]. split; [exact R2|]. split; [exact R3|]. split; [exact R4|].
apply locals_rel_cut;exact R5. }
pose proof Hru as before. destruct Hru as(U1&U2&U3&U4&U5).
destruct(comp_exp_preserves_eval s e _ u ctxt(vmax ctxt+1)l np le tmp nl(conj Ee(conj U1(conj U2(conj U3(conj U4(conj U5(conj C Hv))))))))as(ck1&st&E&Hle&S1&S2&S3&S4&S5).
assert(fee:ck1=comparison_cost e).
{ eapply expression_clock_witness; [exact(Yakl e _ _ _ _ _ _ _ C)|exact before|exact E|apply S1]. }
cbn[wlab_wloc]in Hle.
rewrite El in S5. pose proof(locals_back ctxt l _ _ _ np U5 Ok S5)as Hl'.
pose proof(ev_while_body np le tmp(compile ctxt l c)l u st w ck1 E Hle)as HB.
rewrite Ew in HB.
set(st' :=set_var tmp(Word w)st).
assert(Hl2:locals_rel ctxt l(crepSem.locals s) (locals st'))by(apply locals_rel_insert_gt_vmax;split; [exact Hl'|lia]).
assert(wz:w=n2w 0)by(unfold bool_decide in Ew;destruct(decide(w=n2w 0));cbn in Ew;congruence).
pose proof Ee as zero_guard;rewrite wz in zero_guard;pose proof(exit_price ltac:(congruence))as exit_bound.
exists(ck1+2), (set_locals(inter(locals st')l)st'). split; [lia|]. split.
{ rewrite ev_Loop_eq. replace(clock t+ (ck1+2))with(clock t+ ((ck1+1) +1))by lia.
rewrite cut_entry2 by exact Hsub. cbv beta iota. change(set_locals(inter(locals t)l)t)with u.
rewrite HB. unfold_eval. cbv beta iota.
cbn[cut_res IS_SOME]. cbv beta iota.
change(set_clock(clock st+1) (set_var tmp(Word w)st))with(set_clock(clock st' +1)st').
apply cut_exit. apply Hl2. }
split; [unfold st';srel S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
apply locals_rel_cut;exact Hl2.
Qed.
Hypothesis priced_body:forall s,simulation_within c s(body s).
Hypothesis exit_price:forall s,crepSem.eval s e=Some(panSem.Word(n2w 0)) ->comparison_cost e+2<=budget s.
Hypothesis YaE4:forall s w r st,crepSem.eval s e=Some(panSem.Word w) ->w<>n2w 0 ->crepSem.clock s<>0 ->crepSem.evaluate(c,crepSem.dec_clock s)=(r,st) ->comparison_cost e+body(crepSem.dec_clock s) +YKH r(budget st) <=budget s.
End WhilePrice.
End Qewk.
Module Qewl.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.
Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.
Import pan_commonProps loopSem loopProps.
Open Scope N_scope.
Import crep_to_loopProof.
Import Qa46.
Import Qa47 Qa48.
Local Open Scope fmap_scope.
Import Qa4D Qewj.
Section Calls.
Context {a:N} {F:Type}.
Definition priced_execution p(s:crepSem.state a F)budget:=forall res s1 t ctxt l,crepSem.evaluate(p,s)=(res,s1) ->res<>Some crepSem.Error ->rels s t ctxt l ->exists ck q u,ck<=budget/\ evaluate(compile ctxt l p,set_clock(clock t+ck)t)=(q,u) /\ state_rel s1 u/\ mem_rel(crepSem.memory s1) (memory u) (crepSem.memaddrs s1) /\ globals_rel(crepSem.globals s1) (globals u) /\ code_rel ctxt(crepSem.code s1) (code u) /\ q=nc_res res/\ nc_post ctxt l res s1 u.
Lemma execution_price p s b:priced_execution p s b<->simulation_within p s b.
Proof.
split;intros R res st t ct l H ok entry;destruct(R _ _ _ _ _ H ok entry).
- destruct H0 as(q&u&B&E&S&M&G&C& -> &P).
eexists;exists u;repeat(split; [eassumption|]);exact P.
- destruct H0 as(u&B&E&S&M&G&C&P).
eexists;exists(nc_res res),u;repeat(split; [eassumption|]);auto.
Qed.
Lemma pay_body ctx live(p:crepLang.prog a)k(t:loopSem.state a F)n q u:evaluate(compile ctx live p,set_clock n t)=(q,u) ->evaluate(compile ctx live(cticks k p),set_clock(n+N.of_nat k)t)=(q,u).
Proof.
intros R;induction k;[rewrite N.add_0_r;exact R|].
cbn[cticks compile];rewrite evaluate_eqn;cbn[evaluate_body];rewrite fcl_evaluate.
rewrite evaluate_eqn;cbn[evaluate_body clock set_clock].
rewrite(proj2(N.eqb_neq(n+N.of_nat(Datatypes.S k))0)ltac:(lia)).
cbv beta iota. unfold dec_clock;cbn[clock set_clock].
replace(n+N.of_nat(Datatypes.S k)-1)with(n+N.of_nat k)by lia. exact IHk.
Qed.
Theorem reachable_call_simulation(s:crepSem.state a F)caltyp fname argexps callee handler: (forall p st,call_entry s fname argexps p st ->simulation_within p st callee) -> (forall rts eid ph p st u,caltyp=Some(rts,Some(eid,ph)) ->call_entry s fname argexps p st ->crepSem.evaluate(p,st)=(Some(crepSem.Exception eid),u) ->simulation_within ph(crepSem.set_locals(crepSem.locals s)u)handler) ->simulation_within(crepLang.Call caltyp fname argexps)s(comparisons argexps+ (if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee fname)) +callee+YCY caltyp handler).
Proof.
intros child handle. apply execution_price. intros res s1 t ctxt l H Hne Hr. rewrite crepSem.evaluate_eqn in H;cbn[crepSem.evaluate_body]in H;rewrite ?crepSem.fcl_evaluate in H.
destruct(OPT_MMAP(crepSem.eval s)argexps)as[args|]eqn:Ea; [|injection H as<- _;congruence].
destruct(crepSem.lookup_code(crepSem.code s)fname args(LENGTH args))as[[prog0 newlocals]|]eqn:Elc; [|injection H as<- _;congruence].
unfold crepSem.lookup_code in Elc.
destruct(FLOOKUP(crepSem.code s)fname)as[[ns prog]|]eqn:Ecode; [|discriminate].
destruct(LENGTH ns=? LENGTH args)eqn:Elen; [|discriminate].
destruct(ALL_DISTINCT ns)eqn:Edn; [|discriminate].
cbn[andb]in Elc. injection Elc as<- <-.
cbv beta iota in H. rewrite ?crepSem.fix_clock_evaluate in H.
destruct(match caltyp with NONE=>false|SOME(rts,_) =>negb(ALL_DISTINCT rts)end)eqn:Ert; [injection H as<- _;congruence|].
pose proof Hr as Hr0. destruct Hr as(R1&R2&R3&R4&R5).
pose proof(billed_lookup _ _ _ _ Ecode)as Ebill.
destruct(proj2 R4 fname ns _ Ebill)as(loc&len&Hf&Hlen&_).
apply N.eqb_eq in Elen.
cbn[compile].
destruct(compile_exps ctxt(vmax ctxt+1)l argexps)as[p[les[tmp nl]]]eqn:C.
destruct(call_args(charge s)t ctxt l argexps args p les tmp nl Hr0(eq_trans(f_equal(fun e=>OPT_MMAP e argexps) (eval_charge s))Ea)C)as(ck1&st2&Eargs&Hgv&S1&S2&S3&S4&S5&Hlles).
change(state_rel s st2)in S1.
change(code_rel ctxt(crepSem.code s) (code st2))in S4.
assert(fee:ck1<=comparisons argexps).
{ pose proof(Eargs 0)as E. assert(delta:Yakr(p++MAP2 Assign(gen_temps tmp(LENGTH les))les)=Some(comparisons argexps)).
{ rewrite<-(N.add_0_r(comparisons argexps));apply Yaks; [apply Yakq;eapply Yakk; [apply Forall_forall;intros;apply Yakl|exact C]|apply Yaku]. }
pose proof(Yakn _ _ delta _ _ _ E).
assert(same:clock t=clock st2)by(rewrite<- (rels_clock _ _ _ _ Hr0);apply S1).
cbn[clock set_clock]in*;lia. }
assert(Hdest:find_lab ctxt fname=loc)by(unfold find_lab;rewrite Hf;reflexivity).
rewrite Hdest.
set(lns:=GENLIST I len)in*.
set(nargs:=gen_temps tmp(LENGTH les))in*.
set(env:=fromAList(ZIP(lns,MAP wlab_wloc args))).
set(nctxt:=ctxt_fc(target ctxt) (funcs ctxt)ns lns).
set(body:=ocompile nctxt(list_to_num_set lns) (cticks(entry_fee fname)prog)).
assert(Hlns:LENGTH lns=len)by(unfold lns;apply LENGTH_GENLIST_c).
assert(Hcode2:lookup loc(code st2) =SOME(lns,body)).
{ destruct(proj2 S4 fname ns _ Ebill)as(loc' &len' &Hf' &Hlen' &Hlook').
rewrite Hf in Hf'. injection Hf' as<- <-. exact Hlook'. }
assert(Hfind:forall k,find_code(SOME loc) (MAP wlab_wloc args) (code(set_clock k st2)) =SOME(env,body)).
{ intros k. cbn[find_code code set_clock]. rewrite Hcode2.
replace(LENGTH(MAP wlab_wloc args) =? LENGTH lns)with true; [reflexivity|].
symmetry;apply N.eqb_eq. rewrite Hlns, <- Hlen,Elen, !LENGTH_length,length_map.
reflexivity. }
assert(Hgv' :forall k,get_vars nargs(set_clock k st2) =SOME(MAP wlab_wloc args))by(intros k;rewrite get_vars_set_clock;exact Hgv).
assert(Hk:crepSem.clock s=clock st2)by apply S1.
assert(Hsub:domain l SUBSET domain(locals st2))by apply S5.
assert(Hseq:forall extra rt1 rt2,evaluate(nested_seq(p++MAP2 Assign nargs les++ [Call rt1(SOME loc)nargs rt2]),set_clock(clock t+ (ck1+extra))t) =let '(r,s0) :=evaluate(Call rt1(SOME loc)nargs rt2,set_clock(clock st2+extra)st2)in match r with NONE=>evaluate(Skip,s0) |_=> (r,s0)end).
{ intros extra rt1 rt2. rewrite app_assoc, (ev_nested_app _ _ _ _(Eargs extra)).
cbn[nested_seq]. apply ev_Seq. }
assert(Hrd:forall rts,ALL_DISTINCT rts=true ->ALL_DISTINCT(rt_vars(vars ctxt)rts(vmax ctxt+1)) =true)by(intros rts Hrts;apply all_distinct_ctxt_lookup_all_distinct;split; [exact Hrts|apply R5]).
destruct(crepSem.clock s=? 0)eqn:Eck.
{   injection H as<- <-. apply N.eqb_eq in Eck.
destruct caltyp as[[rts hdl]|].
- cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
exists ck1, (SOME TimeOut), (set_locals LN(set_locals(inter(locals st2)l)st2)). split; [cbn[YCY];lia|]. split.
+replace ck1 with(ck1+0)by lia. cbv beta iota zeta. rewrite Hseq.
unfold_eval. rewrite Hgv',Hfind. cbv beta iota. rewrite(Hrd rts Ert). cbn[negb].
cbn[cut_res IS_SOME]. unfold cut_state. cbn[locals set_clock].
destruct(classical_dec _)as[_|Hn]; [|contradiction].
match goal with|- context[(clock ?x=? 0)] =>replace(clock x=? 0)with true by(symmetry;apply N.eqb_eq;cbn[clock set_clock set_locals];lia)end.
cbv beta iota. f_equal. apply loop_state_ext;loop_cbn;try reflexivity. lia.
+split; [srel S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
split;reflexivity.
- exists ck1, (SOME TimeOut), (set_locals LN st2). split; [cbn[YCY];lia|]. split.
+replace ck1 with(ck1+0)by lia. cbv beta iota zeta. rewrite Hseq.
unfold_eval. rewrite Hgv',Hfind. cbv beta iota. cbn[IS_SOME].
match goal with|- context[(clock ?x=? 0)] =>replace(clock x=? 0)with true by(symmetry;apply N.eqb_eq;cbn[clock set_clock set_locals];lia)end.
cbv beta iota. f_equal. apply loop_state_ext;loop_cbn;try reflexivity. lia.
+split; [srel S1|]. split; [exact S2|]. split; [exact S3|]. split; [exact S4|].
split;reflexivity. }
apply N.eqb_neq in Eck.
match type of H with context[crepSem.evaluate(prog, ?sb0)] =>destruct(crepSem.evaluate(prog,sb0))as[rb stb]eqn:Eb;set(sb:=sb0)in*end.
set(tb:=set_clock(clock st2 - 1) (set_locals env st2)).
assert(Hrb:rels sb tb nctxt(list_to_num_set lns)).
{ assert(Hdl:ALL_DISTINCT lns=true).
{ unfold lns. apply ALL_DISTINCT_GENLIST. intros m1 m2(_&_&Hm). exact Hm. }
assert(Hm:MAP(crepSem.eval s)argexps=MAP SOME args)by(apply opt_mmap_eq_some;exact Ea).
assert(Hf' :FLOOKUP(funcs ctxt)fname=SOME(loc,LENGTH lns))by(rewrite Hlns;exact Hf).
assert(HL1:LENGTH ns=LENGTH lns)by lia.
assert(HL2:LENGTH args=LENGTH lns)by lia.
destruct(call_preserve_state_code_locals_rel ns lns args(charge s)st2 ctxt l fname argexps(cticks(entry_fee fname)prog)loc(conj Edn(conj Hdl(conj HL1(conj HL2(conj S1(conj S2(conj S3(conj S4(conj S5(conj Ebill(conj Hf' (eq_trans(f_equal(fun e=>MAP e argexps) (eval_charge s))Hm)))))))))))))as(C1&C2&C3).
split; [exact C1|]. split; [exact S2|]. split; [exact S3|]. split; [exact C2|exact C3]. }
assert(Hrbne:rb<>SOME crepSem.Error).
{ intros ->. cbv beta iota in H. injection H as<- _. congruence. }
assert(entered:call_entry s fname argexps prog sb).
{ exists args,ns;repeat(split; [assumption|]);reflexivity. }
destruct(proj2(execution_price prog sb callee) (child prog sb entered)rb stb tb nctxt(list_to_num_set lns)Eb Hrbne Hrb)as(raw&q&t1&B2&T0&Q1&Q2&Q3&Q4&Eq&P).
set(ck2:=raw+N.of_nat(entry_fee fname)).
assert(Bpaid:ck2<=N.of_nat(entry_fee fname)+callee)by(unfold ck2;lia).
assert(T:evaluate(compile nctxt(list_to_num_set lns) (cticks(entry_fee fname)prog),set_clock(clock tb+ck2)tb)=(q,t1)).
{ unfold ck2;rewrite N.add_assoc;apply pay_body;exact T0. }
assert(Hq:forall j,q<>NONE -> (forall n,q<>SOME(Break n)) -> (forall n,q<>SOME(Continue n)) ->q<>SOME TimeOut ->evaluate(body,set_clock(clock st2 - 1+ (ck2+j)) (set_locals env st2)) = (q,set_clock(clock t1+j)t1)).
{ intros j H1 H2 H3 H4.
pose proof(ev_add1 _ _ _ _ _ T H4 j)as T'.
unfold body,ocompile. cbv beta.
apply loop_liveProof.optimise_correct.
split; [exact T'|]. split; [subst q;destruct rb as[[]|];cbn;congruence|].
split; [exact H2|]. split; [exact H3|exact H1]. }
assert(Hq0:q<>NONE -> (forall n,q<>SOME(Break n)) -> (forall n,q<>SOME(Continue n)) ->evaluate(body,set_clock(clock st2 - 1+ck2) (set_locals env st2)) = (q,t1)).
{ intros H1 H2 H3. unfold body,ocompile. cbv beta.
apply loop_liveProof.optimise_correct.
split; [exact T|]. split; [subst q;destruct rb as[[]|];cbn;congruence|].
split; [exact H2|]. split; [exact H3|exact H1]. }
destruct rb as[[ | |k|k|retvs|eid|f]|];cbv beta iota in H;subst q.
- congruence.
-   injection H as<- <-. exists(ck1+ck2), (SOME TimeOut),t1. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YCY];lia|]. split.
+destruct caltyp as[[rts hdl]|];cbv beta iota zeta;rewrite Hseq.
*cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
rewrite(ev_Call_Some_tail loc nargs _ l st2 ck2 _ env body _ _(Hgv' _) (Hfind _)ltac:(lia) (Hrd rts Ert)Hsub).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
*rewrite(ev_Call_None_tail loc nargs st2 ck2 _ env body(Hgv' _) (Hfind _)ltac:(lia)).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
+split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
- cbn in H. injection H as<- _. congruence.
- cbn in H. injection H as<- _. congruence.
-   destruct caltyp as[[rts hdl]|].
+cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
destruct(LENGTH retvs=? LENGTH rts)eqn:Elr;cbn[negb]in H; [|injection H as<- _;congruence].
destruct(OPT_MMAP(FLOOKUP(crepSem.locals s))rts)as[vs0|]eqn:Ers; [|injection H as<- _;congruence].
injection H as<- <-. apply N.eqb_eq in Elr.
destruct(lhss_rel rts _(locals st2)ctxt l(EVERY_IS_SOME_of_OPT_MMAP _ _ _ Ers)Ert S5)as(nl' &Enl&Lnl&Hdom&Hdist).
assert(Hrv:rt_vars(vars ctxt)rts(vmax ctxt+1) =nl')by(unfold rt_vars;rewrite Enl;reflexivity).
pose proof(Hq 1 ltac:(discriminate)ltac:(intros n;discriminate)ltac:(intros n;discriminate)ltac:(discriminate))as T1.
set(X:=set_vars nl' (MAP wlab_wloc retvs) (set_locals(inter(locals st2)l) (set_clock(clock t1+1)t1))).
assert(HX:domain l SUBSET domain(locals X)).
{ intros k0 Hk0. unfold pred_set.IN in*. unfold X. loop_cbn.
rewrite domain_lookup,lookup_alist_insert_any.
destruct(ALOOKUP _ k0); [eexists;reflexivity|].
apply domain_lookup. rewrite domain_inter. split; [apply Hsub,Hk0|exact Hk0]. }
exists(ck1+ (ck2+1)),NONE, (dec_clock(set_locals(inter(locals X)l)X)). split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YCY];lia|]. split.
*cbv beta iota zeta. rewrite Hseq,Hrv.
rewrite(ev_Call_Some_tail loc nargs nl' l st2(ck2+1)_ env body _ _(Hgv' _) (Hfind _)ltac:(lia)Hdist Hsub).
rewrite T1. cbn[nc_res].
replace(LENGTH(MAP wlab_wloc retvs) =? LENGTH nl')with true by(symmetry;apply N.eqb_eq;rewrite Lnl, <- Elr, !LENGTH_length,length_map;reflexivity).
cbn[negb]. rewrite ev_Skip. fold X.
cbn[cut_res IS_SOME]. unfold cut_state.
destruct(classical_dec _)as[_|Hn]; [|contradiction].
match goal with|- context[(clock ?x=? 0)] =>replace(clock x=? 0)with false by(symmetry;apply N.eqb_neq;unfold X;cbn[clock set_clock set_locals set_vars];lia)end.
cbv beta iota. rewrite ev_Skip. reflexivity.
*split; [unfold X;srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split; [reflexivity|]. cbn[nc_post].
apply locals_rel_cut. unfold X. loop_cbn.
apply locals_rel_upd_list; [apply locals_rel_cut;exact S5|exact Enl|exact Hdom|exact Hdist|].
rewrite<- Elr. reflexivity.
+injection H as<- <-. exists(ck1+ck2), (SOME(Result(MAP wlab_wloc retvs))),t1. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YCY];lia|]. split.
*cbv beta iota zeta. rewrite Hseq.
rewrite(ev_Call_None_tail loc nargs st2 ck2 _ env body(Hgv' _) (Hfind _)ltac:(lia)).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
*split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
-   destruct caltyp as[[rts[[eid' ph]|]]|].
+cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
set(en:=vmax ctxt+1).
set(cpe:=compile ctxt l ph).
set(L2:=inter(locals st2)l).
assert(Hlook:forall k,lookup en(locals(set_var en(Word eid) (set_locals L2(set_clock k t1)))) =SOME(Word eid)).
{ intros k. cbn[set_var set_locals locals]. rewrite lookup_insert.
destruct(decide(en=en)); [reflexivity|congruence]. }
destruct(bool_decide(eid=eid'))eqn:Eeq.
*apply bool_decide_spec in Eeq. subst eid'.
set(sh:=crepSem.set_locals(crepSem.locals s)stb).
set(th:=set_var en(Word eid) (set_locals L2 t1)).
assert(Hrh:rels sh th ctxt l).
{ split; [unfold th,sh;pose proof Q1 as Q1';srel Q1'|]. split; [exact Q2|].
split; [exact Q3|]. split; [exact Q4|].
apply locals_rel_insert_gt_vmax. split; [apply locals_rel_cut;exact S5|unfold en;lia]. }
assert(Hlth:crepSem.eval_lt(ph,sh) (crepLang.Call(SOME(rts,SOME(eid,ph)))fname argexps,s)).
{ pose proof(crepSem.evaluate_clock _ _ _ _ Eb)as Hcb.
unfold crepSem.eval_lt. cbn[fst snd]. left. unfold sh,sb in*.
cbn[crepSem.set_locals crepSem.clock crepSem.dec_clock crepSem.set_clock]in*. lia. }
destruct(proj2(execution_price ph sh handler) (handle _ _ _ _ _ _ eq_refl entered Eb)res s1 th ctxt l H Hne Hrh)as(ck3&q3&t3&B3&T3&W1&W2&W3&W4&Eq3&P3).
assert(Hev:forall E3,evaluate(Seq Tick cpe,set_var en(Word eid) (set_locals L2(set_clock(clock t1+ (1+ck3+E3))t1))) =evaluate(cpe,set_clock(clock th+ (ck3+E3))th)).
{ intros E3. rewrite ev_Seq. unfold_eval.
cbn[set_var set_locals set_clock clock].
match goal with|- context[(?x=? 0)] =>replace(x=? 0)with false by(symmetry;apply N.eqb_neq;lia)end.
cbv beta iota.
match goal with|- evaluate(?p, ?x) =evaluate(?p, ?y) =>replace x with y; [reflexivity|]end.
apply loop_state_ext;unfold th;loop_cbn;try reflexivity. lia. }
destruct q3 as[q3|].
-- exists(ck1+ (ck2+ (1+ck3+0))), (SOME q3),t3. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YCY];lia|]. split.
++cbv beta iota zeta. rewrite Hseq.
rewrite(ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _(Hgv' _) (Hfind _)ltac:(lia) (Hrd rts Ert)Hsub).
rewrite(Hq(1+ck3+0))by(try discriminate;intros ?n;discriminate).
cbn[nc_res]. rewrite(ev_handler_if en eid cpe l _ eid(Hlook _)).
unfold bool_decide at 1;destruct(decide(eid=eid))as[_|Hn]; [|congruence]. cbn[negb].
rewrite Hev. replace(ck3+0)with ck3 by lia. unfold cpe. rewrite T3. reflexivity.
++repeat(split; [assumption|]). exact P3.
-- assert(Hres:res=NONE)by(destruct res as[[]|];cbn in Eq3;congruence).
subst res. cbn[nc_post]in P3.
assert(Hnt: (NONE:option(result a)) <>SOME TimeOut)by discriminate.
pose proof(ev_add1 _ _ _ _ _ T3 Hnt 2)as T3'.
set(Y:=set_locals(inter(locals t3)l)t3).
exists(ck1+ (ck2+ (1+ck3+2))),NONE, (set_locals(inter(locals Y)l)Y). split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YCY];lia|]. split.
++cbv beta iota zeta. rewrite Hseq.
rewrite(ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _(Hgv' _) (Hfind _)ltac:(lia) (Hrd rts Ert)Hsub).
rewrite(Hq(1+ck3+2))by(try discriminate;intros ?n;discriminate).
cbn[nc_res]. rewrite(ev_handler_if en eid cpe l _ eid(Hlook _)).
unfold bool_decide at 1;destruct(decide(eid=eid))as[_|Hn]; [|congruence]. cbn[negb].
rewrite Hev. unfold cpe. rewrite T3'.
assert(Hs3:domain l SUBSET domain(locals t3))by apply P3.
replace(set_clock(clock t3+2)t3)with(set_clock(clock(set_clock(clock t3+1)t3) +1) (set_clock(clock t3+1)t3))by(apply loop_state_ext;loop_cbn;try reflexivity;lia).
rewrite cut_exit by exact Hs3.
replace(set_locals(inter(locals(set_clock(clock t3+1)t3))l) (set_clock(clock t3+1)t3))with(set_clock(clock Y+1)Y)by(apply loop_state_ext;unfold Y;loop_cbn;try reflexivity).
rewrite cut_exit.
2: { intros k0 Hk0. unfold pred_set.IN in*. unfold Y. loop_cbn. rewrite domain_inter.
split; [apply Hs3,Hk0|exact Hk0]. }
cbv beta iota. apply ev_Skip.
++split; [unfold Y;srel W1|]. split; [exact W2|]. split; [exact W3|]. split; [exact W4|].
split; [reflexivity|]. cbn[nc_post]. unfold Y. loop_cbn.
apply locals_rel_cut,locals_rel_cut. exact P3.
*injection H as<- <-.
exists(ck1+ck2), (SOME(Exception(Word eid))), (call_env[] (set_var en(Word eid) (set_locals L2(set_clock(clock t1+0)t1)))). split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YCY];lia|]. split.
-- cbv beta iota zeta. replace(ck1+ck2)with(ck1+ (ck2+0))by lia. rewrite Hseq.
rewrite(ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _(Hgv' _) (Hfind _)ltac:(lia) (Hrd rts Ert)Hsub).
rewrite(Hq 0)by(try discriminate;intros ?n;discriminate).
cbn[nc_res]. rewrite(ev_handler_if en eid' cpe l _ eid(Hlook _)).
rewrite Eeq. cbn[negb]. reflexivity.
-- split; [srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
+cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
injection H as<- <-.
exists(ck1+ck2), (SOME(Exception(Word eid))), (call_env[] (set_var(vmax ctxt+1) (Word eid) (set_locals(inter(locals st2)l) (set_clock(clock t1+0)t1)))). split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YCY];lia|]. split.
*cbv beta iota zeta. replace(ck1+ck2)with(ck1+ (ck2+0))by lia. rewrite Hseq.
rewrite(ev_Call_Some_tail loc nargs _ l st2 _ _ env body _ _(Hgv' _) (Hfind _)ltac:(lia) (Hrd rts Ert)Hsub).
rewrite(Hq 0)by(try discriminate;intros ?n;discriminate).
cbn[nc_res]. unfold_eval. cbn[set_var set_locals locals]. rewrite lookup_insert.
destruct(decide _)as[_|]; [|congruence]. reflexivity.
*split; [srel Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
+injection H as<- <-. exists(ck1+ck2), (SOME(Exception(Word eid))),t1. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YCY];lia|]. split.
*cbv beta iota zeta. rewrite Hseq.
rewrite(ev_Call_None_tail loc nargs st2 ck2 _ env body(Hgv' _) (Hfind _)ltac:(lia)).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
*split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
-   injection H as<- <-. exists(ck1+ck2), (SOME(FinalFFI f)),t1. split; [try destruct caltyp as[[? [?|]]|];try destruct hdl;cbn[YCY];lia|]. split.
+destruct caltyp as[[rts hdl]|];cbv beta iota zeta;rewrite Hseq.
*cbn[negb]in Ert. apply Bool.negb_false_iff in Ert.
rewrite(ev_Call_Some_tail loc nargs _ l st2 ck2 _ env body _ _(Hgv' _) (Hfind _)ltac:(lia) (Hrd rts Ert)Hsub).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
*rewrite(ev_Call_None_tail loc nargs st2 ck2 _ env body(Hgv' _) (Hfind _)ltac:(lia)).
rewrite Hq0 by(try discriminate;intros ?n;discriminate). reflexivity.
+split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|].
split;reflexivity.
- cbn in H. injection H as<- _. congruence.
Qed.
End Calls.
End Qewl.
Module Qewm.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.
Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.
Import pan_commonProps loopSem loopProps.
Open Scope N_scope.
Import crep_to_loopProof.
Import Qa46.
Import Qa47 Qa48 Qa49 Qa4A Qa4B Qa4C Qa4D.
Local Open Scope fmap_scope.
Import Qewj Qewk Qewl.
Section ExecutionGrade.
Context {a:N} {F:Type}.
Definition grader:=crepLang.prog a ->crepSem.state a F ->N.
Definition call_parts(child:grader) (s:crepSem.state a F) (kind:option(list N*option(word a*crepLang.prog a)))name es:=match OPT_MMAP(crepSem.eval s)es,FLOOKUP(crepSem.code s)name with|Some args,Some(ns,p) =>if crepSem.clock s=? 0 then(0,0)else let st:=crepSem.set_locals(FEMPTY|++ZIP(ns,args)) (crepSem.dec_clock s)in(child p st,match kind with|Some(_,Some(eid,h)) =>match crepSem.evaluate(p,st)with| (Some(crepSem.Exception ex),u) =>if bool_decide(ex=eid)then child h(crepSem.set_locals(crepSem.locals s)u)else 0|_=>0 end|_=>0 end) |_,_=> (0,0)end.
Definition loop_grade(body more:crepSem.state a F ->N)e c(s:crepSem.state a F) :=match crepSem.eval s e with|Some(panSem.Word w) =>if negb(bool_decide(w=n2w 0))then if crepSem.clock s=? 0 then 0 else let st:=crepSem.dec_clock s in let '(r,u):=crepSem.evaluate(c,st)in comparison_cost e+body st+YKH r(more u)else comparison_cost e+2|_=>0 end.
Fixpoint grade_layer(lower:grader) (p:crepLang.prog a) (s:crepSem.state a F) {struct p} :N:=match p with|crepLang.Dec v e q=>Yakw s v e(grade_layer lower q) |crepLang.Seq q r=>sequence_price q s(grade_layer lower q s) (grade_layer lower r) |crepLang.If e q r=>branch_price s e(grade_layer lower q s) (grade_layer lower r s) |crepLang.While e q=>loop_grade(grade_layer lower q) (lower p)e q s|crepLang.Call k name es=>let '(bc,hc):=call_parts lower s k name es in comparisons es+(if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee name))+bc+YCY k hc|_=>match crep_block_ticks p with Some b=>b|None=>0 end end.
Fixpoint execution_grade(fuel:nat) :grader:=match fuel with|Datatypes.O=>grade_layer(fun _ _=>0) |Datatypes.S n=>grade_layer(execution_grade n)end.
Definition crep_steps p(s:crepSem.state a F) :=execution_grade(N.to_nat(crepSem.clock s))p s.
Lemma call_grade_sound(lower:grader)s k name es: (forall p st,crepSem.clock st<crepSem.clock s ->simulation_within p st(lower p st)) ->let '(bc,hc):=call_parts lower s k name es in simulation_within(crepLang.Call k name es)s(comparisons es+(if crepSem.clock s=?0 then 0 else N.of_nat(entry_fee name))+bc+YCY k hc).
Proof.
intros small. destruct(call_parts lower s k name es)as[bc hc]eqn:parts.
apply reachable_call_simulation.
- intros p st(args&ns&A&L&fuel& ->).
unfold call_parts in parts;rewrite A,L in parts.
pose proof fuel as positive;apply N.eqb_neq in fuel;rewrite fuel in parts;injection parts as<- _.
apply small;cbn[crepSem.clock crepSem.dec_clock crepSem.set_clock crepSem.set_locals];lia.
- intros rts eid h p st u -> (args&ns&A&L&fuel& ->)run.
unfold call_parts in parts;rewrite A,L in parts;pose proof fuel as positive;apply N.eqb_neq in fuel.
rewrite fuel,run in parts;unfold bool_decide in parts;destruct(decide(eid=eid)); [|congruence].
injection parts as _<-. apply small. pose proof(crepSem.evaluate_clock _ _ _ _ run).
cbn[crepSem.clock crepSem.dec_clock crepSem.set_clock crepSem.set_locals]in*;lia.
Qed.
Lemma layer_sound(lower:grader)cap: (forall p st,crepSem.clock st<cap ->simulation_within p st(lower p st)) ->forall p s,crepSem.clock s<=cap ->simulation_within p s(grade_layer lower p s).
Proof.
intros small p. induction p using crepProps.cprog_nested_ind;intros s lim;try solve[apply source_block_simulation; [reflexivity|exact Logic.I]];cbn[grade_layer].
- apply declaration_simulation;intros;apply IHp;exact lim.
- apply sequence_simulation; [apply IHp1;assumption|]. intros u E;apply IHp2;pose proof(crepSem.evaluate_clock _ _ _ _ E);lia.
- apply branch_simulation; [apply IHp1|apply IHp2];assumption.
- apply(while_step e p(lower(crepLang.While e p)) (grade_layer lower p)).
+intros;apply IHp;cbn[crepSem.dec_clock crepSem.clock crepSem.set_clock];lia.
+intros guard. unfold loop_grade;rewrite guard;unfold bool_decide;destruct(decide(n2w 0=n2w 0)); [cbn;lia|congruence].
+intros w r st guard nw fuel run;split.
*unfold loop_grade;rewrite guard. unfold bool_decide;destruct(decide(w=n2w 0)); [congruence|].
pose proof fuel as positive;apply N.eqb_neq in fuel;cbn[negb];rewrite fuel,run;lia.
*intros _;apply small;pose proof(crepSem.evaluate_clock _ _ _ _ run).
cbn[crepSem.dec_clock crepSem.clock crepSem.set_clock]in*;lia.
- pose proof(call_grade_sound lower s o f es ltac:(intros;apply small;lia))as K. destruct(call_parts lower s o f es);exact K.
Qed.
Lemma execution_grade_sound fuel p s: (N.to_nat(crepSem.clock s)<=fuel)%nat ->simulation_within p s(execution_grade fuel p s).
Proof.
revert p s;induction fuel as[|fuel IH];intros p s limit;cbn[execution_grade].
- apply(layer_sound _ 0); [intros;lia|lia].
- apply(layer_sound _(N.of_nat(Datatypes.S fuel))); [intros;apply IH;lia|lia].
Qed.
Theorem crep_steps_sound p s:simulation_within p s(crep_steps p s).
Proof. apply execution_grade_sound;lia. Qed.
End ExecutionGrade.
End Qewm.
Module Qewn.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.
Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.
Import pan_commonProps loopSem loopProps.
Open Scope N_scope.
Import crep_to_loopProof.
Import Qa46.
Import Qa48 Qa49 Qa4A Qa4B Qa4C Qa4D.
Local Open Scope fmap_scope.
Import Qewj Qewm.
Import string.
Import mlstring.
Open Scope hol_string_scope.
  Section Segments.
Context {a:N}.
Variable fee:funname ->N.
Variable rate:N.
Fixpoint seg(p:crepLang.prog a) (post:N) :N:=match p with|crepLang.Tick=>1+(post-rate) |crepLang.Dec _ e q=>comparison_cost e+seg q post|crepLang.Seq q r=>seg q(seg r post) |crepLang.If e q r=>comparison_cost e+N.max(seg q post) (seg r post) +1|crepLang.While e q=>comparison_cost e+2+N.max rate post|crepLang.Call k name es=>comparisons es+match k with|None=>(N.of_nat(entry_fee name)+fee name)-rate|Some(_,None)=>1+((N.of_nat(entry_fee name)+fee name)+(post-rate)-rate) |Some(_,Some(_,h))=>3+((N.of_nat(entry_fee name)+fee name)+N.max(post-rate) (seg h post)-rate)end|crepLang.Return es=>comparisons es+rate|crepLang.Raise _=>0|crepLang.Break _|crepLang.Continue _=>rate|_=> (match crep_block_ticks p with Some x=>x|None=>0 end)+post end.
Fixpoint cycles(p:crepLang.prog a) :N:=match p with|crepLang.Dec _ _ q=>cycles q|crepLang.Seq q r|crepLang.If _ q r=>N.max(cycles q) (cycles r) |crepLang.While e q=>N.max(comparison_cost e+seg q rate-rate) (cycles q) |crepLang.Call(Some(_,Some(_,h)))_ _=>cycles h|_=>0 end.
Definition due(r:option(crepSem.result a))post:N:=match r with None=>post|Some(crepSem.Return _|crepSem.Break _|crepSem.Continue _)=>rate|_=>0 end.
Context {F:Type}.
Variable code0:fmap funname(list N*crepLang.prog a).
Definition table_rate:=forall name ns p,FLOOKUP code0 name=Some(ns,p) ->seg p 0<=fee name/\ cycles p<=rate.
Definition segment_bound(g: @grader a F)cap:=forall p s r u post,crepSem.code s=code0 ->cycles p<=rate ->crepSem.clock s<cap ->crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->g p s+due r post<=seg p post+rate*(crepSem.clock s-crepSem.clock u).
Lemma call_segment lower cap s k name es r u post:table_rate ->segment_bound lower cap ->crepSem.code s=code0 ->cycles(crepLang.Call k name es)<=rate ->crepSem.clock s<=cap ->crepSem.evaluate(crepLang.Call k name es,s)=(r,u) ->r<>Some crepSem.Error ->grade_layer lower(crepLang.Call k name es)s+due r post<=seg(crepLang.Call k name es)post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros tab small C loop_ok lim E ok.
cbn[grade_layer];unfold call_parts;cbn[seg].
rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E.
destruct(OPT_MMAP(crepSem.eval s)es)as[args|]eqn:args_ok; [|injection E as<- _;congruence].
unfold crepSem.lookup_code in E.
destruct(FLOOKUP(crepSem.code s)name)as[[ns p]|]eqn:L; [|injection E as<- _;congruence].
destruct(andb _ _)eqn:valid; [|injection E as<- _;congruence].
cbv beta iota in E;rewrite ?crepSem.fix_clock_evaluate in E.
destruct(match k with None=>false|Some(rts,_)=>negb(ALL_DISTINCT rts)end)eqn:ret_ok; [injection E as<- _;congruence|].
destruct(crepSem.clock s=?0)eqn:fuel.
{ injection E as<- <-;destruct k as[[vs[[eid h]|]]|];cbn[YCY due];generalize(rate*(crepSem.clock s-crepSem.clock(crepSem.empty_locals s)));lia. }
apply N.eqb_neq in fuel.
set(sb:=crepSem.set_locals(FEMPTY|++ZIP(ns,args)) (crepSem.dec_clock s))in*.
rewrite crepSem.fcl_evaluate in E. destruct(crepSem.evaluate(p,sb))as[br mid]eqn:body_run.
assert(body_ok:br<>Some crepSem.Error)by(intros ->;injection E as<- _;congruence).
rewrite C in L;destruct(tab _ _ _ L)as[base_p loops_p].
assert(clock_b:crepSem.clock sb=crepSem.clock s-1)by reflexivity.
pose proof(crepSem.evaluate_clock _ _ _ _ body_run)as monotone.
pose proof(small p sb br mid 0 C loops_p ltac:(lia)body_run body_ok)as bound.
assert(paid:lower p sb+due br 0+rate<=fee name+rate*(crepSem.clock s-crepSem.clock mid)).
{ replace(crepSem.clock s-crepSem.clock mid)with(1+(crepSem.clock sb-crepSem.clock mid))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia. }
destruct br as[[ | |n|n|vs|eid|f]|];try(injection E as<- _;congruence).
all:destruct k as[[rts[[tag h]|]]|];cbn[YCY due]in*.
all:repeat match type of E with context[if ?test then _ else _] =>destruct test eqn:? in E|- *end.
all:repeat match type of E with context[match OPT_MMAP ?f ?xs with _=>_ end] =>destruct(OPT_MMAP f xs)eqn:? in E|- *end.
all:try solve[injection E as<- _;congruence].
all:try solve[injection E as<- <-;cbn[crepSem.empty_locals crepSem.set_locals crepSem.clock due];lia].
set(sh:=crepSem.set_locals(crepSem.locals s)mid)in*.
assert(Cmid:crepSem.code sh=code0)by(rewrite<-C;exact(crepProps.evaluate_code_invariant _ _ _ _ body_run)).
pose proof(small h sh r u post Cmid loop_ok ltac:(change(crepSem.clock mid<cap);lia)E ok)as bound_h.
pose proof(crepSem.evaluate_clock _ _ _ _ E)as left_h.
change(crepSem.clock sh)with(crepSem.clock mid)in*.
replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock mid)+(crepSem.clock mid-crepSem.clock u))by lia.
rewrite N.mul_add_distr_l;lia.
Qed.
Lemma layer_segment lower cap:table_rate ->segment_bound lower cap ->forall p s r u post,crepSem.code s=code0 ->cycles p<=rate ->crepSem.clock s<=cap ->crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->grade_layer lower p s+due r post<=seg p post+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intros table small p. induction p using crepProps.cprog_nested_ind;intros s outcome u post C R cap_ok E ok;try solve[cbn[seg grade_layer crep_block_ticks];destruct outcome;cbn[due];generalize(rate*(crepSem.clock s-crepSem.clock u));lia];try solve[eapply call_segment;eassumption].
all:cbn[seg grade_layer cycles]in*;rewrite crepSem.evaluate_eqn in E;cbn[crepSem.evaluate_body]in E;rewrite ?crepSem.fcl_evaluate in E.
all:try solve[repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;injection E as<- _;cbn[due grade_layer seg crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
all:try solve[unfold crepSem.sh_mem_op,crepSem.sh_mem_load,crepSem.sh_mem_store in E;repeat match type of E with context[match ?v with _=>_ end]=>destruct v end;injection E as<- _;cbn[due crep_block_ticks];generalize(rate*(crepSem.clock s-crepSem.clock u));lia].
- unfold Yakw. destruct(crepSem.eval s e)as[w|]; [|injection E as<- _;congruence].
set(st:=crepSem.set_locals(crepSem.locals s|+ (v,w))s)in*.
destruct(crepSem.evaluate(p,st))as[x t]eqn:run. injection E as<- <-.
specialize(IHp st x t post C R cap_ok run ok). change(crepSem.clock st)with(crepSem.clock s)in IHp.
cbn[crepSem.clock crepSem.set_locals];lia.
- unfold sequence_price. destruct(crepSem.evaluate(p1,s))as[o st]eqn:A.
assert(okay:o<>Some crepSem.Error)by(intros ->;injection E as<- _;congruence).
pose proof(IHp1 _ _ _(seg p2 post)C ltac:(lia)cap_ok A okay)as left.
destruct o as[o|]; [destruct o;injection E as<- <-;cbn[due]in*;lia|]. cbn[due]in left.
pose proof(crepSem.evaluate_clock _ _ _ _ A).
pose proof(crepSem.evaluate_clock _ _ _ _ E).
assert(cs:crepSem.code st=code0)by(rewrite<-C;exact(crepProps.evaluate_code_invariant _ _ _ _ A)).
specialize(IHp2 _ _ _ post cs ltac:(lia)ltac:(lia)E ok). replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u))by lia.
rewrite N.mul_add_distr_l;lia.
- unfold branch_price. destruct(crepSem.eval s e)as[[w]|]; [|injection E as<- _;congruence].
destruct(negb _)eqn:T; [specialize(IHp1 _ _ _ post C ltac:(lia)cap_ok E ok)|specialize(IHp2 _ _ _ post C ltac:(lia)cap_ok E ok)];lia.
- unfold loop_grade. destruct(crepSem.eval s e)as[[w]|]; [|injection E as<- _;congruence].
destruct(negb _)eqn:guard; [|injection E as<- <-;cbn[due];generalize(rate*(crepSem.clock s-crepSem.clock s));lia].
destruct(crepSem.clock s=?0)eqn:fuel; [injection E as<- <-;reflexivity|| (cbn[due];rewrite N.add_0_r;apply N.le_0_l)|]. apply N.eqb_neq in fuel.
set(entry:=crepSem.dec_clock s)in*.
destruct(crepSem.evaluate(p,entry))as[x st]eqn:body.
assert(body_ok:x<>Some crepSem.Error)by(intros ->;injection E as<- _;congruence).
assert(entry_clock:crepSem.clock entry=crepSem.clock s-1)by reflexivity.
pose proof(crepSem.evaluate_clock _ _ _ _ body)as monotone.
pose proof(IHp entry x st rate C ltac:(lia)ltac:(lia)body body_ok)as body_bound.
assert(paid:comparison_cost e+grade_layer lower p entry+due x rate<=rate*(crepSem.clock s-crepSem.clock st)+rate).
{ replace(crepSem.clock s-crepSem.clock st)with(1+(crepSem.clock entry-crepSem.clock st))by lia.
rewrite N.mul_add_distr_l,N.mul_1_r;lia. }
assert(cs:crepSem.code st=code0)by(rewrite<-C;exact(crepProps.evaluate_code_invariant _ _ _ _ body)).
destruct x as[[ | | [|j] | [|j] | | | ]|];cbn[YKH due]in*;try solve[injection E as<- <-;cbn[due];lia].
all:pose proof(small(crepLang.While e p)_ _ _ post cs R ltac:(lia)E ok)as more;cbn[seg]in more;pose proof(crepSem.evaluate_clock _ _ _ _ E)as monotone2;replace(crepSem.clock s-crepSem.clock u)with((crepSem.clock s-crepSem.clock st)+(crepSem.clock st-crepSem.clock u))by lia;rewrite N.mul_add_distr_l;lia.
- destruct(crepSem.clock s=?0)eqn:Z;injection E as<- <-;cbn[due crep_block_ticks].
+generalize(rate*(crepSem.clock s-crepSem.clock(crepSem.empty_locals s)));lia.
+apply N.eqb_neq in Z. change(crepSem.clock(crepSem.dec_clock s))with(crepSem.clock s-1).
replace(crepSem.clock s-(crepSem.clock s-1))with 1 by lia;rewrite N.mul_1_r;lia.
Qed.
Theorem crep_steps_bound:table_rate ->forall p(s:crepSem.state a F)r u,crepSem.code s=code0 ->cycles p<=rate ->crepSem.evaluate(p,s)=(r,u) ->r<>Some crepSem.Error ->crep_steps p s<=seg p 0+rate*(crepSem.clock s-crepSem.clock u).
Proof.
intro tab. assert(all:forall n,segment_bound(execution_grade n) (N.of_nat(Datatypes.S n))).
{ induction n as[|n IH];intros p s r u post C R cap_ok E ok;cbn[execution_grade].
- eapply(layer_segment _ 0 tab);try eassumption; [intros p0 st rr t H1 H2 H3;lia|lia].
- eapply(layer_segment _ _ tab IH);try eassumption;lia. }
intros p s r u C R E ok. specialize(all(N.to_nat(crepSem.clock s))p s r u 0 C R ltac:(lia)E ok). unfold crep_steps;lia.
Qed.
End Segments.
End Qewn.
Module Qewo.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.
Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.
Import pan_commonProps loopSem loopProps.
Open Scope N_scope.
Import crep_to_loopProof.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Definition join(x y:crepLang.prog 64):=match x with crepLang.Tick=>y|_=>match y with crepLang.Tick=>x|_=>crepLang.Seq x y end end.
Fixpoint erase(p:crepLang.prog 64):crepLang.prog 64:=match p with|crepLang.Dec n e q=>crepLang.Dec n e(erase q) |crepLang.Seq x y=>join(erase x) (erase y) |crepLang.If e x y=>crepLang.If e(erase x) (erase y) |crepLang.While e q=>crepLang.While e(erase q) |crepLang.Call(Some(v,Some(k,q)))f es=>crepLang.Call(Some(v,Some(k,erase q)))f es|_=>p end.
End Qewo.
Module Qewp.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.
Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.
Import pan_commonProps loopSem loopProps.
Open Scope N_scope.
Import crep_to_loopProof.
Import Qa4E.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qew5 Qewe Qewo Qa49.
Import crepSem.
Local Opaque crepSem.evaluate.
Section Transport.
Context {F:Type}.
Definition stripped(s:crepSem.state 64 F)k:=set_clock k(set_code(FMAP_MAP2(fun '(_,(ns,p))=>(ns,erase p)) (code s))s).
Definition follows(g h:@grader 64 F)p(s:crepSem.state 64 F) :=forall r t k,crepSem.evaluate(p,s)=(r,t) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->clock s<=k ->exists l,clock t<=l/\ crepSem.evaluate(erase p,stripped s k)=(r,stripped t l) /\ h(erase p) (stripped s k)<=g p s.
Lemma YmwT(p:crepLang.prog 64):ticks_only p=true->erase p=crepLang.Tick.
Proof.
induction p;cbn[ticks_only];intro H;try discriminate;try reflexivity.
apply Bool.andb_true_iff in H as[L R]. cbn[erase];rewrite IHp1,IHp2 by assumption;reflexivity.
Qed.
Lemma YmwU g h(s:crepSem.state 64 F)p q:follows(free_layer g) (grade_layer h)p s -> (forall m,crepSem.evaluate(p,s)=(None,m)->follows(free_layer g) (grade_layer h)q m) ->follows(free_layer g) (grade_layer h) (crepLang.Seq p q)s.
Proof.
intros P Q r t k Run Good Nt Le.
rewrite crepSem.evaluate_eqn in Run;cbn[crepSem.evaluate_body]in Run;rewrite crepSem.fcl_evaluate in Run.
cbn[erase grade_layer free_layer];unfold sequence_price.
destruct(crepSem.evaluate(p,s))as[a m]eqn:A.
destruct(P a m k A ltac:(intro T;rewrite T in Run;injection Run as<- _;contradiction)ltac:(intro T;rewrite T in Run;injection Run as<- _;contradiction)Le)as(j&J&B&C).
unfold join;remember(erase p)as x in B,C|-*.
assert(No:x<>crepLang.Tick ->rebate p=0).
{ intro N;unfold rebate;destruct(ticks_only p)eqn:T;[exfalso;apply N;rewrite Heqx;now apply YmwT|reflexivity]. }
destruct a as[r0|].
- injection Run as<- <-. exists j;split;[exact J|].
assert(N:x<>crepLang.Tick).
{ intros ->;rewrite crepSem.evaluate_eqn in B;cbn[crepSem.evaluate_body]in B.
destruct(_=?0);[injection B as<- _;contradiction|discriminate]. }
destruct(classic(erase q=crepLang.Tick))as[Z|NZ].
{ rewrite Z;rewrite No by exact N;destruct x;try congruence; (split;[exact B|lia]). }
replace(match x with crepLang.Tick=>erase q|_=>match erase q with crepLang.Tick=>x|_=>crepLang.Seq x(erase q)end end)with(crepLang.Seq x(erase q))by(destruct x;destruct(erase q);congruence).
split;[rewrite crepSem.evaluate_eqn;cbn[crepSem.evaluate_body];rewrite crepSem.fcl_evaluate,B;reflexivity|].
cbn[grade_layer];unfold sequence_price;rewrite B,No by exact N;lia.
- destruct(Q m eq_refl r t j Run Good Nt J)as(l&L&D&E).
destruct(classic(x=crepLang.Tick))as[->|N].
+rewrite crepSem.evaluate_eqn in B;cbn[crepSem.evaluate_body]in B.
destruct(_=?0);[discriminate|]. apply(f_equal snd)in B;cbn[snd]in B.
assert(Eq:stripped s k=stripped m k).
{ change(set_clock k(dec_clock(stripped s k))=set_clock k(stripped m j)).
now rewrite B. }
destruct(Q m eq_refl r t k Run Good Nt ltac:(pose proof(crepSem.evaluate_clock _ _ _ _ A);lia))as(l' &L' &D' &E').
exists l';split;[exact L'|]. rewrite Eq;split;[exact D'|lia].
+destruct(classic(erase q=crepLang.Tick))as[Z|NZ].
{ rewrite Z in D|-*;rewrite crepSem.evaluate_eqn in D;cbn[crepSem.evaluate_body]in D.
destruct(_=?0);[injection D as<- _;contradiction|].
assert(U:r=None)by exact(eq_sym(f_equal(@fst _ _)D));subst r.
assert(Eq:stripped m j=stripped t j).
{ change(set_clock j(dec_clock(stripped m j))=set_clock j(stripped t l)).
apply(f_equal snd)in D;cbn[snd]in D;now rewrite D. }
exists j;split;[pose proof(crepSem.evaluate_clock _ _ _ _ Run);lia|].
rewrite No by exact N;rewrite<-Eq;destruct x;try congruence; (split;[exact B|lia]). }
exists l;split;[exact L|]. replace(match x with crepLang.Tick=>erase q|_=>match erase q with crepLang.Tick=>x|_=>crepLang.Seq x(erase q)end end)with(crepLang.Seq x(erase q))by(destruct x;destruct(erase q);congruence).
split;[rewrite crepSem.evaluate_eqn;cbn[crepSem.evaluate_body];rewrite crepSem.fcl_evaluate,B;exact D|].
cbn[grade_layer];unfold sequence_price;rewrite B,No by exact N;lia.
Qed.
End Transport.
End Qewp.
Module Qewq.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.
Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.
Import pan_commonProps loopSem loopProps.
Open Scope N_scope.
Import crep_to_loopProof.
Import Qa4E.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qew3 Qew5 Qewe Qewo.
Import crepSem.
Local Opaque crepSem.evaluate.
Import Qewp Qa4B.
Local Open Scope fmap_scope.
Section Transport.
Context {F:Type}.
Lemma YmwV(s:crepSem.state 64 F)k:eval(stripped s k)=eval s.
Proof. unfold stripped;rewrite crepProps.eval_set_clock,crepProps.eval_set_code;reflexivity. Qed.
Lemma YmwW g h(s:crepSem.state 64 F)e p q:follows(free_layer g) (grade_layer h)p s ->follows(free_layer g) (grade_layer h)q s ->follows(free_layer g) (grade_layer h) (crepLang.If e p q)s.
Proof.
intros P Q r t k Run Good Nt Le;cbn[erase grade_layer free_layer];unfold Ymtt.
rewrite crepSem.evaluate_eqn in Run|-*;cbn[crepSem.evaluate_body]in Run|-*;rewrite YmwV.
destruct(eval s e)as[[w]|];[|injection Run as<- <-;exists k;split;[exact Le|split;[reflexivity|lia]]].
destruct(negb _).
- destruct(P r t k Run Good Nt Le)as(l&L&E&D);exists l;repeat split;try assumption;rewrite E,Run;lia.
- destruct(Q r t k Run Good Nt Le)as(l&L&E&D);exists l;repeat split;try assumption;rewrite E,Run;lia.
Qed.
Lemma YmwX g h(s:crepSem.state 64 F)v e p: (forall w,eval s e=Some w ->follows(free_layer g) (grade_layer h)p(set_locals(locals s|+ (v,w))s)) ->follows(free_layer g) (grade_layer h) (crepLang.Dec v e p)s.
Proof.
intros P r t k Run Good Nt Le;cbn[erase grade_layer free_layer];unfold Yakw.
rewrite crepSem.evaluate_eqn in Run|-*;cbn[crepSem.evaluate_body]in Run|-*;rewrite YmwV.
destruct(eval s e)as[w|];[|injection Run as<- <-;exists k;split;[exact Le|split;[reflexivity|lia]]].
set(x:=set_locals(locals s|+ (v,w))s)in*.
destruct(crepSem.evaluate(p,x))as[a u]eqn:A.
pose proof(f_equal fst Run)as R;cbn[fst]in R;subst a.
apply(f_equal snd)in Run;cbn[snd]in Run;subst t.
destruct(P w eq_refl r u k A Good Nt Le)as(l&L&E&D).
exists l;split;[exact L|].
change(set_locals(locals(stripped s k) |+ (v,w)) (stripped s k))with(stripped x k).
fold x in E,D. rewrite E;split;[reflexivity|lia].
Qed.
End Transport.
End Qewq.
Module Qewr.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.
Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.
Import pan_commonProps loopSem loopProps.
Open Scope N_scope.
Import crep_to_loopProof.
Import Qa4E.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qew5 Qewe Qewo.
Import crepSem.
Local Opaque crepSem.evaluate.
Import Qewp Qa4C.
Local Open Scope fmap_scope.
Import Qewq.
Section Transport.
Context {F:Type}.
Lemma YmwY g h(s:crepSem.state 64 F)e p:follows(free_layer g) (grade_layer h)p(dec_clock s) -> (forall m,clock m<clock s ->follows g h(crepLang.While e p)m) ->follows(free_layer g) (grade_layer h) (crepLang.While e p)s.
Proof.
intros P Q r t k Run Good Nt Le;cbn[erase grade_layer free_layer];unfold loop_grade.
rewrite crepSem.evaluate_eqn in Run|-*;cbn[crepSem.evaluate_body]in Run|-*;rewrite ?crepSem.fcl_evaluate in Run|-*;rewrite YmwV.
destruct(eval s e)as[[w]|];[|injection Run as<- <-;exists k;split;[exact Le|split;[reflexivity|lia]]].
destruct(negb _);[|injection Run as<- <-;exists k;split;[exact Le|split;[reflexivity|lia]]].
destruct(clock s=?0)eqn:Z;[injection Run as<- _;contradiction|apply N.eqb_neq in Z].
change(clock(stripped s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia)).
change(dec_clock(stripped s k))with(stripped(dec_clock s) (k-1)).
destruct(crepSem.evaluate(p,dec_clock s))as[a m]eqn:A.
assert(Ok:a<>Some crepSem.TimeOut)by(intros ->;injection Run as<- _;contradiction).
assert(Cs:clock(dec_clock s)=clock s-1)by reflexivity.
destruct(P a m(k-1)A ltac:(intros ->;injection Run as<- _;contradiction)Ok ltac:(lia))as(j&J&B&C);rewrite B.
pose proof(crepSem.evaluate_clock _ _ _ _ A).
destruct a as[[ | | [|i] | [|i] | | | ]|];cbn[YKH]in*;try solve[injection Run as<- <-;exists j;split;[exact J|split;[reflexivity|lia]]].
all:destruct(Q m ltac:(lia)r t j Run Good Nt J)as(l&L&D&E);cbn[erase]in D,E;exists l;split;[exact L|split;[exact D|lia]].
Qed.
End Transport.
End Qewr.
Module Qews.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.
Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.
Import pan_commonProps loopSem loopProps.
Open Scope N_scope.
Import crep_to_loopProof.
Import Qa4E.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qew5 Qewe Qewo.
Import crepSem.
Local Opaque crepSem.evaluate.
Import Qewp Qewq Qa4D.
Local Open Scope fmap_scope.
Section Transport.
Context {F:Type}.
Lemma YmwZ g h(s:crepSem.state 64 F)kind name es: (forall p m,clock m<clock s ->follows g h p m) ->follows(free_layer g) (grade_layer h) (crepLang.Call kind name es)s.
Proof.
intros IH r t k Run Good Nt Le.
rewrite crepSem.evaluate_eqn in Run;cbn[crepSem.evaluate_body]in Run.
cbn[grade_layer free_layer];unfold call_parts.
destruct(OPT_MMAP(eval s)es)as[args|]eqn:A;[|injection Run as<- _;contradiction].
unfold lookup_code in Run.
destruct(FLOOKUP(code s)name)as[[ns p]|]eqn:L;[|injection Run as<- _;contradiction].
destruct(andb _ _)eqn:V;[|injection Run as<- _;contradiction].
destruct(match kind with None=>false|Some(rts,_)=>negb(ALL_DISTINCT rts)end)eqn:K;[injection Run as<- _;contradiction|].
destruct(clock s=?0)eqn:Z;[injection Run as<- _;contradiction|apply N.eqb_neq in Z].
set(x:=set_locals(FEMPTY|++ZIP(ns,args))(dec_clock s))in*.
rewrite crepSem.fcl_evaluate in Run.
destruct(crepSem.evaluate(p,x))as[a m]eqn:P.
assert(X:clock x=clock s-1)by reflexivity.
destruct(IH p x ltac:(lia)a m(k-1)P ltac:(intros ->;injection Run as<- _;contradiction)ltac:(intros ->;injection Run as<- _;contradiction)ltac:(lia))as(j&J&B&C).
pose proof(crepSem.evaluate_clock _ _ _ _ P).
assert(L':FLOOKUP(code(stripped s k))name=Some(ns,erase p)).
{ unfold stripped;cbn[code set_clock set_code];rewrite FLOOKUP_FMAP_MAP2,L;reflexivity. }
destruct kind as[[rts[[tag q]|]]|];cbn[erase grade_layer free_layer]in*;unfold call_parts;rewrite crepSem.evaluate_eqn;cbn[crepSem.evaluate_body]in*;rewrite YmwV,A;unfold lookup_code;rewrite L',V;cbn beta iota in*;try rewrite K.
all:change(clock(stripped s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia));rewrite crepSem.fcl_evaluate;change(set_locals(FEMPTY|++ZIP(ns,args))(dec_clock(stripped s k)))with(stripped x(k-1));rewrite B.
all:destruct a as[[ | |n|n|vs|eid|f]|];cbn[YCY]in*;try solve[injection Run as<- _;contradiction].
all:try solve[repeat match type of Run with context[if ?b then _ else _]=>destruct b end;injection Run as<- <-;exists j;split;[exact J|split;[reflexivity|lia]]].
all:change(locals(stripped s k))with(locals s).
all:try solve[destruct(negb(LENGTH vs=? LENGTH rts));[injection Run as<- _;contradiction|];destruct(OPT_MMAP(FLOOKUP(locals s))rts);[injection Run as<- <-;exists j;split;[exact J|split;[reflexivity|lia]]|injection Run as<- _;contradiction]].
destruct(bool_decide(eid=tag));[|injection Run as<- <-;exists j;split;[exact J|split;[reflexivity|lia]]].
set(z:=set_locals(locals s)m)in*.
destruct(IH q z ltac:(change(clock z)with(clock m);lia)r t j Run Good Nt J)as(l&L0&D&E).
change(set_locals(locals s)(stripped m j))with(stripped z j).
exists l;split;[exact L0|split;[exact D|lia]].
Qed.
End Transport.
End Qews.
Module Qewt.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.
Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.
Import pan_commonProps loopSem loopProps.
Open Scope N_scope.
Import crep_to_loopProof.
Import Qa4E.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qdn7 Qew5 Qewe Qewo.
Import crepSem.
Local Opaque crepSem.evaluate.
Import Qewp Qewq.
Local Open Scope fmap_scope.
Section Transport.
Context {F:Type}.
Lemma Ymwa g h(s:crepSem.state 64 F)p:atomic p ->follows(free_layer g) (grade_layer h)p s.
Proof.
destruct p;cbn[atomic];intros At r t k E Good Nt Le;try contradiction;cbn[erase grade_layer free_layer];rewrite crepSem.evaluate_eqn in E|-*;cbn[crepSem.evaluate_body]in E|-*;rewrite ?YmwV;try unfold crepSem.sh_mem_op,crepSem.sh_mem_load,crepSem.sh_mem_store in E|-*;cbn[stripped crepSem.set_clock crepSem.set_code crepSem.locals crepSem.memory crepSem.memaddrs crepSem.sh_memaddrs crepSem.be crepSem.ffi crepSem.clock crepSem.globals];repeat match type of E with context[match ?v with _=>_ end]=>destruct v eqn:? end;try solve[injection E as<- <-;exists k;split;[exact Le|split;[reflexivity|apply N.le_refl]]];try solve[injection E as<- _;contradiction].
injection E as<- <-. exists(k-1). split;[change(clock(dec_clock s))with(clock s-1);lia|].
match goal with H:(clock s=?0)=false|-_=>apply N.eqb_neq in H end.
rewrite(proj2(N.eqb_neq k 0)ltac:(lia));split;[reflexivity|apply N.le_refl].
Qed.
End Transport.
End Qewt.
Module Qewu.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.
Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.
Import pan_commonProps loopSem loopProps.
Open Scope N_scope.
Import crep_to_loopProof.
Import Qa4E.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qew5 Qewe Qewo.
Import crepSem.
Local Opaque crepSem.evaluate.
Import Qewp Qewq Qewr.
Local Open Scope fmap_scope.
Import Qews Qewt.
Section Transport.
Context {F:Type}.
Lemma Ymwb g h cap: (forall p(s:crepSem.state 64 F),clock s<cap ->follows g h p s) ->forall p(s:crepSem.state 64 F),clock s<=cap ->follows(free_layer g) (grade_layer h)p s.
Proof.
intros IH p;induction p using crepProps.cprog_nested_ind;intros s Le;try solve[apply Ymwa;exact Logic.I];try solve[apply YmwZ;intros;apply IH;lia].
- apply YmwX;intros;apply IHp;exact Le.
- apply YmwU;[now apply IHp1|]. intros m E;apply IHp2;pose proof(crepSem.evaluate_clock _ _ _ _ E);lia.
- apply YmwW;[apply IHp1|apply IHp2];assumption.
- apply YmwY.
+apply IHp;change(clock(dec_clock s))with(clock s-1);lia.
+intros;apply IH;lia.
Qed.
Lemma Ymwc n p(s:crepSem.state 64 F):clock s<=N.of_nat n ->follows(free_grade n) (execution_grade n)p s.
Proof.
revert p s;induction n;intros p s L;cbn[execution_grade free_grade].
- apply(Ymwb _ _ 0);[intros;lia|exact L].
- apply(Ymwb _ _(N.of_nat(Datatypes.S n)));[intros;apply IHn;lia|exact L].
Qed.
Theorem Ymwd p(s:crepSem.state 64 F)r t:crepSem.evaluate(p,s)=(r,t) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->exists l,clock t<=l/\ crepSem.evaluate(erase p,stripped s(clock s))=(r,stripped t l) /\ crep_steps(erase p) (stripped s(clock s))<=free_steps p s.
Proof.
intros E Good Nt;exact(Ymwc(N.to_nat(clock s))p s ltac:(lia)r t(clock s)E Good Nt(N.le_refl _)).
Qed.
End Transport.
End Qewu.
Module Qewv.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.
Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.
Import pan_commonProps loopSem loopProps.
Open Scope N_scope.
Import crep_to_loopProof.
Import Qa4I.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qa4J Qewg Qewh Qewp Qew8 Qewu Qewf Qewo.
Definition Ymwe input mem:=crepSem.set_code(alist_to_fmap Qewg.down)(YF9 input mem).
Definition proc64:= (funname*(list N*crepLang.prog 64))%type.
Definition Ymwf(f:crepLang.prog 64->crepLang.prog 64) (l:list proc64):=List.map(fun '(name,(ns,p))=>(name,(ns,f p)))l.
Definition Ytw(f:crepLang.prog 64->crepLang.prog 64) (m:fmap funname(list N*crepLang.prog 64)):=FMAP_MAP2(fun '(_,(ns,p))=>(ns,f p))m.
Lemma Ymwg f l:Ytw f(alist_to_fmap l)=alist_to_fmap(Ymwf f l).
Proof.
apply fmap_ext;intro name;unfold Ytw,Ymwf;rewrite FLOOKUP_FMAP_MAP2,!FLOOKUP_alist_to_fmap.
induction l as[|[g[ns p]]l IH];[reflexivity|].
cbn[ALOOKUP List.map];destruct(decide(g=name));[reflexivity|exact IH].
Qed.
Lemma Ymwh:Ymwf erase(Ymwf crep_arith.simp_prog Qewg.down)=Ymwf crep_arith.simp_prog FrontendCrep.crep.
Proof. vm_cast_no_check(eq_refl(Ymwf crep_arith.simp_prog FrontendCrep.crep)). Qed.
Local Opaque Qewg.down FrontendCrep.crep YF9 alist_to_fmap FMAP_MAP2.
Lemma Ymwi {F} (s:crepSem.state 64 F)k c:Ytw erase(Ytw crep_arith.simp_prog c)=Ytw crep_arith.simp_prog(crepSem.code s) ->stripped(YLm(crepSem.set_clock k(crepSem.set_code c s)))k=YLm(crepSem.set_clock k s).
Proof.
intros C;exact(f_equal(fun d=>crepSem.set_code d(crepSem.set_clock k s))C).
Qed.
Lemma Ymwj input mem k:stripped(YLm(crepSem.set_clock k(Ymwe input mem)))k=YLm(crepSem.set_clock k(YF9 input mem)).
Proof.
assert(C:Ytw erase(Ytw crep_arith.simp_prog(alist_to_fmap Qewg.down))=Ytw crep_arith.simp_prog(crepSem.code(YF9 input mem))).
{ rewrite YalH,!Ymwg,Ymwh;reflexivity. }
unfold Ymwe. apply Ymwi. exact C.
Qed.
Theorem Ymwk input mem k r u:crepSem.evaluate(crepLang.Call None(strlit "main") [],crepSem.set_clock k(Ymwe input mem))=(r,u) ->r<>Some crepSem.Error ->r<>Some crepSem.TimeOut ->guest_entry_grade input mem k<=5*(k-crepSem.clock u).
Proof.
intros E ok Nt. set(s:=crepSem.set_clock k(Ymwe input mem))in*.
pose proof(crep_arithProof.simp_prog_correct _ _ _ _ E ok)as run.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],YLm s)=(r,YLm u))in run.
pose proof(free_steps_bound fee5 5 _ rate5(crepLang.Call None(strlit "main") []) (YLm s)r(YLm u))as B.
assert(C:crepSem.code(YLm s)=FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap Qewg.down)).
{ reflexivity. }
specialize(B C(N.le_0_l _)run ok Nt).
assert(Z:seg fee5 5(crepLang.Call(a:=64)None(strlit "main") [])0=0).
{ change(0+(fee5(strlit "main")-5)=0). rewrite N.add_0_l;apply N.sub_0_le;exact(proj2 Qewh.checked_table). }
rewrite Z,N.add_0_l in B. destruct(Ymwd _ _ _ _ run ok Nt)as(l&_&_&Bound).
change(crepSem.clock(YLm s))with k in Bound;unfold s in Bound;rewrite Ymwj in Bound.
exact(N.le_trans _ _ _ Bound B).
Qed.
End Qewv.
Module Qeww.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.
Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.
Import pan_commonProps loopSem loopProps.
Open Scope N_scope.
Import crep_to_loopProof.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qdo5 QewG Qewv.
Import Challenge NatE SubmissionModel Observations.
Import GasLimit.
Import QmN Qa4n QewF.
Definition local_runs cap:=forall input,declaredGasLimit input<=200000000 ->forall out events,sourceBehaviour input=Terminate out events ->coveredOutcome out ->exists q v,crepSem.evaluate(crepLang.Call None(strlit "main") [],crepSem.set_clock(SUC cap) (Ymwe input Y7V))=(q,v) /\ q<>Some crepSem.Error/\ q<>Some crepSem.TimeOut.
Import Qa4n QewF.
Lemma charged_inputs cap:covered_clock cap ->local_runs cap ->YlYO(6*SUC cap).
Proof.
intros P R input gas out events src ok target_mem T base.
pose proof(P input gas out events src ok)as price.
destruct(R input gas out events src ok)as(q&v&E&O&Nt).
pose proof(Ymwk _ _ _ _ _ E O Nt)as grade.
destruct(loop_run_at_clock input Y7V target_mem out events cap base Yam3 T price src)as(extra&r&u&bound&run&outcome&trace).
exists(SUC cap+extra),r,u. split; [clear -bound grade;cbn zeta in*;lia|auto].
Qed.
Import Challenge NatE SubmissionModel.
Import BaselineCertificate.
Import GasLimit.
Import Submission.
Import QmN.
End Qeww.
Module Qewx.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import QeQ QaP.
Open Scope N_scope.
Import ZArith.
Local Opaque evaluate.
Definition Ymwl(x:varname):exp 64:=Op asm.Add[Var Local x;panLang.Const(n2w 1)].
Definition is_inc(x:varname)(e:exp 64):bool:=match e with|Op asm.Add[Var Local y;panLang.Const k]=>bool_decide(x=y) &&bool_decide(k=n2w 1) |_=>false end.
Lemma Ymwm x e:is_inc x e=true ->e=Ymwl x.
Proof.
unfold is_inc;destruct e;try discriminate;repeat match goal with|-context[match ?v with _=>_ end]=>destruct v;try discriminate end;rewrite Bool.andb_true_iff;intros[A B];apply bool_decide_spec in A,B;unfold Ymwl;congruence.
Qed.
Fixpoint walk(x:varname)(p:prog 64)(i:bool):option bool:=match p with|Dec y _ _ q=>if bool_decide(x=y)then None else walk x q i|Assign Local y e=>if bool_decide(x=y)then if i then None else if is_inc x e then Some true else None else Some i|Seq l r=>match walk x l i with Some h=>walk x r h|None=>None end|_=>None end.
Section Offset.
Variable offset:N.
Hypothesis small:offset=0 \/offset=1 \/offset=2 \/offset=3 \/offset=4.
Definition at_bit {F} x i(st0:state 64 F):=FLOOKUP(locals st0)x=Some(Val(Word(n2w(if i:bool then offset+1 else offset)))).
Lemma advance {F} x p(st0 t:state 64 F)i j:walk x p i=Some j ->at_bit x i st0 ->evaluate(p,st0)=(None,t)->at_bit x j t.
Proof.
revert st0 t i j;induction p;intros st0 t i j W A E;cbn[walk]in W;try discriminate W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(bool_decide(x=m))eqn:D;[discriminate|assert(x<>m)by(intro H;rewrite(proj2(bool_decide_spec _)H)in D;discriminate)].
destruct(eval st0 e)as[v|];[destruct(bool_decide(s=shape_of v))|];try discriminate E.
destruct(evaluate(p,_))as[r u]eqn:R. injection E as B<-;subst r.
assert(C:at_bit x i(set_locals(locals st0|+(m,v))st0)).
{ unfold at_bit;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact A]. }
specialize(IHp _ _ _ _ W C R).
unfold at_bit;cbn[set_locals locals];destruct(FLOOKUP(locals st0)m);cbn[res_var];rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;destruct(decide _);try congruence;exact IHp.
- destruct v;try discriminate W.
destruct(bool_decide(x=m))eqn:D.
+apply bool_decide_spec in D;subst m;destruct i;try discriminate W.
destruct(is_inc x e)eqn:L;[apply Ymwm in L;subst e|discriminate W].
injection W as<-. unfold at_bit in A. cbn[Ymwl eval extra.OPT_MMAP]in E;rewrite A in E.
assert(Step:((if is_valid_value st0 Local x(Val(Word(n2w(offset+1))))then(None,set_kvar Local x(Val(Word(n2w(offset+1))))st0)else(Some(@panSem.Error 64),st0))=(None,t)))by(destruct small as[H0|[H0|[H0|[H0|H0]]]];rewrite H0 in E|- *;exact E).
clear E;rename Step into E.
destruct(is_valid_value _ _ _ _);[|discriminate E];injection E as<-.
unfold at_bit;cbn[set_kvar set_var locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+assert(x<>m)by(intro H;rewrite(proj2(bool_decide_spec _)H)in D;discriminate);injection W as<-.
destruct(eval st0 e);[destruct(is_valid_value _ _ _ _)|];try discriminate E.
injection E as<-;unfold at_bit;cbn[set_kvar set_var locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact A].
- destruct(walk x p1 i)eqn:B;[|discriminate W].
destruct(evaluate(p1,st0))as[[r|]u]eqn:R;[discriminate E|].
exact(IHp2 _ _ _ _ W(IHp1 _ _ _ _ B A R)E).
Qed.
End Offset.
End Qewx.
Module Qewy.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qao QeQ QaP.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
  Import Qewg QdOm.
Local Open Scope Z_scope.
Definition bare p:=match p with panLang.Tick|panLang.Seq panLang.Tick _=>0%N|_=>YA p end.
Fixpoint straight(p:prog 64):bool:=match p with|panLang.Break=>false|Seq x y|If _ x y=>straight x&&straight y|Dec _ _ _ q|DecCall _ _ _ _ q=>straight q|Call(Some(_,Some(_,(_,h))))_ _=>straight h|_=>true end.
Definition is_t(x:prog 64):=match x with panLang.Tick|Assign _ _ _|Store _ _=>true|_=>false end.
Fixpoint plain(p:prog 64):bool:=match p with|Assign _ _ _=>true|Seq x y=>plain x&&plain y|Dec _ _ _ q=>plain q|_=>false end.
Fixpoint base(p:prog 64):Z:=Z.of_N(bare p)+match p with|Seq x y=>base x+base y|Dec _ _ _ q=>base q|_=>0 end.
Definition award b p:=if plain p then Z.max 0(base p-b)else 0.
Definition guard(x:varname):exp 64:=Cmp asm.Less(Var Local x)(panLang.Const(n2w 24)).
Definition hits(x:varname)(e g:exp 64):bool:=match e,g with|panLang.Const w,Cmp asm.Less(Var Local y)(panLang.Const v)=>bool_decide(x=y) &&bool_decide(w=n2w 0) &&bool_decide(v=n2w 24) |_,_=>false end.
Import Qewx.
Local Open Scope Z_scope.
Definition doubles(x:varname)q:=match walk x q false with Some true=>true|_=>false end.
Definition credit b(x:varname)(e:exp 64)(p:prog 64):Z:=match p with|Seq(While g q)_=>if hits x e g then award b q+(if doubles x q then 3*award b q else 0)else 0|_=>0 end.
Definition credits:Type:=(Z*Z)%type.
Fixpoint flows(b:Z)(allow:funname->credits)(p:prog 64):Z*Z*Z:=let own:=Z.of_N(bare p)in match p with|Seq x y=>let l:=flows b allow x in let r:=flows b allow y in(own+Z.min(if is_t x then 10000+fst(fst l)else fst(fst l)) (snd(fst l)+fst(fst r)),own+snd(fst l)+snd(fst r),own+Z.min(snd l) (snd(fst l)+snd r)) |If _ x y=>let l:=flows b allow x in let r:=flows b allow y in(own+Z.min 0(Z.min(fst(fst l))(fst(fst r))),own+Z.min(snd(fst l))(snd(fst r)),own+Z.min(snd l)(snd r)) |Dec x _ e q=>let z:=flows b allow q in let h:=own+credit b x e q in(h+fst(fst z),h+snd(fst z),h+snd z) |While _ q=>let z:=flows b allow q in let g:=own+Z.min 0(fst(fst z)-b)in(g,if straight q then own else g,own+snd z-b) |Call k f _=>let v:=fst(allow f)-b in let d:=own+snd(allow f)-b in let g:=own+Z.min 0 v in match k with|Some(_,Some(_,(_,h)))=>let a:=own+Z.min 0(v+Z.min 0(fst(fst(flows b allow h))))in(a,own+Z.min(snd(allow f)-b)(v+snd(fst(flows b allow h))),own+v+snd(flows b allow h)) |Some(_,None)=>(g,d,10000) |None=>(g,10000,d)end|DecCall _ _ f _ q=>let z:=flows b allow q in let d:=snd(allow f)-b in(own+Z.min 0(Z.min(fst(allow f)-b)(d+fst(fst z))),own+d+snd(fst z),own+d+snd z) |Tick=>(own-b,own-b,10000) |panLang.Return _=>(own,10000,own) |panLang.Raise _ _=>(own,10000,10000) |_=>(own,own,10000)end.
Definition surplus b allow p:=let z:=flows b allow p in(fst(fst z),snd z).
Definition reserve_get(table:fmap funname credits)f:=match FLOOKUP table f with Some n=>n|None=>(0,0)end.
Fixpoint safe b allow(p:prog 64):bool:=match p with|panLang.Continue=>false|Seq x y|If _ x y=>safe b allow x&&safe b allow y|Dec _ _ _ q=>safe b allow q|While _ q=>(b<=?Z.of_N(bare p)+snd(fst(flows b allow q)))&&safe b allow q|Call(Some(_,Some(_,(_,h))))_ _=>safe b allow h|DecCall _ _ _ _ q=>safe b allow q|_=>true end.
Definition ok b allow(fn:funname*(list(varname*shape)*(prog 64*shape))):=let '(f,(_, (p,_))):=fn in safe b allow p&& ((fst(allow f)<=?fst(surplus b allow p)) && (snd(allow f)<=?snd(surplus b allow p))).
Definition improve b(a:funname->credits):=reserve_get(FUPDATE_LIST FEMPTY(List.map(fun x=>(fst x,surplus b a(fst(snd(snd x)))))(functions shadow))).
Fixpoint updated b(n:nat):funname->credits:=match n with O=>(fun f=>(QdOm.guest_allow f,QdOm.guest_allow f))|Datatypes.S i=>improve b(updated b i)end.
Definition a5:=updated 9 18.
Definition shadow_table:=FUPDATE_LIST FEMPTY(functions shadow).
Definition valid:=safe 9 a5.
Local Opaque a5.
Lemma checked_lookup(fs:list(funname*(list(varname*shape)*(prog 64*shape))))b allow name args p rt:List.forallb(ok b allow)fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)name=Some(args,(p,rt)) ->safe b allow p=true/\ fst(allow name)<=fst(surplus b allow p) /\ snd(allow name)<=snd(surplus b allow p).
Proof.
intros H;rewrite FLOOKUP_FUPDATE_LIST.
destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L.
rewrite List.forallb_forall in H;specialize(H _ L).
apply Bool.andb_true_iff in H as[A B];rewrite Bool.andb_true_iff,!Z.leb_le in B;auto.
Qed.
Section Tables.
Variable fs:list(funname*(list(varname*shape)*(prog 64*shape))).
Hypothesis OK:List.forallb(ok 9 a5)fs=true.
Definition env:=FUPDATE_LIST FEMPTY fs.
Lemma rate_lookup name args p rt:FLOOKUP env name=Some(args,(p,rt)) ->valid p=true/\ fst(a5 name)<=fst(surplus 9 a5 p) /\ snd(a5 name)<=snd(surplus 9 a5 p).
Proof. exact(checked_lookup fs 9 a5 name args p rt OK). Qed.
Lemma rate_callee {F} (s:state 64 F)name(vs:list(v 64))p ls rt:code s=env ->lookup_code(code s)name vs=Some(p,(ls,rt)) ->valid p=true/\ fst(a5 name)<=fst(surplus 9 a5 p) /\ snd(a5 name)<=snd(surplus 9 a5 p).
Proof.
intros C;unfold lookup_code;rewrite C;destruct(FLOOKUP env name)as[[args[q sh]]|]eqn:L;[|discriminate].
destruct(andb _ _);[|discriminate];intros[= <- <- <-];exact(rate_lookup _ _ _ _ L).
Qed.
End Tables.
Local Opaque shadow_table a5 bare evaluate.
End Qewy.
Module Qewz.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import QeQ QaP.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qewg Qewy QbM.
Local Open Scope fmap_scope.
Definition orig_table:=FUPDATE_LIST FEMPTY(functions sourceDeclarations).
Definition altered(x:funname*(list(varname*shape)*(prog 64*shape))):=let '(f,(args,(p,sh))):=x in(args,(prefix(levy f)(mark(reserve f)p),sh)).
Lemma altered_code:FMAP_MAP2 altered orig_table=shadow_table.
Proof.
unfold orig_table,shadow_table;rewrite FMAP_MAP2_FUPDATE_LIST,FMAP_MAP2_FEMPTY.
f_equal.
Qed.
Fixpoint front(p:prog 64):N:=match p with|Seq x y=>front x+N.of_nat(settle x)+front y|If _ x y=>N.max(front x)(front y) |Dec _ _ _ q|DecCall _ _ _ _ q|Call(Some(_,Some(_,(_,q))))_ _=>front q|_=>0 end.
Fixpoint plain(p:prog 64):bool:=match p with|Tick=>false|Seq x y|If _ x y=>plain x&&plain y|Dec _ _ _ q|DecCall _ _ _ _ q|Call(Some(_,Some(_,(_,q))))_ _=>plain q|While _ q=>plain q&& (front q<=?128) |_=>true end.
Lemma table_plain:List.forallb(fun f=>plain(fst(snd(snd f))) && (front(fst(snd(snd f)))<=?128))(functions sourceDeclarations)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque sourceDeclarations shadow_table.
Lemma lookup_marked name(vs:list(v 64))p ls sh:lookup_code orig_table name vs=Some(p,(ls,sh)) -> (plain p=true/\ front p<=128) /\ lookup_code shadow_table name vs=Some(prefix(levy name)(mark(reserve name)p),(ls,sh)).
Proof.
unfold lookup_code;rewrite<-altered_code,FLOOKUP_FMAP_MAP2.
destruct(FLOOKUP orig_table name)as[[args[q r]]|]eqn:L;[|discriminate].
cbn[altered OPTION_MAP];destruct(andb _ _)eqn:D;[|discriminate].
intros[= <- <- <-];split;[|reflexivity].
unfold orig_table in L;rewrite FLOOKUP_FUPDATE_LIST in L.
destruct(ALOOKUP _ _)as[v0|]eqn:A;[|discriminate].
injection L as ->;apply ALOOKUP_In in A;apply List.in_rev in A.
pose proof table_plain as H;rewrite List.forallb_forall in H;specialize(H _ A);rewrite Bool.andb_true_iff,N.leb_le in H;exact H.
Qed.
Local Opaque orig_table shadow_table.
Section Map.
Context {F:Type}.
Lemma stamp_decls ds(s t:state 64 F)c:evaluate_decls s ds=Some t ->evaluate_decls(set_code c s)(List.map stamp ds)=Some(set_code(FUPDATE_LIST c(functions(List.map stamp ds)))t).
Proof.
revert s c;induction ds as[|d ds IH];intros s c E.
- injection E as<-;reflexivity.
- destruct d;cbn[stamp List.map evaluate_decls functions]in E|-*;try rewrite eval_set_code;try exact(IH s c E).
all:try change(set_locals FEMPTY(set_code c s))with(set_code c(set_locals FEMPTY s));rewrite ?eval_set_code.
all:cbn[structs eshapes globals set_code]in*;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E.
all:try solve[match type of E with evaluate_decls ?u _=_=>exact(IH u c E)end].
cbn[name params body fun_decl_return];rewrite Heqb.
match type of E with evaluate_decls ?u _=_=>exact(IH u(c|+ (name f,(params f,(prefix(levy(name f))(mark(reserve(name f))(body f)),fun_decl_return f))))E)end.
Qed.
End Map.
End Qewz.
Module Qex0.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qao QeQ QaP Qay.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qewg Qewy QbM.
Local Open Scope fmap_scope.
Import Qewz.
Local Opaque orig_table shadow_table evaluate source_work.
Section Marked.
Context {F:Type}.
Definition painted(s:state 64 F)k:=set_clock k(set_code shadow_table s).
Definition advances n p(s:state 64 F):=forall r t k pad,plain p=true ->code s=orig_table ->evaluate(p,s)=(r,t) ->r<>Some panSem.Error ->r<>Some panSem.TimeOut ->400*clock s+pad+front p<=k ->exists l,400*clock t+pad<=l/\ evaluate(mark n p,painted s k)=(r,painted t l) /\ source_work bare(mark n p)(painted s k)=source_work YA p s.
Lemma painted_eval(s:state 64 F)k:eval(painted s k)=eval s.
Proof. unfold painted;rewrite eval_set_clock,eval_set_code;reflexivity. Qed.
Lemma bare_same n p:plain p=true ->bare(mark n p)=YA p.
Proof.
intros P;unfold bare;destruct p;try reflexivity;try discriminate P.
- destruct p1;try reflexivity;try discriminate P;destruct o as[[dst[[tag[v h]]|]]|];reflexivity.
- destruct o as[[dst[[tag[v h]]|]]|];reflexivity.
Qed.
Lemma paid_prefix n p(s:state 64 F)k:N.of_nat n<=k ->evaluate(prefix n p,painted s k)=evaluate(p,painted s(k-N.of_nat n)) /\ source_work bare(prefix n p)(painted s k)=source_work bare p(painted s(k-N.of_nat n)).
Proof.
revert k;induction n;intros k L;[rewrite N.sub_0_r;split;reflexivity|].
cbn[prefix].
assert(T:evaluate(Tick,painted s k)=(None,painted s(k-1))).
{ rewrite evaluate_eqn;cbn[evaluate_body];change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia));reflexivity. }
destruct(IHn(k-1)ltac:(lia))as[A B];replace(k-N.of_nat(Datatypes.S n))with(k-1-N.of_nat n)by lia.
split.
- rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,T;exact A.
- rewrite YaO;cbn[work_layer];rewrite T,<-YaO,B.
change(Yix 0(Yn4(Some 0)(source_work bare p(painted s(k-1-N.of_nat n))))=source_work bare p(painted s(k-1-N.of_nat n))).
destruct(source_work bare p _);reflexivity.
Qed.
End Marked.
End Qex0.
Module Qex1.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import QeQ QaP Qay.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qewg Qewy QbM.
Local Open Scope fmap_scope.
Import Qewz Qex0.
Local Opaque orig_table shadow_table evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma delay_run p(s:state 64 F)k a m j:evaluate(p,painted s k)=(a,painted m j) ->a<>Some panSem.Error ->a<>Some panSem.TimeOut ->exists h,j<=h/\ evaluate(delay p,painted s(k+1))=(a,painted m h) /\ source_work bare(delay p)(painted s(k+1))=source_work bare p(painted s k).
Proof.
intros E G N;induction p;try solve[match type of E with evaluate(?q,_)=_=>destruct(paid_prefix 1%nat q s(k+1)ltac:(cbn;lia))as[A W]end;change(N.of_nat 1)with 1 in A,W;replace(k+1-1)with k in A,W by lia;exists j;split;[lia|rewrite E in A;exact(conj A W)]].
- exists(j+1);split;[lia|split].
+exact(evaluate_add_clock_eq _ _ _ _ 1(conj E N)).
+rewrite !YaO;reflexivity.
- cbn[delay];rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*.
rewrite !YaO;cbn[work_layer];rewrite(painted_eval s k)in E;rewrite(painted_eval s(k+1)),(painted_eval s k).
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[exfalso;apply G;exact(eq_sym(f_equal(@fst _ _)E))].
destruct(negb _).
+destruct(IHp1 E)as(h&J&R&W);exists h;split;[exact J|split;[exact R|rewrite<-!YaO,W;reflexivity]].
+destruct(IHp2 E)as(h&J&R&W);exists h;split;[exact J|split;[exact R|rewrite<-!YaO,W;reflexivity]].
Qed.
Lemma late_run p(s:state 64 F)k a m j:evaluate(p,painted s k)=(a,painted m j) ->a<>Some panSem.Error ->a<>Some panSem.TimeOut ->exists h,j<=h/\ evaluate(later_tick p,painted s(k+1))=(a,painted m h) /\ source_work bare(later_tick p)(painted s(k+1))=source_work bare p(painted s k).
Proof.
intros E G N.
assert(D:evaluate(Seq Tick p,painted s(k+1))=(a,painted m j) /\ source_work bare(Seq Tick p)(painted s(k+1))=source_work bare p(painted s k)).
{ destruct(paid_prefix 1%nat p s(k+1)ltac:(cbn;lia))as[A W].
change(N.of_nat 1)with 1 in A,W;replace(k+1-1)with k in A,W by lia;rewrite E in A;exact(conj A W). }
destruct p;try solve[exists j;split;[lia|exact D]].
destruct p1;try solve[exists j;split;[lia|exact D]].
destruct p1_1;try solve[exists j;split;[lia|exact D]].
destruct p1_2;try solve[exists j;split;[lia|exact D]].
clear D;cbn[later_tick].
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite fix_clock_evaluate in E|-*.
rewrite !YaO;cbn[work_layer].
rewrite(evaluate_eqn(If e(Return e0)Skip) (painted s k))in E;cbn[evaluate_body]in E.
rewrite(evaluate_eqn(If e(Return e0)Skip) (painted s(k+1))),(evaluate_eqn(If e(Return e0)Skip) (painted s k));cbn[evaluate_body].
rewrite(painted_eval s k)in E;rewrite(painted_eval s(k+1)),(painted_eval s k).
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[exfalso;apply G;exact(eq_sym(f_equal(@fst _ _)E))].
destruct(negb _).
- destruct(evaluate(Return e0,painted s k))as[[v|]u]eqn:R.
+injection E as<- ->.
exists(j+1);split;[lia|].
change(evaluate(Return e0,painted s(k+1)))with(evaluate(Return e0,set_clock(clock(painted s k)+1)(painted s k))).
rewrite(evaluate_add_clock_eq _ _ _ _ 1(conj R N));split;reflexivity.
+rewrite evaluate_eqn in R;cbn[evaluate_body]in R;destruct(eval _ _);try discriminate;destruct(_<=?_);discriminate.
- rewrite(evaluate_eqn Skip(painted s k))in E|-*;rewrite(evaluate_eqn Skip(painted s(k+1)));cbn[evaluate_body]in E|-*.
assert(T:evaluate(Tick,painted s(k+1))=(None,painted s k)).
{ rewrite evaluate_eqn;cbn[evaluate_body];change(clock(painted s(k+1)))with(k+1);rewrite(proj2(N.eqb_neq(k+1)0)ltac:(lia));change((@None(result 64),painted s(k+1-1))=(None,painted s k));replace(k+1-1)with k by lia;reflexivity. }
exists j;split;[lia|split].
+rewrite evaluate_eqn;cbn[evaluate_body];now rewrite fix_clock_evaluate,T.
+rewrite T;destruct(work_layer bare(source_work bare)p2(painted s k));reflexivity.
Qed.
Lemma many_run n p(s:state 64 F)k a m j:evaluate(p,painted s k)=(a,painted m j) ->a<>Some panSem.Error ->a<>Some panSem.TimeOut ->exists h,j<=h/\ evaluate(late_many n p,painted s(k+N.of_nat n))=(a,painted m h) /\ source_work bare(late_many n p)(painted s(k+N.of_nat n))=source_work bare p(painted s k).
Proof.
intros E G N;induction n.
- change(N.of_nat O)with 0;rewrite N.add_0_r;exists j;split;[lia|exact(conj E eq_refl)].
- destruct IHn as[h[J[A W]]].
destruct(late_run _ _ _ _ _ _ A G N)as[u[U[B V]]].
replace(k+N.of_nat(Datatypes.S n))with(k+N.of_nat n+1)by lia.
exists u;split;[lia|split;[exact B|exact(eq_trans V W)]].
Qed.
Lemma sparse_run n p(s:state 64 F)k a m j:N.of_nat n<=k ->evaluate(p,painted s(k-N.of_nat n))=(a,painted m j) ->a<>Some panSem.Error ->a<>Some panSem.TimeOut ->exists h,j<=h/\ evaluate(sparse n p,painted s k)=(a,painted m h) /\ source_work bare(sparse n p)(painted s k)=source_work bare p(painted s(k-N.of_nat n)).
Proof.
intros K E G N;destruct n as[|n].
- change(N.of_nat O)with 0 in*;rewrite N.sub_0_r in*;exists j;split;[lia|exact(conj E eq_refl)].
- unfold sparse;destruct(short_go p).
+destruct(paid_prefix n(delay p)s k ltac:(lia))as[A W];rewrite A,W.
replace(k-N.of_nat n)with(k-N.of_nat(Datatypes.S n)+1)by lia;exact(delay_run _ _ _ _ _ _ E G N).
+pose proof(many_run(Datatypes.S n)_ _ _ _ _ _ E G N)as X.
replace(k-N.of_nat(Datatypes.S n)+N.of_nat(Datatypes.S n))with k in X by lia;exact X.
Qed.
End Marked.
End Qex1.
Module Qex2.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qao QeQ QaP Qay.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qewg Qewy QbM.
Local Open Scope fmap_scope.
Import Qex1 Qewz Qex0.
Local Opaque orig_table shadow_table bare YA evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma reserve_limit f:(reserve f<=5)%nat.
Proof. unfold reserve;repeat match goal with|-context[if ?b then _ else _]=>destruct b;[lia|]end;lia. Qed.
Lemma while_run n e p(s:state 64 F): (n<=5)%nat ->advances n p(dec_clock s) -> (forall m:state 64 F,clock m<clock s ->advances n(While e p)m) ->advances n(While e p)s.
Proof.
intros N P Q r t k pad Plain C E Good Nt L;pose proof Plain as Orig;cbn[plain]in Plain;apply Bool.andb_true_iff in Plain as[Plain Front];apply N.leb_le in Front;cbn[front]in L;pose proof(bare_same n(While e p)Orig)as H;cbn[mark]in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite fix_clock_evaluate in E|-*.
rewrite !YaO;cbn[work_layer];unfold Yam;rewrite H,painted_eval.
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[injection E as<- _;contradiction].
destruct(negb _);[|injection E as<- <-;exists k;split;[lia|split;reflexivity]].
destruct(clock s=?0)eqn:Z;[injection E as<- _;contradiction|apply N.eqb_neq in Z].
change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia));cbn[negb andb].
change(dec_clock(painted s k))with(painted(dec_clock s)(k-1)).
assert(I:N.of_nat(toll n p)<=5)by(unfold toll;repeat match goal with|-context[if ?b then _ else _]=>destruct b end;lia).
rewrite<-!YaO.
destruct(evaluate(p,dec_clock s))as[a m]eqn:B.
assert(D:clock(dec_clock s)=clock s-1)by reflexivity.
destruct(P a m(k-1-N.of_nat(toll n p))pad Plain C B ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction)ltac:(lia))as(j&J&R&T).
destruct(sparse_run(toll n p)(mark n p)(dec_clock s)(k-1)a m j ltac:(lia)R ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction))as(u&U&Ru&Wu).
rewrite Ru,Wu,T;clear R T;assert(Ju:400*clock m+pad<=u)by lia;clear J U;rename Ju into J;clear j;rename u into j;pose proof(evaluate_clock _ _ _ _ B).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ B)C)as CM.
destruct a as[[]|];cbn[Ykh];try solve[injection E as<- <-;exists j;split;[exact J|split;reflexivity]].
all:destruct(Q m ltac:(lia)r t j pad Orig CM E Good Nt ltac:(cbn[front];lia))as(l&V&Y&U);cbn[mark]in Y,U;exists l;split;[exact V|split;[exact Y|now rewrite U]].
Qed.
End Marked.
End Qex2.
Module Qex3.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qao QeQ QaP Qay.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qewg Qewy QbM.
Local Open Scope fmap_scope.
Import Qewz Qex0.
Local Opaque orig_table shadow_table bare YA evaluate source_work.
Section Marked.
Context {F:Type}.
Definition simple(p:prog 64):Prop:=match p with|Dec _ _ _ _|Seq _ _|If _ _ _|While _ _|Call _ _ _|DecCall _ _ _ _ _=>False|_=>True end.
Lemma simple_run n p(s:state 64 F):simple p ->advances n p s.
Proof.
intros A r t k pad P C E Good Nt L;exists k;assert(Mon:=evaluate_clock _ _ _ _ E);pose proof(bare_same n p P)as H.
destruct p;try contradiction;try discriminate P;cbn[mark]in H|-*;rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite ?painted_eval;try unfold sh_mem_load,sh_mem_store in E|-*;unfold painted;rewrite ?is_valid_value_set_clock,?is_valid_value_set_code,?lookup_kvar_set_clock,?lookup_kvar_set_code;cbn[painted set_clock set_code locals memory memaddrs sh_memaddrs be ffi clock globals eshapes structs];repeat match type of E with context[match ?v with _=>_ end]=>destruct v eqn:? end;injection E as<- <-.
all:try match goal with v:varkind|-_=>destruct v end.
all:split;[cbn[clock]in Mon|-*;lia|split;[reflexivity|rewrite !YaO;cbn[work_layer];rewrite H;reflexivity]].
Qed.
End Marked.
End Qex3.
Module Qex4.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qao QeQ QaP Qay.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qewg Qewy QbM.
Local Open Scope fmap_scope.
Import Qewz Qex0.
Local Opaque orig_table shadow_table bare YA evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma seq_run n p q(s:state 64 F):advances n p s ->(forall m,evaluate(p,s)=(None,m)->advances n q m) ->advances n(Seq p q)s.
Proof.
intros P Q r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.
apply Bool.andb_true_iff in Plain as[U V].
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite fix_clock_evaluate in E|-*.
rewrite !YaO;cbn[work_layer];rewrite H.
destruct(evaluate(p,s))as[a m]eqn:A.
destruct(P a m k(pad+N.of_nat(settle p)+front q)U C A ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction)ltac:(lia))as(j&J&B&D).
rewrite B;destruct a as[r0|].
- injection E as<- <-;exists j;split;[lia|split;[reflexivity|now rewrite<-!YaO,D]].
- destruct(paid_prefix(settle p) (mark n q)m j ltac:(lia))as[PE PW].
destruct(Q m eq_refl r t(j-N.of_nat(settle p))pad V(eq_trans(evaluate_code_invariant _ _ _ _ A)C)E Good Nt ltac:(lia))as(l&T&R&W).
rewrite PE;exists l;split;[exact T|split;[exact R|now rewrite<-!YaO,PW,D,W]].
Qed.
Lemma if_run n e p q(s:state 64 F):advances n p s ->advances n q s ->advances n(If e p q)s.
Proof.
intros P Q r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.
apply Bool.andb_true_iff in Plain as[U V].
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !YaO;cbn[work_layer];rewrite H,painted_eval.
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[injection E as<- _;contradiction].
destruct(negb _).
- destruct(P r t k pad U C E Good Nt ltac:(lia))as(l&T&R&W);exists l;split;[exact T|split;[exact R|now rewrite<-!YaO,W]].
- destruct(Q r t k pad V C E Good Nt ltac:(lia))as(l&T&R&W);exists l;split;[exact T|split;[exact R|now rewrite<-!YaO,W]].
Qed.
Lemma dec_run n x sh e p(s:state 64 F): (forall v,advances n p(set_locals(locals s|+ (x,v))s)) ->advances n(Dec x sh e p)s.
Proof.
intros P r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !YaO;cbn[work_layer];rewrite H,painted_eval.
destruct(eval s e)as[v|];[|injection E as<- _;contradiction].
destruct(bool_decide _);[|injection E as<- _;contradiction].
set(z:=set_locals(locals s|+ (x,v))s)in*.
destruct(evaluate(p,z))as[a m]eqn:A;injection E as<- <-.
destruct(P v a m k pad Plain C A Good Nt L)as(l&T&R&W);fold z in R,W.
change(set_locals(locals(painted s k) |+ (x,v))(painted s k))with(painted z k).
rewrite R;exists l;split;[exact T|split;[reflexivity|now rewrite<-!YaO,W]].
Qed.
End Marked.
End Qex4.
Module Qex5.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qao QeQ QaP Qay.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qewg Qewy QbM.
Local Open Scope fmap_scope.
Import Qewz Qex0 Qex2.
Local Opaque orig_table shadow_table bare YA evaluate source_work.
Section Marked.
Context {F:Type}.
Definition prior(s:state 64 F):=forall n p(m:state 64 F),(n<=5)%nat->clock m<clock s->advances n p m.
Lemma deccall_run n x shape0 f es q(s:state 64 F):prior s->(n<=5)%nat->advances n(DecCall x shape0 f es q)s.
Proof.
intros IH N r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !YaO;cbn[work_layer];unfold YgK;rewrite H,painted_eval.
rewrite C in E|-*;change(code(painted s k))with shadow_table.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- _;contradiction].
destruct(lookup_code orig_table f vs)as[[b[ls sh]]|]eqn:B;[|injection E as<- _;contradiction].
destruct(lookup_marked _ _ _ _ _ B)as[[Pl Bound]Look];rewrite Look.
destruct(clock s=?0)eqn:Z;[injection E as<- _;contradiction|apply N.eqb_neq in Z].
change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia)).
rewrite fix_clock_evaluate in E|-*.
set(z:=set_locals ls(dec_clock s))in*.
change(set_locals ls(dec_clock(painted s k)))with(painted z(k-1)).
destruct(evaluate(b,z))as[a m]eqn:Body.
assert(X:clock z=clock s-1)by reflexivity.
assert(Toll:N.of_nat(levy f)<=242)by(unfold levy;repeat match goal with|-context[if ?b then _ else _]=>destruct b;[lia|]end;lia).
destruct(paid_prefix(levy f)(mark(reserve f)b)z(k-1)ltac:(lia))as[PE PW].
rewrite PE,PW.
destruct(IH(reserve f)b z(reserve_limit f)ltac:(lia)a m(k-1-N.of_nat(levy f)) (pad+front q)Pl C Body ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction)ltac:(lia))as(j&J&R&T).
assert(J0:400*clock m+pad<=j)by lia.
rewrite R,T;pose proof(evaluate_clock _ _ _ _ Body)as M.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)as CM.
destruct a as[[]|];try solve[injection E as<- _;contradiction|injection E as<- <-;exists j;split;[exact J0|split;reflexivity]].
destruct(andb _ _)eqn:D;[|injection E as<- _;contradiction].
set(y:=set_var x v(set_locals(locals s)m))in*.
destruct(evaluate(q,y))as[a u]eqn:Y;injection E as<- <-.
destruct(IH n q y N ltac:(change(clock y)with(clock m);lia)a u j pad Plain CM Y Good Nt ltac:(change(clock y)with(clock m);lia))as(l&V&U&G).
change(set_var x v(set_locals(locals(painted s k))(painted m j)))with(painted y j).
rewrite U,G;exists l;split;[exact V|split;reflexivity].
Qed.
Definition mkind n(o:option(option(varkind*varname)*option(panLang.eid*(varname*prog 64)))):=match o with Some(dst,Some(tag,(x,h)))=>Some(dst,Some(tag,(x,mark n h)))|_=>o end.
Lemma call_run n kind f es(s:state 64 F):prior s->(n<=5)%nat->advances n(Call kind f es)s.
Proof.
intros IH N r t k pad Plain C E Good Nt L;pose proof(bare_same n _ Plain)as H.
assert(Ak:mark n(Call kind f es)=Call(mkind n kind)f es)by(destruct kind as[[dst[[tag[x h]]|]]|];reflexivity).
rewrite Ak in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !YaO;cbn[work_layer];unfold YgK;rewrite H,painted_eval.
rewrite C in E|-*;change(code(painted s k))with shadow_table.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- _;contradiction].
destruct(lookup_code orig_table f vs)as[[b[ls sh]]|]eqn:B;[|injection E as<- _;contradiction].
destruct(lookup_marked _ _ _ _ _ B)as[[Pl Bound]Look];rewrite Look.
destruct(clock s=?0)eqn:Z;[injection E as<- _;contradiction|apply N.eqb_neq in Z].
change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia)).
rewrite fix_clock_evaluate in E|-*.
set(z:=set_locals ls(dec_clock s))in*.
change(set_locals ls(dec_clock(painted s k)))with(painted z(k-1)).
destruct(evaluate(b,z))as[a m]eqn:Body.
assert(X:clock z=clock s-1)by reflexivity.
assert(Toll:N.of_nat(levy f)<=242)by(unfold levy;repeat match goal with|-context[if ?b then _ else _]=>destruct b;[lia|]end;lia).
destruct(paid_prefix(levy f)(mark(reserve f)b)z(k-1)ltac:(lia))as[PE PW].
rewrite PE,PW.
destruct(IH(reserve f)b z(reserve_limit f)ltac:(lia)a m(k-1-N.of_nat(levy f)) (pad+front(Call kind f es))Pl C Body ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction)ltac:(lia))as(j&J&R&T).
assert(J0:400*clock m+pad<=j)by lia.
rewrite R,T;pose proof(evaluate_clock _ _ _ _ Body)as M.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)as CM.
destruct a as[[]|];try solve[injection E as<- _;contradiction|injection E as<- <-;exists j;split;[exact J0|split;reflexivity]].
all:destruct kind as[[dst[[tag[x q]]|]]|];cbn[mkind]in*;try solve[injection E as<- <-;exists j;split;[exact J0|split;reflexivity]].
all:try match goal with|-context[negb ?b]=>destruct(negb b);[injection E as<- _;contradiction|]end.
all:try destruct dst as[[rk rt]|];try solve[injection E as<- <-;exists j;split;[exact J0|split;reflexivity]].
all:assert(Val:forall a b,is_valid_value(painted s k)a b=is_valid_value s a b)by(intros;unfold painted;rewrite is_valid_value_set_clock,is_valid_value_set_code;reflexivity).
all:rewrite !Val.
all:try solve[destruct(is_valid_value s rk rt v);[injection E as<- <-;exists j;destruct rk;split;try exact J0;split;reflexivity|injection E as<- _;contradiction]].
all:change(eshapes(painted s k))with(eshapes s);destruct(bool_decide(m0=tag));[|injection E as<- <-;exists j;split;[exact J0|split;reflexivity]].
all:destruct(FLOOKUP(eshapes s)m0);[|injection E as<- _;contradiction].
all:destruct(andb _ _);[|injection E as<- _;contradiction].
all:set(y:=set_var x v(set_locals(locals s)m))in*;destruct(IH n q y N ltac:(change(clock y)with(clock m);lia)r t j pad Plain CM E Good Nt ltac:(change(clock y)with(clock m);cbn[front]in J;lia))as(l&V&U&G);change(set_var x v(set_locals(locals(painted s k))(painted m j)))with(painted y j);rewrite U,G;exists l;split;[exact V|split;reflexivity].
Qed.
End Marked.
End Qex5.
Module Qex6.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qao QeQ QaP Qay.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qewy QbM.
Local Open Scope fmap_scope.
Import Qewz Qex0 Qex2 Qex3 Qex4 Qex5.
Local Opaque orig_table shadow_table bare YA evaluate source_work.
Section Marked.
Context {F:Type}.
Theorem marked_runs n p(s:state 64 F):(n<=5)%nat->advances n p s.
Proof.
assert(B:forall cap n p(s:state 64 F),clock s<N.of_nat cap ->(n<=5)%nat ->advances n p s).
{ induction cap as[|cap IH];[intros;lia|].
intros i q;induction q;intros x L N;try solve[apply simple_run;exact Logic.I].
all:assert(Sm:prior x)by(intros j b u NJ Lx;apply IH;lia).
- apply dec_run;intros;apply IHq;[exact L|exact N].
- apply seq_run;[apply IHq1;assumption|]. intros m E;apply IHq2;[pose proof(evaluate_clock _ _ _ _ E);lia|exact N].
- apply if_run;[apply IHq1|apply IHq2];assumption.
- apply while_run;[exact N|apply IHq;[change(clock(dec_clock x))with(clock x-1);lia|exact N]|].
intros;apply Sm;assumption.
- apply call_run;assumption.
- apply deccall_run;assumption. }
exact(B(Datatypes.S(N.to_nat(clock s)))n p s ltac:(lia)).
Qed.
End Marked.
End Qex6.
Module Qex7.
  Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import finite_map alist.
Import llist.
Import lprefix_lub.
Import string.
Import mlstring.
Import misc.
Import ffi.
Import asm.
Import panLang pan_globals.
Import panSem pan_commonProps panProps.
Open Scope N_scope.
Local Open Scope fmap_scope.
Open Scope hol_string_scope.
Import pan_globalsProof.
Import SourceOrder SourceFacts SourceAllocation SourceDeclarations SourceSemantics Parameters.
Import Ast HostMemory.
Import FrontendSimplify FrontendStructs FrontendGlobals.
Import Qa4G QG.
Local Opaque structured simplified guestAst sourceDeclarations.
Import Qa4H Qewg.
Import panProps.
Lemma nonfailure(s:panSem.state 64 HostMemory)k r t out:evaluate(entry_call,set_clock k s)=(r,t) ->YXZ r out ->semantics s(strlit "main") <>Fail.
Proof.
intros E O. assert(Nt:r<>Some panSem.TimeOut)by(intros ->;exact O).
unfold semantics;cbv zeta;destruct(classical_dec _)as[[j Bad]|Ok].
- change(Call None(strlit "main") [])with entry_call in Bad.
destruct(evaluate(entry_call,set_clock j s))as[a u]eqn:A.
assert(Na:a<>Some panSem.TimeOut)by(intros ->;exact Bad).
pose proof(evaluate_add_clock_eq _ _ _ _ j(conj E Nt))as Ej.
pose proof(evaluate_add_clock_eq _ _ _ _ k(conj A Na))as Ak.
change(set_clock(clock(set_clock k s)+j)(set_clock k s))with(set_clock(k+j)s)in Ej.
change(set_clock(clock(set_clock j s)+k)(set_clock j s))with(set_clock(j+k)s)in Ak.
rewrite N.add_comm,Ak in Ej;injection Ej as<- _.
destruct a as[[]|];exact(False_rect _ ltac:(first[exact Bad|exact O])).
- destruct(some _)as[b|]eqn:Chosen;[|discriminate].
apply targetProps.some_SOME in Chosen. destruct Chosen as(?&?&?&?&_&_&->);discriminate.
Qed.
Lemma early_context:decs_stcnames[]early=Some[].
Proof. vm_compute;reflexivity. Qed.
Lemma early_names:ALL_DISTINCT(MAP FST(functions early)).
Proof.
replace(MAP FST(functions early))with(MAP FST(functions structured));[exact YalA|].
vm_cast_no_check(eq_refl(MAP FST(functions structured))).
Qed.
Lemma early_size:SUM(MAP size_of_shape(dec_shapes early))=globalsWords.
Proof. vm_compute;reflexivity. Qed.
End Qex7.
Module Qex8.
  Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import finite_map alist.
Import llist.
Import lprefix_lub.
Import string.
Import mlstring.
Import misc.
Import ffi.
Import asm.
Import panLang pan_globals.
Import panSem pan_commonProps panProps.
Open Scope N_scope.
Local Open Scope fmap_scope.
Open Scope hol_string_scope.
Import pan_globalsProof.
Import SourceOrder SourceFacts SourceAllocation SourceDeclarations SourceSemantics Parameters.
Import Ast HostMemory.
Import FrontendSimplify FrontendStructs FrontendGlobals.
Import Qa4G QG.
Local Opaque structured simplified guestAst sourceDeclarations.
Import Qa4H Qewg.
Import panProps.
Import Qex7.
Theorem early_entry input s0 k r t:evaluate_decls(set_structs[] (sourceInitialState input))shadow=Some s0 ->evaluate(entry_call,set_clock k s0)=(r,t) ->r<>Some panSem.Error ->exists c0 ct,evaluate_decls(set_structs[] (sourceInitialState input))early=Some c0/\ evaluate(entry_call,set_clock k c0)=(r,ct) /\ clock ct=clock t/\ ffi ct=ffi t.
Proof.
intros D E good. unfold early.
set(initial:=set_structs[] (sourceInitialState input))in*.
assert(start_rel:pan_simpProof.state_rel initial initial(code initial)).
{ split; [unfold initial;reflexivity|]. split; [auto|].
intros f ps p sh lookup. change(FLOOKUP FEMPTY f=Some(ps,(p,sh)))in lookup;discriminate lookup. }
destruct(pan_simpProof.state_rel_evaluate_decls_aux shadow initial initial s0 start_rel D)as[c0[decls rel]].
destruct rel as[R[_ translated]]. exists c0,(set_code(code c0)t). split; [exact decls|].
split; [|split;reflexivity].
replace(set_clock k c0)with(set_code(code c0) (set_clock k s0))by(rewrite R at 2;destruct s0;reflexivity).
exact(pan_simpProof.compile_correct_aux entry_call(set_clock k s0)r t(code c0)E good translated).
Qed.
Definition shadow_run input out events cap:=exists s0 res t,evaluate_decls(set_structs[] (sourceInitialState input))shadow=Some s0/\ evaluate(entry_call,set_clock cap s0)=(res,t) /\ YXZ res out/\ events=io_events(ffi t).
Lemma early_identity:early=pan_structs.compile_top early.
Proof. vm_cast_no_check(eq_refl early). Qed.
Theorem local_globals_observe input mem ls k: (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->semantics_decls(sourceInitialState input) (strlit "main")early<>Fail ->Yal1 k(sourceInitialState input) (strlit "main")early=Yal1(SUC k) (Yal8 input mem ls) (strlit "main")later.
Proof.
intros memory_ok src. unfold later.
pose proof(source_globals_allocatable input)as alloc. unfold pan_to_wordProof.globals_allocatable in alloc.
rewrite source_structs_empty in alloc;cbn[THE]in alloc. rewrite source_globals_size in alloc.
destruct alloc as(_&disjoint&outside&fits).
apply(Yal7 k _ _ _ _(bytes_in_word*n2w globalsWords)%w(addresses(top_addr(sourceInitialState input))globalsWords)mem ls).
split; [exact early_names|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
split; [vm_compute;reflexivity|]. split; [vm_compute;intuition congruence|].
split; [now rewrite early_size|]. split; [now rewrite early_size|].
split; [exact disjoint|]. split; [exact memory_ok|]. split; [exact outside|].
split; [rewrite early_size,N.mul_comm;exact fits|]. split.
- rewrite early_identity;apply pan_structsProof.compile_top_no_names.
- exact src.
Qed.
Theorem local_globals_run input mem ls out events cap: (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->shadow_run input out events cap ->exists ctx s r t,decs_stcnames[]later=Some ctx/\ evaluate_decls(set_structs ctx(Yal8 input mem ls))later=Some s/\ evaluate(entry_call,set_clock(SUC cap)s)=(r,t) /\ YXZ r out/\ events=io_events(ffi t).
Proof.
intros M(s0&r&t&D0&E0&O&obs0).
destruct(early_entry input s0 cap r t D0 E0 ltac:(intros ->;exact O))as(c0&ct&D&E&Clk&Obs).
assert(obs:events=io_events(ffi ct))by now rewrite Obs.
assert(Nf:semantics_decls(sourceInitialState input)(strlit "main")early<>Fail).
{ unfold semantics_decls;rewrite early_context,D. exact(nonfailure _ _ _ _ _ E O). }
pose proof(local_globals_observe input mem ls cap M Nf)as walk.
assert(priced:Yal1 cap(sourceInitialState input) (strlit "main")early=Some(r,events)).
{ unfold Yal1;rewrite early_context,D. unfold Yal0;change(TailCall(strlit "main") [])with entry_call. now rewrite E,obs. }
rewrite walk in priced. destruct(YalC _ _ _ _ _ _ priced)as(ctx&s&u&C&A&R&same).
exists ctx,s,r,u;repeat split;try assumption;symmetry;exact same.
Qed.
End Qex8.
Module Qex9.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import QeQ QaP.
Open Scope N_scope.
Import ZArith.
Import Qewx Qewy QMo.
Local Opaque evaluate.
Lemma loop_consumes_break {F} g p(s t:state 64 F):evaluate(While g p,s)<>(Some panSem.Break,t).
Proof.
remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|]in E;try discriminate E;destruct(negb _)in E;[|discriminate E].
destruct(clock s=?0)%N eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B;[destruct r|];try discriminate E;pose proof(evaluate_clock _ _ _ _ B)as Cl;cbn[clock dec_clock set_clock]in Cl;exact(IH(clock u)ltac:(lia)u eq_refl E).
Qed.
Lemma no_brk {F} p:straight p=true ->forall(st u:state 64 F),evaluate(p,st)<>(Some panSem.Break,u).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[straight];intros C st u E;try discriminate C.
all:try exact(loop_consumes_break _ _ _ _ E).
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with|context[match ?x with _=>_ end]=>destruct x end;discriminate E].
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r t]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[r|]t]eqn:R;[injection E as ->_;exact(IH _ A _ _ R)|exact(IH _ B _ _ E)].
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(IH _ A _ _ E)|exact(IH _ B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];destruct o as[[dst[[tag[var h]]|]]|];try discriminate E;repeat match type of E with|context[if ?test then _ else _]=>destruct test|context[match FLOOKUP ?m ?v with _=>_ end]=>destruct(FLOOKUP m v) |context[match dst with _=>_ end]=>destruct dst as[[? ?]|]end;try discriminate E.
all:try exact(IH h C _ _ E).
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E];destruct(evaluate(p,_))as[r last]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- unfold sh_mem_load in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- unfold sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Lemma no_cont {F} b allow p:safe b allow p=true ->forall(st u:state 64 F),evaluate(p,st)<>(Some panSem.Continue,u).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[safe];intros C st u E;try discriminate C;try solve[exact(YaIM _ _ _ _ E)].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with|context[match ?x with _=>_ end]=>destruct x end;discriminate E].
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r t]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[r|]t]eqn:R;[injection E as ->_;exact(IH _ A _ _ R)|exact(IH _ B _ _ E)].
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(IH _ A _ _ E)|exact(IH _ B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];destruct o as[[dst[[tag[var h]]|]]|];try discriminate E;repeat match type of E with|context[if ?test then _ else _]=>destruct test|context[match FLOOKUP ?m ?v with _=>_ end]=>destruct(FLOOKUP m v) |context[match dst with _=>_ end]=>destruct dst as[[? ?]|]end;try discriminate E.
all:try exact(IH h C _ _ E).
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E];destruct(evaluate(p,_))as[r last]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- unfold sh_mem_load in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- unfold sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Local Opaque shadow_table a5 bare evaluate.
Local Open Scope Z_scope.
Definition second {F} (e:exp 64)(q:prog 64)(st:state 64 F):Z:=match e with|Cmp _(Var Local x)_=>if(bool_decide(e=guard x) &&doubles x q)then if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 0))))then 3*award 9 q else if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 1))))then 2*award 9 q else if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 2))))then award 9 q else 0 else 0|_=>0 end.
Lemma second_nonnegative {F} e q(st:state 64 F):0<=second e q st.
Proof.
unfold second,award;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;lia.
Qed.
Fixpoint bonus {F} (p:prog 64)(st:state 64 F):Z:=match p with|Seq x _=>bonus x st|While e q=>match eval st e with Some(Val(Word w))=>if negb(bool_decide(w=n2w 0))then award 9 q+second e q st else 0|_=>0 end|_=>0 end.
Lemma positive {F} p(st:state 64 F):0<=bonus p st.
Proof.
induction p;cbn[bonus];try lia;pose proof(second_nonnegative e p st);unfold award in*;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;lia.
Qed.
Lemma hit_guard x e g:hits x e g=true ->e=panLang.Const(n2w 0) /\ g=guard x.
Proof.
unfold hits;destruct e;try discriminate;destruct g;try discriminate;repeat match goal with|-context[match ?v with _=>_ end]=>destruct v;try discriminate end;rewrite !Bool.andb_true_iff;intros[[A B]C];apply bool_decide_spec in A,B,C;unfold guard;split;congruence.
Qed.
Lemma after_zero {F} x e p(st:state 64 F)v:eval st e=Some v ->credit 9 x e p<=bonus p(set_locals(locals st|+ (x,v))st).
Proof.
intro E;destruct p;try exact(positive _ _).
destruct p1;try exact(positive _ _).
unfold credit;destruct(hits _ _ _)eqn:B;[|exact(positive _ _)].
apply hit_guard in B as[-> ->].
cbn[eval]in E;injection E as<-.
cbn[bonus guard eval locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x));[|congruence].
change(award 9 p1+ (if doubles x p1 then 3*award 9 p1 else 0) <=award 9 p1+second(guard x)p1(set_locals(locals st|+ (x,Val(Word(n2w 0))))st)).
cbn[second guard locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x));[|congruence].
unfold guard;repeat match goal with|-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end;destruct(doubles x p1);apply Z.le_refl.
Qed.
Lemma plain_cost p:plain p=true ->snd(fst(flows 9 a5 p))=base p.
Proof.
induction p;cbn[plain];intro H;try discriminate;cbn[flows base fst snd].
- rewrite IHp by assumption. assert(credit 9 m e p=0)by(destruct p;try reflexivity;destruct p1;try reflexivity;discriminate).
lia.
- lia.
- apply Bool.andb_true_iff in H as[A B];rewrite IHp1,IHp2 by assumption;lia.
Qed.
Lemma plain_result {F} p(st u:state 64 F)r:plain p=true ->evaluate(p,st)=(r,u) ->r=None \/r=Some panSem.Error.
Proof.
revert st u r;induction p;intros st u z H E;try discriminate H;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[destruct(bool_decide _)|];try(injection E as<- _;auto).
destruct(evaluate(p,_))as[r t]eqn:R;injection E as<- _;eapply IHp;eassumption.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as<- _;auto.
- apply Bool.andb_true_iff in H as[A B].
destruct(evaluate(p1,st))as[[w|]t]eqn:R;[injection E as<- _;eapply IHp1|eapply IHp2];eassumption.
Qed.
Lemma second_paid {F} e p(st t:state 64 F):evaluate(p,dec_clock st)=(None,t) ->second e p st<=bonus(While e p)t.
Proof.
intro E;unfold second.
destruct e;try apply positive;destruct e1;try apply positive;destruct v;try apply positive.
destruct(_&&_)%bool eqn:B;[|apply positive].
apply Bool.andb_true_iff in B as[D W];apply bool_decide_spec in D.
pose proof W as W0;unfold doubles in W.
destruct(walk m p false)as[[]|]eqn:J;try discriminate W.
rewrite D.
destruct(bool_decide(FLOOKUP(locals st)m=Some(Val(Word(n2w 0)))))eqn:A0.
{ apply bool_decide_spec in A0.
pose proof(advance 0%N ltac:(auto)_ _(dec_clock st)t _ _ J A0 E)as T.
unfold at_bit in T;cbn[bonus guard eval];rewrite T.
change(3*award 9 p<=award 9 p+second(guard m)p t).
cbn[second guard];rewrite T,W0.
repeat match goal with|-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end.
assert(0<=award 9 p)by(unfold award;destruct(plain p);lia).
cbn[andb];repeat match goal with|-context[bool_decide ?d]=>destruct(bool_decide d)end;lia. }
destruct(bool_decide(FLOOKUP(locals st)m=Some(Val(Word(n2w 1)))))eqn:A1.
{ apply bool_decide_spec in A1.
pose proof(advance 1%N ltac:(auto)_ _(dec_clock st)t _ _ J A1 E)as T.
unfold at_bit in T;cbn[bonus guard eval];rewrite T.
change(2*award 9 p<=award 9 p+second(guard m)p t).
cbn[second guard];rewrite T,W0.
repeat match goal with|-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end.
assert(0<=award 9 p)by(unfold award;destruct(plain p);lia).
cbn[andb];repeat match goal with|-context[bool_decide ?d]=>destruct(bool_decide d)end;lia. }
destruct(bool_decide(FLOOKUP(locals st)m=Some(Val(Word(n2w 2)))))eqn:A2.
{ apply bool_decide_spec in A2.
pose proof(advance 2%N ltac:(auto)_ _(dec_clock st)t _ _ J A2 E)as T.
unfold at_bit in T;cbn[bonus guard eval];rewrite T.
change(award 9 p<=award 9 p+second(guard m)p t).
cbn[second guard];rewrite T,W0.
repeat match goal with|-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end.
assert(0<=award 9 p)by(unfold award;destruct(plain p);lia).
cbn[andb];repeat match goal with|-context[bool_decide ?d]=>destruct(bool_decide d)end;lia. }
- apply positive.
Qed.
Lemma second_zero {F} e p(st:state 64 F):award 9 p=0 ->second e p st=0.
Proof. unfold second;intro A;rewrite A;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;lia. Qed.
End Qex9.
Module QexA.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import QeQ QaP Qay.
Open Scope N_scope.
Import ZArith.
Import Qewy.
Local Opaque evaluate.
Import Qex9.
Section Simulation.
Variable defs:list(funname*(list(varname*shape)*(prog 64*shape))).
Hypothesis OK:List.forallb(ok 9 a5)defs=true.
Variable charge:prog 64->N.
Hypothesis Above:forall p,bare p<=charge p.
Context {F:Type}.
Definition paid(p:prog 64) (st:state 64 F) (k:N) (out:option(result 64)*state 64 F) :=fst out<>Some panSem.TimeOut ->fst out<>Some panSem.Error ->let balance:=(Z.of_N k+9*Z.of_N(clock(snd out))-9*Z.of_N(clock st)-bonus p st)%Z in(fst(fst(flows 9 a5 p))<=balance)%Z/\ (fst out=None -> (snd(fst(flows 9 a5 p))<=balance)%Z) /\ (forall v,fst out=Some(panSem.Return v) -> (snd(flows 9 a5 p)<=balance)%Z).
Definition priced_run(f:@subrun F)p:=forall st k,valid p=true ->code st=env defs ->f p st=Some k ->paid p st k(evaluate(p,st)).
Lemma tick_exit p(st u:state 64 F)r:is_t p=true ->evaluate(p,st)=(Some r,u) ->r=panSem.TimeOut \/r=panSem.Error.
Proof. intros T E;destruct p;try discriminate T;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;first[left;congruence|right;congruence]. Qed.
Ltac cash:=repeat multimatch goal with H:paid ?p ?s _ _|- _=>match goal with _: (0<=bonus p s)%Z|- _=>fail 1|_=>pose proof(positive p s)end end;unfold paid in*;cbn[bonus fst snd flows clock set_locals dec_clock set_clock empty_locals set_var upd_locals set_global set_globals set_kvar]in*;let Nt:=fresh in let Ne:=fresh in intros Nt Ne;try solve[exfalso;apply Nt;reflexivity|exfalso;apply Ne;reflexivity];repeat match goal with H:?r<>Some panSem.TimeOut ->_|- _=>specialize(H ltac:(congruence)ltac:(congruence))end;repeat match goal with H:_/\ _|-_=>destruct H end;try match goal with|-context[if is_t ?q then _ else _]=>let T:=fresh in destruct(is_t q)eqn:T; [try solve[match goal with H:evaluate(q,?s)=(Some ?r,?u)|-_=>destruct(tick_exit _ _ _ _ T H);congruence end]|]end;try match goal with B:straight _=_|-_=>rewrite B in*end; (split;[|split;[let D:=fresh in intro D;try discriminate D|let v:=fresh in let D:=fresh in intros v D;try discriminate D]]);repeat match goal with H:forall v,?r=Some(panSem.Return v) ->_|- _=>first[specialize(H _ eq_refl)|specialize(H _ ltac:(eassumption))|clear H]end;repeat match goal with H:?r=None ->_|- _=>first[specialize(H eq_refl)|specialize(H ltac:(assumption))|clear H]end;try match goal with|-context[if straight ?q then _ else _]=>destruct(straight q)end;first[lia|exfalso;match goal with H:fst(evaluate(?q,?s))=_|-_=>rewrite evaluate_eqn in H;cbn[evaluate_body]in H;try unfold sh_mem_load,sh_mem_store in H;repeat match type of H with context[match ?x with _=>_ end]=>destruct x in H end;discriminate H end].
Lemma priced_layer lower: (forall p,priced_run lower p) ->forall p,priced_run(work_layer charge lower)p.
Proof.
intros low p;induction p;intros st k V M W;lazymatch type of W with work_layer _ _ ?q _=_=>pose proof(Above q)as AB end.
all:try discriminate V.
all:try solve[lazymatch type of W with work_layer _ _ ?q _=_=>pose proof(YGj q 0 eq_refl st)end;cbn[work_layer]in W;injection W as<-;cash].
all:pose proof V as Whole.
all:unfold valid in V;cbn[safe]in V;try apply Bool.andb_true_iff in V as[V1 V2].
all:rewrite evaluate_eqn;cbn[evaluate_body];rewrite ?fix_clock_evaluate;cbn[work_layer]in W.
- destruct(eval st e)as[v|]eqn:Ex; [destruct(bool_decide _)|];try(try injection W as<-;cash).
destruct(work_layer charge lower p _)as[n|]eqn:A; [|discriminate W].
pose proof(after_zero m _ p _ _ Ex)as Bonus;pose proof(IHp(set_locals(locals st|+ (m,v))st)_ V M A)as C. destruct(evaluate(p,_));injection W as<-.
cash.
- destruct(work_layer charge lower p1 st)as[n|]eqn:A;destruct(evaluate(p1,st))as[[r|]t]eqn:E;try discriminate W;pose proof(IHp1 _ _ V1 M A)as C;rewrite E in C;cbn[snd]in*.
+injection W as<-;cash.
+destruct(work_layer charge lower p2 t)as[more|]eqn:B; [|discriminate].
pose proof(IHp2 _ _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B);injection W as<-;cash.
- destruct(eval st e)as[[[w]|vals|name vals]|];try(try injection W as<-;cash).
destruct(negb _);match type of W with context[work_layer _ _ ?q ?t] =>destruct(work_layer charge lower q t)eqn:A; [|discriminate W];match goal with IH:priced_run _ q|- _=>pose proof(IH _ _ ltac:(assumption)M A)end end;injection W as<-;cash.
- apply Z.leb_le in V1. unfold Yam in W;unfold paid;cbn[bonus]. destruct(eval st e)as[[[w]|vals|name vals]|];try(try injection W as<-;cash).
destruct(negb(bool_decide _)); [|try injection W as<-;cash].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;cash|].
cbn[negb andb]in W. rewrite ?fix_clock_evaluate.
destruct(work_layer charge lower p(dec_clock st))as[n|]eqn:A;destruct(evaluate(p,dec_clock st))as[r t]eqn:E;try discriminate W.
pose proof(IHp(dec_clock st)_ V2 M A)as C. rewrite E in C.
assert(No:r<>Some panSem.Continue)by(intro D;subst r;exact(no_cont _ _ _ V2 _ _ E)).
assert(Active:award 9 p=0%Z \/ (r=None/\ (award 9 p<=snd(fst(flows 9 a5 p))-9)%Z) \/r=Some panSem.Error).
{ unfold award;destruct(plain p)eqn:H;[|auto].
rewrite(plain_cost _ H);destruct(plain_result _ _ _ _ H E)as[-> | ->];auto.
destruct(Z_le_gt_dec(base p)9);[left;lia|right;left;split;[reflexivity|lia]]. }
destruct(straight p)eqn:Br;[pose proof(no_brk _ Br(dec_clock st)t)as NB|].
all:destruct r as[[]|];try solve[exfalso;apply No;reflexivity|exfalso;apply NB;exact E];cbn[Ykh]in W;try solve[injection W as<-;assert(award 9 p=0%Z)by(intuition congruence);pose proof(second_zero e p st ltac:(assumption));cash];try solve[injection W as<-;cash].
all:destruct Active as[Haward|[[_ Haward]|Bad]];try discriminate Bad.
all:first[pose proof(second_zero e p st Haward)|pose proof(second_paid e p st t E)].
all:destruct(lower(While e p)t)as[more|]eqn:B; [|discriminate W];pose proof(low(While e p)t _ Whole(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B);injection W as<-;cash.
- rename V into V2. unfold YgK in W.
destruct(OPT_MMAP _ _)as[vs|]; [|try injection W as<-;destruct o as[[dest[[tag[var h]]|]]|];cash].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L; [|try injection W as<-;destruct o as[[dest[[tag[var h]]|]]|];cash].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;destruct o as[[dest[[tag[var h]]|]]|];cash|].
rewrite ?fix_clock_evaluate.
set(entry:=set_locals ls(dec_clock st))in*.
destruct(lower body entry)as[n|]eqn:A; [|destruct(evaluate(body,entry));discriminate W].
destruct(rate_callee defs OK _ _ _ _ _ _ M L)as[valid credit]. unfold surplus in credit.
pose proof(low _ entry _ valid M A)as C.
destruct(evaluate(body,entry))as[r t]eqn:E. subst entry.
destruct r as[[]|];destruct o as[[dest[[tag[var h]]|]]|];cbn beta iota in W,V2;try solve[injection W as<-;cash].
all:repeat match goal with| |- context[if ?test then _ else _] =>destruct test|dest:option(varkind*_) |- _=>destruct dest as[[? ?]|] | |- context[FLOOKUP ?m ?v] =>destruct(FLOOKUP m v)end;try match goal with|- context[set_kvar ?vk _ _ _] =>destruct vk end;try solve[injection W as<-;cash].
all:match goal with|- context[evaluate(?h,?u)] =>destruct(lower h u)as[more|]eqn:B; [|discriminate W];pose proof(low h u _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as D end;injection W as<-;cash.
- rename V into V2. unfold YgK in W.
destruct(OPT_MMAP _ _)as[vs|]; [|try injection W as<-;cash].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L; [|try injection W as<-;cash].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;cash|].
rewrite ?fix_clock_evaluate.
set(entry:=set_locals ls(dec_clock st))in*.
destruct(lower body entry)as[n|]eqn:A; [|destruct(evaluate(body,entry));discriminate W].
destruct(rate_callee defs OK _ _ _ _ _ _ M L)as[valid credit]. unfold surplus in credit.
pose proof(low _ entry _ valid M A)as C.
destruct(evaluate(body,entry))as[r t]eqn:E. subst entry.
destruct r as[[]|];cbn beta iota in W;try solve[injection W as<-;cash].
destruct(andb _ _); [|injection W as<-;cash].
match type of W with context[lower ?q ?u] =>destruct(lower q u)as[more|]eqn:B; [|discriminate W];pose proof(low q u _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as D;destruct(evaluate(q,u))end.
injection W as<-;cash.
- injection W as<-;destruct(clock st=? 0);cash.
Qed.
Theorem priced_work_clock p(s:state 64 F)k:valid p=true ->code s=env defs ->source_work charge p s=Some k ->paid p s k(evaluate(p,s)).
Proof.
assert(H:forall d p,priced_run(Ybq charge d)p).
{ induction d;apply priced_layer;[intros q st n V M bad;discriminate bad|exact IHd]. }
apply H.
Qed.
End Simulation.
End QexA.
Module QexB.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import QeQ QaP.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import Qewy Qewg.
Lemma allowance_ok:List.forallb(ok 9 a5)(functions shadow)=true/\ fst(a5(strlit "main"))= (-1)%Z.
Proof. vm_compute;split;reflexivity. Qed.
Import SourceDeclarations.
Lemma unmarked_ok:List.forallb(ok 9 a5)(functions sourceDeclarations)=true.
Proof. vm_compute;reflexivity. Qed.
End QexB.
Module QexC.
Import Base.
Import panSem panProps.
Import targetSem.
Import ffi.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import GasLimit.
Import Submission.
Import Qa3g Qj3 Qay Qao QG QmN.
Open Scope N_scope.
Import ZArith.
Import QdOE Qfl QdOm QdOn.
Import SourceOrder SourceDeclarations.
Import finite_map.
Import Qewg Qewz Qex0 Qex6 Qex8 Qewy QexA QexB.
Local Opaque sourceDeclarations shadow a5 panSem.evaluate.
Lemma marked_floor:fst(fst(flows 9 a5 entry_call))=(-9)%Z.
Proof. unfold entry_call;cbn[flows fst snd];rewrite(proj2 allowance_ok);reflexivity. Qed.
Definition budget_ticks(n:N):=(n+15)/9.
Lemma dominates p:bare p<=YA p.
Proof. unfold bare;destruct p;try lia;destruct p1;lia. Qed.
Theorem work_clock input out budget:Yajn input out budget ->Ykmy input out(budget_ticks budget).
Proof.
intros bounded ctxt s0 k res t D I E O.
destruct(Yaz YA entry_call(set_clock k s0))as[n W].
pose proof(bounded _ _ _ _ _ _ D I E O W)as Price.
rewrite guest_ast_structs_empty in D;injection D as<-.
rewrite<-source_declarations_evaluation in I.
assert(M:panSem.code(set_clock k s0)=orig_table)by exact(evaluate_decls_functions _ _ s0 I).
pose proof(QexA.priced_work_clock _ unmarked_ok YA dominates entry_call(set_clock k s0)n eq_refl M W)as Paid.
rewrite E in Paid;unfold QexA.paid in Paid;destruct(Paid ltac:(cbn[fst];intros ->;exact O)ltac:(cbn[fst];intros ->;exact O))as[P _];rewrite marked_floor in P.
cbn[Qex9.bonus entry_call snd clock set_clock]in P;unfold budget_ticks;lia.
Qed.
Theorem Ymwn input out events budget:sourceBehaviour input=Terminate out events ->Yajn input out budget ->shadow_run input out events(budget_ticks budget).
Proof.
intros src bounded;destruct(Ya1p _ _ _ src)as(c&s&k&r&t&S&D&_&E&O&Obs).
destruct(Yaz YA entry_call(panSem.set_clock k s))as[n W].
pose proof(bounded _ _ _ _ _ _ S D E O W)as Price.
rewrite guest_ast_structs_empty in S;injection S as<-.
rewrite<-source_declarations_evaluation in D.
assert(M:panSem.code(panSem.set_clock k s)=orig_table)by exact(evaluate_decls_functions _ _ s D).
assert(ok:r<>Some panSem.TimeOut)by(intros ->;exact O).
destruct(marked_runs 0%nat entry_call(panSem.set_clock k s)ltac:(lia)r t(400*k)0 eq_refl M E ltac:(intros ->;exact O)ok ltac:(change(400*k+0+0<=400*k);lia))as(l&_&R&G).
rewrite W in G.
set(u:=panSem.set_code shadow_table s).
change(panSem.evaluate(entry_call,panSem.set_clock(400*k)u)=(r,painted t l))in R.
change(source_work bare entry_call(panSem.set_clock(400*k)u)=Some n)in G.
pose proof(QexA.priced_work_clock _(proj1 allowance_ok)bare(fun _=>N.le_refl _)entry_call(panSem.set_clock(400*k)u)n eq_refl eq_refl G)as Paid.
rewrite R in Paid;unfold QexA.paid in Paid;specialize(Paid ok ltac:(cbn[fst];intros ->;exact O));destruct Paid as[P _];rewrite marked_floor in P.
set(b:=budget_ticks budget).
assert(B:400*k<=b+l)by(cbn[Qex9.bonus entry_call snd painted panSem.clock panSem.set_code panSem.set_clock]in P;unfold b,budget_ticks;lia).
set(used:=400*k-l).
assert(Min:panSem.evaluate(entry_call,panSem.set_clock used u)=(r,panSem.set_clock 0(painted t l))).
{ change(panSem.set_clock used u)with(panSem.set_clock(panSem.clock(panSem.set_clock(400*k)u)-panSem.clock(painted t l))(panSem.set_clock(400*k)u)).
apply evaluate_clock_sub;split;[rewrite R;reflexivity|exact ok]. }
pose proof(evaluate_add_clock_eq _ _ _ _(b-used)(conj Min ok))as Raised.
cbn[panSem.clock panSem.set_clock]in Raised;replace(used+(b-used))with b in Raised by(unfold used;lia).
exists u,r,(painted t(b-used));split;[|split;[exact Raised|split;[exact O|exact Obs]]].
unfold u,shadow_table;exact(stamp_decls _ _ _ FEMPTY D).
Qed.
End QexC.
Module QexD.
  Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import finite_map alist.
Import llist.
Import lprefix_lub.
Import string.
Import mlstring.
Import misc.
Import ffi.
Import asm.
Import panLang pan_globals.
Import panSem pan_commonProps panProps.
Open Scope N_scope.
Local Open Scope fmap_scope.
Open Scope hol_string_scope.
Import pan_globalsProof.
Import SourceOrder SourceFacts SourceAllocation SourceDeclarations SourceSemantics.
Import Ast HostMemory.
Import FrontendSimplify FrontendStructs FrontendGlobals.
Import Qa4G.
Import pair.
Import pan_to_crep crepLang.
Import crepSem.
Import pan_to_crepProof.
Import semanticsProps.
Import FrontendCrep.
Import Qa4H Qa4I.
Local Opaque FrontendGlobals.globals FrontendCrep.crep structured.
Import Qewg Qex7 Qex8 Qewv.
Lemma Ymwo:Qewg.down=pan_to_crep.compile_to_crep later.
Proof. vm_cast_no_check(eq_refl Qewg.down). Qed.
Lemma Ymwp:size_of_eids later<dimword 64.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Qewg.down early.
Theorem Ymwq input mem out events cap: (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->shadow_run input out events cap ->exists res u,crepSem.evaluate(crepLang.Call None(strlit "main") [],crepSem.set_clock(SUC cap) (Ymwe input mem))=(res,u) /\ YalE res out/\ events=io_events(crepSem.ffi u).
Proof.
intros M price. destruct(local_globals_run input mem FEMPTY out events cap M price)as(ctx&st&r&final&C&D&E&O&obs).
destruct(YalG(SUC cap) (Yal8 input mem FEMPTY) (Ymwe input mem)later(strlit "main")ctx st r final out)as(res&u&run&out_ok&clocks&fs).
- unfold state_rel;repeat split;reflexivity.
- apply pan_globalsProof.ALL_DISTINCT_compile_top,early_names.
- reflexivity.
- unfold Ymwe;cbn[code set_code];rewrite Ymwo;reflexivity.
- reflexivity.
- reflexivity.
- apply pan_globalsProof.compile_top_localised.
- apply pan_globalsProof.compile_top_only_functions_or_exns.
- exact Ymwp.
- exact C.
- exact D.
- exact E.
- exact O.
- exists res,u;split; [exact run|]. split; [exact out_ok|now rewrite<-fs].
Qed.
End QexD.
Module QexE.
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
Import QaP QeQ Qay QbM QT QN Qds QrN QA0 QBr QdJJ Qjc QoT Q7t Qa8 Qbx QdJL QbY QJ Qhj Qcn Qfl QdJM Qwh QdZf QdPp QdKK Qpk QwD.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi source_work.
  Import Qaw Qcy Qb6 QcR QdZq QdZs QdZt QdZu QdaP QdaQ QdaU QdaT Qac QYx QkC QY QdsT.
  Import Qdsh Qdsn.
  Definition Ymwr:list(mlstring*N):=(strlit "build_mpt_indexed",Ylf6)::trie_tops++trie_layers.
Definition Ymws:=(strlit "compute_requests_hash",QdZp.requests_hash_price)::(strlit "encode_execution_requests",requests_cost)::(strlit "encode_withdrawal_rlp",withdrawal_cost)::Ymwr.
Lemma Ymwt:YYE Ymws.
Proof.
refine(YL3 _ _ _ _ _ _ _ QdJM.requests_decl(Ya8 _ _ _ Ye5)).
2:{ intros input ctxt s0 k _;apply Ydr;exact(QdZp.requests_hash_work _). }
refine(YL3 _ _ _ _ _ _ _ requests_known(Ya8 _ _ _ Ye5)).
2:{ intros input ctxt s0 k _;apply Ydr;exact(Ykaf _ _ _ _(Ykal _)requests_checked). }
refine(YL3 _ _ _ _ _ _ _ Ykuv(Ya8 _ _ _ Ye5)).
2:{ intros input ctxt s0 k _;apply Ydr;exact(Ykuu _). }
exact(YL3 _ _ _ _ _ _ trie_env_covered trie_decl Ylf8).
Qed.
Definition Ymwu:=Qdsa.enc_table|+ (strlit "block_rlp_length",Qdsg.length_price).
Lemma Ymwv F:@Ydq F(YaI Ymwu).
Proof.
refine(YlX _ _ _ _ _ _(Qdsa.YleI F)_(Qdsg.YleX F)).
vm_compute;reflexivity.
Qed.
Definition Ymww f:=if bool_decide(f=strlit "block_rlp_length")then YaI Ymwu f else if bool_decide(f=strlit "compute_requests_hash")then Some req_limit else over Ymws f.
Definition Ymwx:=Eval vm_compute in match normal_quote_using YlDa Ymww(Yh guestFn_payload_header)with Some k=>k|None=>0 end.
Print Ymwx.
Lemma Ymwy:normal_quote_using YlDa Ymww(Yh guestFn_payload_header)=Some Ymwx.
Proof. vm_compute;reflexivity. Qed.
Theorem Ymwz:phase_ok Header Ymwx.
Proof.
refine(Ya8 _ _ _(Yab _ _(Yab _ _ Ye5 Ycn)Ymwt)).
intros input ctxt s0 k((D&Facts)&Env).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(Un&P).
set(body0:=Yh guestFn_payload_header).
intros start out fin cost AtH Mh.
assert(Prices:Yhi body0 start Ymww).
{ intros f ps p sh n Decl;unfold Ymww;destruct(bool_decide(f=strlit "block_rlp_length"))eqn:Len.
{ intros Fee;apply Ydr;exact(Ymwv _ _ _ _ _ _ Decl Fee). }
destruct(bool_decide(f=strlit "compute_requests_hash"))eqn:Test.
- apply bool_decide_spec in Test;rewrite Test in Decl;intros[= <-].
rewrite QdJM.requests_decl in Decl;injection Decl as _<- _.
intros en r t j Path Me.
destruct(Y7v _ _ _ no_hash _ _ YlF8 start en _(proj1 Mh)Path hash_marked)as(v&V&Tail).
pose proof(cut_path_reaches _ _ _ _ _ V)as Rv.
pose proof(reached_trans _ _ _ _ _ _ AtH Rv)as Full.
destruct(YlFD _ v 0 M B Un P(N.le_0_l _)Full)as(hp&fp&sp& (H&_) &Low&Cap&_).
exact(YlF5 en Me(YlFE v en hp(path_mapped _ _ _ _ M Full)H Cap Tail)r t j).
- intros Fee st r t j At;exact(Env _ _ _ _ _ Decl Fee st r t j(reached_trans _ _ _ _ _ _ AtH At)). }
refine(YUL _ _ _ _ Prices _ _ _ Ymwy start out fin cost(reached_root _ _)Mh).
unfold Yh;cbn[guestFn_payload_header body reached_loops].
repeat split;intros extra Q;injection Q as<-.
intros st r t j At Map E Nt W.
destruct(YlDZ _ st 0 M B Un P(N.le_0_l _) (reached_trans _ _ _ _ _ _ AtH At))as(hp&fp&sp& (H&_) &Low&Cap&_).
exact(wd_loop_price st t hp r j Map H Low Cap E Nt W).
Qed.
Print Ymwx.
Print payload_price.
End QexE.
Module QexF.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import HostMemory.
Import list.
Import pan_commonProps.
Import Base.
Import words alignment.
Import alist.
Import asm.
Import finite_map alist.
Import Ast HostMemory.
Import option.
Import ffi.
Import QdSo Qb8 QbY Qbd QaW Qav QdC Qdc QY QG QN QT QJ Qaf QQ QaS Qai QPJ Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qdqu Qd5 QcIL Qdqv.
Theorem Ymx0 input ctxt s0 k s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 -> ~QdtY.YlgX start ->reached QG.entry_call start Yeb s ->YaJ 2749148992(globals s).
Proof.
intros D start M U P Large At;pose proof(proj1 M)as C.
destruct hit_checks as(T&I&O&Closed&Check&X&Off).
destruct(Yfu _ _ _ T _ _ _ _ C I O At)as(q&b&Mark&R&Path).
pose proof(Yc7 YK1 _ _ _ _ C R Mark)as Z;rewrite Yl2I in Z;destruct Z as[<-|[]].
pose proof(YN _ _ C _ _ R)as Cb.
refine(Yqf YldG YaM b s Yeb 2749148992 Closed Cb Check _ Path eq_refl).
rewrite(proj1 beacon_call_shape)in Path.
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&u&E&Next)];[discriminate Bad|];inversion E;subst.
- pose proof(YaR _ _ X _ _ _ _ Cb Off Next)as Bad;discriminate Bad.
- match goal with Run:evaluate(YjF,b)=(None,_)|-_=>rewrite(proj2 beacon_call_shape)in Run;destruct(Y1P b _ Yk2 Cb Run)as(ls&rv&fin&Done&Eq&Reach&_)end.
assert(Root:reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction) (set_locals ls(dec_clock b))).
2:{ destruct(QdtY.journal_floor input ctxt s0 k _ 0 D Root(N.le_0_l _)U P b R)as[_[Small|Big]];[contradiction|exact Big]. }
eapply reached_trans;[|exact Reach].
rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape)in R.
eapply reached_child;[exact R|apply seq_left_run].
Qed.
End QexF.
Module QexG.
Import Base Classical.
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
Import QN QT QQ QaQ Qad QJ QG QaT Qlc QbY QaF1 QiF Qao Qab Qai Qlv.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QN QT QG QQ QJ Qai Qem Qgc QeN Qfl QMv.
Open Scope N_scope.
Import QN QT QG QQ QJ Qai Qem Qgc QeN QMv QdJG QdJH Qfl QaP QbM QdJa Qcz Qcg.
Open Scope N_scope.
Local Opaque inner_limit YgN evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qad.
Import QdJa Qdqr QdtI QdtJ QdtU QdtO QexF.
Definition env:=state 64 HostMemory.HostMemory.
Definition live_debits(start:env)(debit:env->N->Prop):=exists I:env->N->Prop, (forall s,YlgH start s ->I s 400000000) /\ (forall s t fuel,YlgH start s ->I s fuel ->reached QG.entry_call start YdC(dec_clock s) ->evaluate(YdC,dec_clock s)=(None,t) ->2<=clock t ->exists used,used<=16777216/\ used<=fuel/\ debit(dec_clock s)used/\ I t(fuel-used)).
Definition ledger_price flat fixed rate:=flat+(4+flat)+(4+fixed)*7178+rate*400000000.
Theorem priced_ledger input ctxt s0 k C flat fixed rate(debit:env->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w 2701131776 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->Ybt C QG.entry_call start YdC flat -> (forall s u,reached QG.entry_call start YdC s ->mapped s ->has_heap s ->u<=16777216 ->debit s u ->YdR C s YdC(fixed+rate*u)) ->live_debits start debit -> ~QdtY.YlgX start ->Ybt C QG.entry_call start Yeb(4+ledger_price flat fixed rate).
Proof.
intros D start Ms Base U P Flat Price(I&Init&Advance)Large s At M Hs r t k0 E Good Work.
set(credit:=fun(st:env)left=>flat+(4+flat)+(4+fixed)*heap_rank st+rate*left).
destruct(Ylg8 C QG.entry_call start tx_guard YdC(fun st j=>(clock st<2/\ j=flat) \/exists left,I st left/\ j=credit st left))with(n:=credit s 400000000) (s:=s) (r:=r) (t:=t) (k:=k0)as(X&Heap); [|exact At|exact M|exact Hs|right;exists 400000000;auto|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map H Inv G Nz Tick Step NT.
assert(Row:reached QG.entry_call start YdC(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption||lia]).
destruct res as[exit|].
- exists flat;split;[exact(Flat _ Row Map H)|].
destruct exit;try solve[destruct Inv as[(_& ->)|(? &_& ->)];unfold credit;lia].
exfalso;exact(YD6 YdC eq_refl _ _ Step).
- pose proof(YlgQ _ _ Step)as T.
destruct Inv as[(Bad&_)|(left&Inv& ->)];[lia|].
change(YA(While tx_guard YdC))with 4.
destruct(N.lt_ge_cases(clock u)2)as[End|Live].
+exists flat;split;[exact(Flat _ Row Map H)|].
exists flat;split;[unfold credit;lia|split;[left;auto|unfold credit;lia]].
+destruct(Advance _ _ _ Visit Inv Row Step Live)as(a&Limit&Paid&Debit&Next).
exists(fixed+rate*a);split;[exact(Price _ _ Row Map H Limit Debit)|].
destruct(iteration_grows start(dec_clock st)u Ms Base U P Row Step)as(Lo&Up).
pose proof(heap_rank_step st u Lo Up).
exists(credit u(left-a));split;[unfold credit;nia|split;[right;exists(left-a);auto|unfold credit;nia]]. }
change(YA(While tx_guard YdC))with 4 in X.
destruct(Ymx0 input ctxt s0 k s D Ms U P Large At)as(hp&Ph&Low&High).
assert(Bound:heap_rank s<=7178).
{ unfold heap_rank,row_bytes;rewrite(YkVM s hp Ph);change(w2n Yy)with 2952790016.
transitivity((2952790016-2749148992)/28368);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate]. }
split;[unfold ledger_price,credit in*;nia|exact Heap].
Qed.
End QexG.
Module QexH.
Import Base Classical.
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
Import QN QT QQ QaQ QJ QG QaT Qaw Qlc QbY Qb6 Qcy QaF1 QiF Qab.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QN QT QG QQ QJ Qaw Qcy Qb6 Qem Qgc QeN Qcl Qcn Qfl QMv.
Open Scope N_scope.
Import QN QT QG QQ QJ Qaw Qcy Qb6 Qem Qgc QeN Qcl Qcn QMv QdJG QdJH QcR Qfl QaP QbM Qcg.
Open Scope N_scope.
Local Opaque inner_limit YgN evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import QdtJ QexG Qcl Qcn QcR Qaw Qcy Qb6.
Definition normal_rows C b:=covered_starts(fun _ _ s0 k=>forall s t,reached QG.entry_call(set_clock k s0)YdC s ->evaluate(YdC,s)=(None,t) ->mapped s ->has_heap s ->YdR C s YdC b).
Definition calm_price flat fixed:=ledger_price flat fixed 0.
Theorem priced_live_loop C flat fixed:covered_starts(fun _ _ s0 k=>Ybt C QG.entry_call(set_clock k s0)YdC flat) ->normal_rows C fixed ->covered_starts(fun _ _ s0 k=> ~QdtY.YlgX(set_clock k s0) ->Ybt C QG.entry_call(set_clock k s0)Yeb(4+calm_price flat fixed)).
Proof.
intros A B;refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn(Yab _ _ A B)))).
intros input ctxt s0 k(D&Facts&Flat&Small)Large.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Qaw.Yaa _ _ _ D)as Base.
destruct(Yfa(set_clock k s0)M Base(Yfb _(proj1 M)Sites))as(U&P).
refine(priced_ledger input ctxt s0 k C flat fixed 0(fun s _=>exists t,evaluate(YdC,s)=(None,t))D M Base U P Flat _ _ Large).
- intros s u Site Ms H _(t&Run);rewrite N.add_0_r;exact(Small s t Site Run Ms H).
- exists(fun _ _=>True);split;[auto|].
intros s t fuel At Inv Row E Late;exists 0;repeat split;try lia;try exact I;exists t;exact E.
Qed.
End QexH.
Module QexI.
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
Import Parameters.
Import Base.
Import words alignment.
Import extra.
Import list.
Import SourceSemantics.
Import QiF Qap QgI.
Import QdH Q6R.
Import Q8B QaBh Qab QQO Qa36 Qly Qtu QdQ QaVq QaS.
Import QJ QaP QeQ Qds Qg3 QrN QA0 QBr Qjc QT QN Qr7 Qao Qay QbT Qt2 QbM QQ Qa7.
Import QiP Qae QaL Qad QZ QaEZ Qbe QaQ QaEc Qa0B QaEd QhC QaZ Qa4 Qdd QU Qa37 Qy1 QaVr QkZ QyP QdVi QaEh Qqj.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition row_width:N:=65536.
Definition Ymx1:N:=Eval vm_compute in match Yacz 32(n2w 1)4 32(n2w 1)with Some p=>p|None=>0 end.
Lemma Ymx2(next root:word 64)cap:w2n next+1<=cap ->root<>n2w 0 ->Yacz 32 next cap 32 root=Some Ymx1.
Proof.
intros Room NZ;unfold Yacz,YMj,YaYa,Yac7,Yabc,Yacv,Yacl,Yacd.
destruct(bool_decide(root=n2w 0))eqn:R;[apply bool_decide_spec in R;contradiction|].
change(bool_decide((n2w 0:word 64)=n2w 0))with true;cbn iota.
destruct(N.ltb_spec(w2n next)cap);destruct(N.ltb_spec cap(w2n next));try lia.
vm_compute;reflexivity.
Qed.
Theorem Ymx3 {F} (s t:state 64 F)tab heap keys nodes order cap rows total value ret k:YKJ s tab keys nodes order cap rows ->rows<total ->2*total+2<=cap ->cap<dimword 64 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Yn s heap ->w2n order+(cap+1)*8<=w2n heap ->w2n heap<=w2n Yy ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->source_work YA(Yh guestFn_htab_set)s=Some k ->k<=Ymx1.
Proof.
intros Index Row Room Cap M T V Hp Low Lim Run Work.
destruct Index as[(_&Empty&Layout&Head)|(pos&next& ((Layout&Head) &root&live&tag& (Index&_) &Before) &Count&Next)].
- assert(Slot:Yan s tab 0(n2w 32))by(destruct Layout as(_&_&_&_&_&L&_);exact L).
pose proof(YaaL s t tab(n2w 1)(n2w cap)32 ret k M T Empty ltac:(split;[intros off w Q;apply Head;destruct Q as[Q|[Q|Q]];injection Q as -> ->;auto|exact Slot])ltac:(rewrite(w2n_n2w cap),N.mod_small by lia;change(1<=cap);lia)ltac:(reflexivity)Run Work)as P.
eapply N.le_trans;[exact P|vm_compute;discriminate].
- destruct Index as(_&_&_&_&_&_&Root& (Tree&Top&_) &_).
rewrite word_mul_n2w in Tree.
assert(NZ:root<>n2w 0)by(intro E;specialize(Before root Top);rewrite E in Before;change(0<0<w2n next)in Before;lia).
assert(Tab:w2n tab+88<=w2n heap)by(destruct Layout as((A&B&C) &D&E&_);change(w2n Yy)with 2952790016 in*;nia).
exact(Yad0 s t tab heap next 32 32 keys nodes order pos cap root live tag value ret k _ M T V Tree Top Root Head Hp Tab Lim ltac:(lia)ltac:(lia)Layout(Ymx2 next root cap ltac:(lia)NZ)Run Work).
Qed.
Lemma Ymx4 {F}(s:state 64 F)(p n:word 64)o:mapped s ->Ya s(strlit "p")p ->Ya s(strlit "n")n ->FLOOKUP(locals s)(strlit "out")=Some o ->w2n n<=row_width ->Ybq s(Yh guestFn_keccak256)(sharp_steps row_width).
Proof.
intros M P N O Short.
assert(Up:sharp_steps(w2n n)<=sharp_steps row_width).
{ unfold sharp_steps;apply N.add_le_mono_l,N.mul_le_mono_l,N.min_le_compat_r,N.Div0.div_le_mono,Short. }
refine(goes_work F sharp_table 30 _ s[(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "out",o)]_(YkW6 F)M _ _).
- intros x v u A B;cbn[assoc]in A;unfold Ya in*.
destruct(Yc8 x(strlit "p"))as[->|_];[injection A as<-;congruence|].
destruct(Yc8 x(strlit "n"))as[->|_];[injection A as<-;congruence|].
destruct(Yc8 x(strlit "out"))as[->|_];[injection A as<-;congruence|discriminate A].
- intros w _;refine(keccak_goes p n o w _ _ _ _);[intros k H|intros v w' k H _];exact(N.le_trans _ _ _ H Up).
Qed.
Definition Ymx5:exp 64:=match db_len with panLang.Load _ e=>e|e=>e end.
Lemma Ymx6 {F}(s:state 64 F)arr i:Ya s(strlit "slice_arr")arr ->Ya s(strlit "i")i ->eval s Ymx5=Some(ValWord(YmG arr i+n2w 8)%w).
Proof.
intros A I;unfold Ymx5,db_len;cbn[eval extra.OPT_MMAP];unfold Ya in A,I;rewrite A,I;cbn.
unfold YmG,Yg1;rewrite ?(proj1 WORD_ADD_0),?(proj2 WORD_ADD_0),<-?WORD_ADD_ASSOC,?(proj1 WORD_ADD_0);reflexivity.
Qed.
Definition Ymx7:N:=Eval vm_compute in 1+(YA Ybnr+sharp_steps row_width)+(1+(YA db_set+Ymx1)+YA Ybns).
Print Ymx7.
Theorem Ymx8 {F}(s t:state 64 F)tab keys nodes order cap rows total arr st pad out len k:Yckn s tab keys nodes order cap rows(Ycku arr total) ->rows<total ->2*total+2<=cap ->cap<dimword 64 ->YaJ(w2n order+(cap+1)*8)(globals s) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "i")(n2w rows) ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n tab ->w2n pad+136<=w2n tab ->w2n out+39<=w2n tab ->memory s(YmG arr(n2w rows)+n2w 8)%w=panSem.Word len ->w2n len<=row_width ->evaluate(snd YAj,s)=(None,t) ->source_work YA(snd YAj)s=Some k ->k<=Ymx7.
Proof.
intros Index Row Room Cap(hp&Hp&Before&End)M T Arr I St Pad Out As Ap S P O Cell Short Run Work.
rewrite db_row_shape in Run,Work.
destruct(Yl6w _ _ _ _ _ Run Work)as(mid&a&b&Hash&A&Rest&B& ->).
destruct(Yl6w _ _ _ _ _ Rest B)as(u&c&d&Put&C&Advance&D& ->).
destruct(YCb _ _ _ _ _ Hash A)as(vs&body&ls&sh&rv&z&j&Args&Look&Call&J&Eq& ->).
change(extra.OPT_MMAP(eval s)[db_src;db_len;db_key]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s db_src)as[src|]eqn:Src;[|discriminate Args].
destruct(eval s db_len)as[len_value|]eqn:L;[|discriminate Args].
destruct(YgT _ _ _ L)as(n& ->);destruct(YgT _ _ _ Src)as(p& ->).
pose proof(YlY s _ _ _(Ymx6 s arr _ Arr I)L)as Same;rewrite Cell in Same;injection Same as ->.
change(eval s db_key)with(FLOOKUP(globals s)(strlit "mpt_hash_scratch"))in Args;rewrite Out in Args;injection Args as<-.
rewrite(proj1 M)in Look;unfold lookup_code in Look;rewrite(Ya6B:FLOOKUP Yi _=_)in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?x)=_=>set(entry:=x)in*end.
assert(HC:j<=sharp_steps row_width)by(refine(Ymx4 entry p n(ValWord out)M _ _ _ Short _ _ _ Call _ J);[reflexivity|reflexivity|reflexivity|discriminate]).
destruct(evaluate_invariants _ _ _ _ Hash)as(Dm&_&Be&_).
assert(HashOwned:Yckn mid tab keys nodes order cap rows(Ycku arr total)).
{ apply(Ycks s mid tab keys nodes order cap rows _ Index ltac:(lia)Dm Be).
intros x Above;exact(Ybnj s mid db_src db_len db_key st pad out n x(proj1 M)St Pad Out L As Ap ltac:(lia)ltac:(lia)ltac:(lia)Hash). }
pose proof(f_equal(@locals 64 F)Eq)as LocalsSame;change(locals mid=locals s)in LocalsSame.
assert(Heap:Yn mid hp).
{ unfold Yn;rewrite(YbU(strlit "heap_ptr")_(YbM(strlit "heap_ptr")6)Ybnr eq_refl s mid _(proj1 M)Hash);exact Hp. }
pose proof(YI _ _ _ _ Hash M)as Mm.
destruct(YCb _ _ _ _ _ Put C)as(ws&body&ls&sh&rw&y&h&Args&Look&Set32&H&_& ->).
cbn[extra.OPT_MMAP]in Args;change(eval mid(Var Local(strlit "t")))with(FLOOKUP(locals mid)(strlit "t"))in Args.
rewrite LocalsSame,T in Args.
destruct(eval mid db_key)as[kv|];[|discriminate Args];destruct(eval mid Ybnq)as[ov|]eqn:Ov;[|discriminate Args].
assert(RowValue:eval mid Ybnq=Some(ValWord(YmG arr(n2w rows))))by(apply Yvy;unfold Ya;rewrite LocalsSame;assumption).
rewrite Ov in RowValue;injection RowValue as ->;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mm),(proj1(proj2 database_declarations))in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Set32 with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(HS:h<=Ymx1).
{ refine(Ymx3 en y tab hp keys nodes order cap rows total _ rw h _ Row Room Cap Mm _ _ Heap Before End Set32 H).
- apply(Ybni mid en tab keys nodes order cap rows(proj1 HashOwned));reflexivity.
- reflexivity.
- reflexivity. }
assert(HD:d<=YA Ybns).
{ rewrite YaO in D;cbn[Ybns work_layer]in D;injection D as<-;apply N.le_refl. }
change Ymx7 with(1+(YA Ybnr+sharp_steps row_width)+(1+(YA db_set+Ymx1)+YA Ybns)).
change(YA(panLang.Call(Some(None,None))(strlit "keccak256")[db_src;db_len;db_key]))with(YA Ybnr).
change(YA(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "t");db_key;Ybnq]))with(YA db_set).
lia.
Qed.
End QexI.
Module QexJ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QT QN QdH QdKY QJ QaM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbM.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaP QeQ QbM QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ.
Import QnR Q8A IRBackCapDecoderItems QdIy QdJX.
Import QdJY QJ Qcg QeC QduJ.
  Definition rounding(vs:list(panSem.v 64)) (v:panSem.v 64):Prop:=match vs,v with[panSem.Val(Word n)],panSem.Val(Word d)=>w2n d<=Ylhg/\w2n n<=2^w2n d/\2^w2n d<=1+2*w2n n|_,_=>False end.
Theorem Ymx9 F:@spec_ok F(strlit "ceil_log2") (heaped modest 1000 rounding).
Proof.
apply(body_ok F[]10 _ _ _ _ _(specs_nil)Ylhe eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[n]|?|? ?] [|? ?]];try contradiction;unfold modest,Ylhg in G;change(2^28)with 268435456 in G.
unfold guestFn_ceil_log2;open_step;walk;try solve[apply Hx;unfold after;lia].
apply(Ye2(fun l _ a=>exists d:word 64,l=[(strlit "d",ValWord d);(strlit "n",ValWord n)] /\w2n d<=28/\2^w2n d<=1+2*w2n n/\a<=60+30*w2n d)).
- eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;change(2^0)with 1;unfold after;lia].
- intros l w1 a(d& -> &Ld&Size&La);reduce;split;[apply Hx;unfold after;lia|].
destruct(wordLang.word_sh _ _ _)as[r|]eqn:R;[|exact Logic.I];pose proof(Ylhh(w2n d)r ltac:(lia)R)as V1;split;intro G1.
+apply Ytt in G1;cbn[word_cmp]in G1;rewrite YpD in G1;apply N.ltb_lt in G1;rewrite V1 in G1.
assert(w2n d<28)by(destruct(N.eq_dec(w2n d)28)as[e|];[rewrite e in G1;change(2^28)with 268435456 in G1;lia|lia]).
walk;try solve[apply Hx;unfold after;lia].
eexists;split;[reflexivity|rewrite YMP by(unfold wrap;lia);rewrite N.pow_add_r;change(2^1)with 2;unfold after;lia].
+apply YyW in G1;cbn[word_cmp]in G1;rewrite YpD in G1;apply N.ltb_ge in G1;rewrite V1 in G1.
walk;try solve[apply Hx;unfold after;lia].
apply Hr;[unfold after;lia|unfold rounding,Ylhg;repeat split;assumption].
Qed.
Theorem YmxA F:@spec_ok F(strlit "ceil_log2") (held modest 1000 rounding).
Proof. exact(Ylha F _ _ _ _ _ _ _ Ylhe ltac:(vm_compute;reflexivity) (Ymx9 F)). Qed.
End QexJ.
Module QexK.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QT QN QdH QdKY QJ QaM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbM.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaP QeQ QbM QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ.
Import QnR Q8A IRBackCapDecoderItems QdIy QdJX.
Import QdJY QJ Qcz Qcg QdJv QeC QduJ.
Import QexJ QduK.
  Definition per_tree m:N:=59500000000+28000*m.
Definition YmxB m(vs:list(panSem.v 64)):=Ylht vs/\ match vs with[_;panSem.Val(Word n);_;_]=>w2n n<=m|_=>False end.
Definition YmxC:specs:=[(strlit "ceil_log2",held modest 1000 rounding);(strlit "max",held(fun _=>True)100 one_of);(strlit "heap_mark",held(fun _=>True)100(fun _ _=>True)); (strlit "alloc",Ylhb);(strlit "memcpy",guarded QA0.fits copy_price YkQF);(strlit "memzero",guarded QA0.fits Y1k(fun _ _=>True));(strlit "sha256_pair",Ye4 Ylho);(strlit "heap_release",Ye4 5)].
Lemma YmxD F:@specs_ok F YmxC.
Proof.
unfold YmxC;repeat(apply specs_cons;[|]);[exact(YmxA F)|exact(Ylhm F)|exact(Ylhn F)|exact(Ylhc F)|exact(YkQI F)|exact(YkQJ F)|exact(pair_flat F)|exact(Ylhq F)|exact specs_nil].
Qed.
Lemma YmxE(n d s:word 64)a b:rounding[panSem.Val(Word n)] (panSem.Val(Word d)) ->wordLang.word_sh ast.Lsl(n2w 1) (w2n d)=Some s ->space a+w2n(s*n2w 32)%w<=space b ->w2n d<=28/\w2n n<=w2n s/\1<=w2n s<=92274688/\w2n s<=1+2*w2n n/\w2n(n*n2w 32)%w=32*w2n n/\w2n((s-n)*n2w 32)%w=32*(w2n s-w2n n).
Proof.
intros(Ld&Ln&Bound)Sh Sp;unfold Ylhg in Ld;pose proof(Ylhh(w2n d)s ltac:(lia)Sh)as V.
assert(Up:w2n s<=2^28)by(rewrite V;apply N.pow_le_mono_r;lia).
rewrite Ylhv in Sp by exact Up;pose proof(Ylhd b);pose proof(Ylhd a).
assert(Pos:1<=w2n s)by(rewrite V;pose proof(N.pow_nonzero 2(w2n d)ltac:(discriminate));lia).
assert(S0:w2n s<=92274688)by lia;rewrite<-V in Ln,Bound;change(2^28)with 268435456 in*.
split;[exact Ld|split;[exact Ln|split;[lia|split;[exact Bound|split]]]].
- apply Ylhv;change(2^28)with 268435456;lia.
- rewrite Ylhv;rewrite sub_value by exact Ln;[reflexivity|change(2^28)with 268435456;lia].
Qed.
Ltac fit_sizes:=match goal with L:rounding[panSem.Val(Word ?n)] (panSem.Val(Word ?d)),S:wordLang.word_sh ast.Lsl(n2w 1) (w2n ?d)=Some ?s,T:space ?a+w2n(?s*n2w 32)%w<=space ?b|- _=>destruct(YmxE n d s a b L S T)as(?Ld& ?Ln& (?Sl& ?Sh) & ?Bound& ?Vn& ?Vr)end.
Theorem small_tree_heaped F m:@spec_ok F(strlit "merkleize") (heaped(YmxB m) (per_tree m) (fun _ _=>True)).
Proof.
apply(body_ok F YmxC 40 _ _ _ _ _(YmxD F)Ylhs eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[l]|?|? ?] [|[[o]|?|? ?] [|? ?]]]]];try discriminate Sh;try contradiction;destruct G as((Gn&Gl) &Len).
unfold guestFn_merkleize;open_step;unfold YmxC;twalk;try solve[apply Hx;unfold after,per_tree in*;lia].
all:try assumption.
all:short.
all:try solve[apply Hx;unfold after,per_tree in*;lia].
all:try solve[apply Hr;[unfold after,per_tree in*;lia|exact Logic.I]].
all:fit_sizes.
all:try solve[unfold QA0.fits,YkQE;cbn[List.rev List.app];unfold wrap;lia].
all:bulk.
all:try solve[apply Hx;unfold after,per_tree in*;lia].
assert(Tg:w2n w2<=28)by(destruct H8 as[E|E];injection E as ->;[exact(proj1 H0)|exact Ld]).
match goal with|- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(Ye2(fun l' _ a=>exists cur:word 64,l'=(strlit "cur",ValWord cur)::base/\1<=w2n cur<=w2n w4/\a+14000*w2n cur<=59426000000+14000*w2n w4))end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l' u a(cur& -> &Cu&Ac);reduce;split;[apply Hx;unfold after,per_tree;lia|split;intro Gc].
- apply Ytt in Gc;rewrite less_small in Gc by(change(2^28)with 268435456;first[lia|change(w2n(n2w 1:word 64))with 1;lia]);change(w2n(n2w 1:word 64))with 1 in Gc;apply N.ltb_lt in Gc.
twalk;try solve[apply Hx;unfold after,per_tree in*;lia].
all:match goal with R:wordLang.word_sh ast.Lsr _ _=Some ?h|- _=>pose proof(Ylhw _ _ R)as Hf;rename h into hf end.
all:assert(Hb:1<=w2n hf/\2*w2n hf<=w2n cur)by(rewrite Hf;pose proof(N.div_mod(w2n cur)2 ltac:(discriminate));pose proof(N.mod_lt(w2n cur)2 ltac:(discriminate));lia).
match goal with|- goes _ _ _(_::?base)_ ?a0 _ _ _ _=>set(st:=a0);apply(Ye2(fun l' _ a=>exists j:word 64,l'=(strlit "j",ValWord j)::base/\w2n j<=w2n hf/\a<=st+13700*w2n j))end.
{ eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;lia]. }
assert(Bs:st<=a+100)by(unfold st,after;lia);clearbody st.
intros l2 u2 a2(j& -> &Lj&Aj);reduce;split;[apply Hx;unfold after,per_tree;lia|split;intro Gj].
+apply Ytt in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_lt in Gj.
twalk;unfold Ylho in*;try solve[apply Hx;unfold after,per_tree in*;lia].
eexists;split;[reflexivity|rewrite YMP by(unfold wrap;lia);unfold after;lia].
+apply YyW in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_ge in Gj.
twalk;try solve[apply Hx;unfold after,per_tree in*;lia].
eexists;split;[reflexivity|unfold after;lia].
- clear Gc;assert(Ac':a<=59426014000+28000*m)by lia;clear Ac.
twalk;try solve[apply Hx;unfold after,per_tree in*;lia].
match goal with|- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(Ye2(fun l' _ a=>exists d:word 64,l'=(strlit "d",ValWord d)::base/\w2n d<=28/\a<=59426014100+28000*m+13800*w2n d))end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l2 u2 a2(d& -> &Lj&Aj);reduce;split;[apply Hx;unfold after,per_tree;lia|split;intro Gj].
+apply Ytt in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_lt in Gj.
twalk;unfold Ylho in*;try solve[apply Hx;unfold after,per_tree in*;lia].
eexists;split;[reflexivity|rewrite YMP by(unfold wrap;lia);unfold after;lia].
+twalk;short;try solve[apply Hx;unfold after,per_tree in*;lia].
all:apply Hr;[unfold after,per_tree in*;lia|exact Logic.I].
Qed.
Theorem small_tree_held F m:@spec_ok F(strlit "merkleize") (held(YmxB m) (per_tree m) (fun _ _=>True)).
Proof. exact(Ylha F _ _ _ _ _ _ _ Ylhs ltac:(vm_compute;reflexivity) (small_tree_heaped F m)). Qed.
Definition row_n(vs:list(panSem.v 64)):N:=match vs with[_;panSem.Val(Word n);_;_]=>w2n n|_=>0 end.
Definition row_spec:spec:=fun vs=>held Ylht(per_tree(row_n vs)) (fun _ _=>True)vs.
Lemma row_sound F:@spec_ok F(strlit "merkleize")row_spec.
Proof.
intros ps b sh D s w vs kx kr M W L Sh(G&H&X&R).
apply(small_tree_held F(row_n vs)ps b sh D s w vs kx kr M W L Sh).
split;[split;[exact G|]|exact(conj H(conj X R))].
destruct vs as[|p[|[[n]|?|? ?] [|[[l]|?|? ?] [|o[|? ?]]]]];try contradiction;apply N.le_refl.
Qed.
End QexK.
Module QexL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QT QN QdH QaZ QdKY QJ QaM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbM.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaP QeQ QbM QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ.
Import QnR Q8A IRBackCapDecoderItems QdIy QdJX.
Import QdJY QJ Qcz Qcg QdJv QeC QduJ QduK.
  Import QduL QexK.
  Definition progress_table:specs:=[(strlit "heap_mark",held(fun _=>True)100(fun _ _=>True));(strlit "alloc",Ylhb);(strlit "merkleize",QexK.row_spec); (strlit "memcpy",guarded QA0.fits copy_price YkQF);(strlit "memzero",guarded QA0.fits Y1k(fun _ _=>True));(strlit "sha256_pair",Ye4 Ylho);(strlit "heap_release",Ye4 5)].
Lemma progress_table_ok F:@specs_ok F progress_table.
Proof.
unfold progress_table;repeat(apply specs_cons;[|]);[exact(Ylhn F)|exact(Ylhc F)|exact(row_sound F)|exact(YkQI F)|exact(YkQJ F)|exact(pair_flat F)|exact(Ylhq F)|exact specs_nil].
Qed.
Definition progress_fee:N:=3490000000000.
  Definition rounds_at(n:word 64) (base:env) (h:N) (l:env) (w:world) (a:N):Prop:=exists(k:N) (off size kw:word 64),l=(strlit "size",ValWord size)::(strlit "off",ValWord off)::(strlit "k",ValWord kw)::base/\k<=15/\w2n kw=k/\w2n size=4^k/\3*w2n off+1=4^k/\YkYu w/\a<=h+60000000000*k+28000*w2n off/\a<=h+60000000000*k+28000*w2n n.
Theorem progress_heaped F:@spec_ok F(strlit "merkleize_progressive") (heaped Yli3 progress_fee(fun _ _=>True)).
Proof.
apply(body_ok F progress_table 40 _ _ _ _ _(progress_table_ok F)Yli4 eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[o]|?|? ?] [|? ?]]]];try discriminate Sh;try contradiction;unfold Yli3,few in G.
unfold guestFn_merkleize_progressive;open_step;unfold progress_table;twalk;try assumption;try solve[apply Hx;unfold after,progress_fee in*;lia].
match goal with|- goes _ _ _(_::_::_::?base)_ _ _ _ _ _=>apply(Ye2(rounds_at n base 1000))end.
{ exists 0,(n2w 0),(n2w 1),(n2w 0);split;[reflexivity|change(w2n(n2w 0:word 64))with 0;change(w2n(n2w 1:word 64))with 1;change(4^0)with 1;repeat split;try assumption;try lia;unfold after;lia]. }
intros l' u a(r0&off&size&kw& -> &Lk&Vk&Vs&Vo&Hu&Ao&Ak);reduce;split;[apply Hx;unfold after,progress_fee in*;lia|split;intro Gc].
- apply Ytt in Gc;cbn[word_cmp]in Gc;rewrite YpD in Gc;apply N.ltb_lt in Gc.
assert(K14:r0<=14)by(destruct(N.eq_dec r0 15)as[->|];[change(4^15)with 1073741824 in Vo;lia|lia]).
assert(Z28:w2n size<=2^28)by(rewrite Vs;change(2^28)with(4^14);apply N.pow_le_mono_r;lia).
assert(Vc:w2n(n-off)%w=w2n n-w2n off)by(apply sub_value;lia).
assert(Next:4^(r0+1)=4*4^r0)by(rewrite N.pow_add_r;change(4^1)with 4;lia).
pose proof Z28 as Z28';change(2^28)with 268435456 in Z28'.
unfold QexK.row_spec;twalk;try assumption;unfold Ylht,per_tree in*;cbn[row_n]in*;try match goal with|H:(if word_cmp Lower _ _ then n2w 1 else n2w 0) <>n2w 0|- _=>apply Ytt in H;cbn[word_cmp]in H;rewrite YpD in H;apply N.ltb_lt in H|H:(if word_cmp Lower _ _ then n2w 1 else n2w 0) =n2w 0|- _=>apply YyW in H;cbn[word_cmp]in H;rewrite YpD in H;apply N.ltb_ge in H|H:word_cmp Lower _ _=true|- _=>cbn[word_cmp]in H;rewrite YpD in H;apply N.ltb_lt in H|H:word_cmp Lower _ _=false|- _=>cbn[word_cmp]in H;rewrite YpD in H;apply N.ltb_ge in H end;try solve[apply Hx;unfold after,progress_fee in*;lia];try solve[split;change(2^28)with 268435456;lia].
all:match goal with R:wordLang.word_sh ast.Lsl _ _=Some ?r|- _=>pose proof(Yli5 _ r Z28 R)as Vr;eexists(r0+1),_,r,_ end.
all:split;[reflexivity|].
all:rewrite YMP by(unfold wrap;lia);rewrite sum_value by(change wrap with 18446744073709551616;lia).
all:repeat split;first[assumption|unfold after;lia|shown;fail].
- clear Gc;assert(Ak':a<=3484000006000)by lia;clear Ak;twalk;brief;try solve[apply Hx;unfold after,progress_fee in*;lia].
match goal with|- goes _ _ _((_,_)::(_,_)::(_,_)::?base)_ _ _ _ _ _=>apply(Ye2(fun l2 _ a2=>exists c:word 64,l2=(strlit "size",ValWord size)::(strlit "off",ValWord off)::(strlit "k",ValWord c)::base/\w2n c<=15/\a2+13700*w2n c<=3484000007000+13700*15))end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l2 u2 a2(c& -> &Lc&Ac);reduce;split;[apply Hx;unfold after,progress_fee;lia|split;intro Gj].
+apply Ytt in Gj;cbn[word_cmp]in Gj;assert(Pc:1<=w2n c)by(destruct(N.eq_dec(w2n c)0)as[e|];[exfalso;assert(c=n2w 0)by(rewrite<-(n2w_w2n c),e;reflexivity);subst c;vm_compute in Gj;discriminate Gj|lia]).
twalk;unfold Ylho in*;try solve[apply Hx;unfold after,progress_fee in*;lia].
eexists;split;[reflexivity|rewrite sub_value by(change(w2n(n2w 1:word 64))with 1;lia);change(w2n(n2w 1:word 64))with 1;unfold after;lia].
+twalk;brief;try solve[apply Hx;unfold after,progress_fee in*;lia].
all:apply Hr;[unfold after,progress_fee in*;lia|exact Logic.I].
Qed.
End QexL.
Module QexM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QT QN QdH QdKY QJ QaM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbM.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaP QeQ QbM QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ.
Import QnR Q8A IRBackCapDecoderItems QdIy QdJX.
Import QdJY QJ Qcz Qcg QeC QduJ QduK.
  Import QduL.
  Lemma YmxF(n r:word 64):wordLang.word_sh ast.Lsr(n+n2w 31)%w 5=Some r ->w2n(r*n2w 32-n)%w<=31.
Proof.
intro Sh;unfold wordLang.word_sh in Sh;destruct(andb(negb _)_);[discriminate Sh|];injection Sh as<-.
set(c:=(n+n2w 31)%w). set(q:=word_lsr c 5).
assert(Q:w2n q=w2n c/32)by(unfold q;rewrite w2n_lsr;reflexivity).
set(d:=w2n c mod 32).
assert(L:d<32)by(apply N.mod_lt;discriminate).
assert(E:w2n c=32*w2n q+d)by(rewrite Q;apply N.div_mod;discriminate).
pose proof(w2n_lt c)as B;change(dimword 64)with 18446744073709551616 in B.
assert(A:(q*n2w 32+n2w d)%w=c).
{ rewrite<-(n2w_w2n c)at 1.
unfold word_mul;change(w2n(n2w 32:word 64))with 32;rewrite word_add_n2w.
f_equal;lia. }
replace c with(n+n2w(31-d)+n2w d)%w in A at 1 by(unfold c;rewrite<-WORD_ADD_ASSOC,word_add_n2w;replace(31-d+d)with 31 by lia;reflexivity).
apply(f_equal(fun x=>(x-n2w d)%w))in A;cbv beta in A;rewrite !WORD_ADD_SUB in A.
rewrite A,WORD_ADD_SUB2,w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YmxG F:@spec_ok F(strlit "st_le64") (Ye4 74).
Proof. flat. Qed.
Definition YmxH:specs:=[(strlit "memzero",guarded QA0.fits Y1k(fun _ _=>True));(strlit "st_le64",Ye4 74);(strlit "sha256_pair",Ye4 Ylho)].
Lemma YmxI F:@specs_ok F YmxH.
Proof. unfold YmxH;repeat(apply specs_cons;[|]);[exact(YkQJ F)|exact(YmxG F)|exact(pair_flat F)|exact specs_nil]. Qed.
Lemma YmxJ:FLOOKUP Yi(strlit "mix_in_length")=Some([(strlit "root",One);(strlit "len",One);(strlit "out",One)],(Yh guestFn_mix_in_length,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YmxK F:@spec_ok F(strlit "mix_in_length") (Ye4 15000).
Proof.
apply(body_ok F YmxH 20 _ _ _ _ _(YmxI F)YmxJ eq_refl);intros vs w kx kr Sh(Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[o]|?|? ?] [|? ?]]]];try discriminate Sh.
unfold guestFn_mix_in_length;open_step;unfold YmxH;twalk;brief;unfold Ylho in*;try solve[apply Hx;unfold after;lia].
all:apply Hr;[unfold after;lia|exact Logic.I].
Qed.
Definition pack_table:specs:=[(strlit "alloc",Ylhb);(strlit "memcpy",Ye4 3825909825638);(strlit "memzero",guarded QA0.fits Y1k(fun _ _=>True))].
Lemma pack_table_ok F:@specs_ok F pack_table.
Proof. unfold pack_table;repeat(apply specs_cons;[|]);[exact(Ylhc F)|exact(copy_flat F)|exact(YkQJ F)|exact specs_nil]. Qed.
Definition pack_fee:N:=3825909827000.
Lemma clear_pad a(n r:word 64):wordLang.word_sh ast.Lsr(n+n2w 31)%w 5=Some r ->Y1k[a;panSem.Val(Word(r*n2w 32-n)%w)]<=686.
Proof. intro Sh;exact(Ylhx 36 65 _ 31(YmxF _ _ Sh)). Qed.
Theorem pack_heaped F:@spec_ok F(strlit "pack_bytes") (heaped(fun _=>True)pack_fee Yli8).
Proof.
apply(body_ok F pack_table 20 _ _ _ _ _(pack_table_ok F)Yli9 eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh.
unfold guestFn_pack_bytes;open_step;unfold pack_table;twalk;try assumption;try match goal with R:wordLang.word_sh ast.Lsr _ _=Some ?r|- _=>pose proof(YmxF n r R)as Width end;try solve[unfold QA0.fits,YkQE;cbn[List.rev List.app];unfold wrap;lia];try match goal with R:wordLang.word_sh ast.Lsr _ _=Some ?r,H:?k<=Y1k[?a;_] |- _=>pose proof(N.le_trans _ _ _ H(clear_pad a n r R));clear H end;try solve[apply Hx;unfold after,pack_fee in*;lia].
all:apply Hr;[unfold after,pack_fee in*;lia|unfold Yli8,ValWord;eapply chunk_count;eassumption].
Qed.
Theorem pack_held F:@spec_ok F(strlit "pack_bytes") (held(fun _=>True)pack_fee Yli8).
Proof. exact(Ylha F _ _ _ _ _ _ _ Yli9 ltac:(vm_compute;reflexivity) (pack_heaped F)). Qed.
  End QexM.
Module QexN.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QT QN QQ QdH QdKY QJ QaM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QbT QQ QN QbM Qay.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr Qay QN QT QQ QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QduH QbT QaP QeQ Qay QbM QT QN QQ Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ.
Import QnR Q8A IRBackCapDecoderItems QdIy QdJX.
Import QdJY QJ Qcg QdJv QeC QduJ QduK.
  Import QduL QduM QexL QexM.
Definition list_table:specs:=[(strlit "merkleize_progressive",heaped Yli3 progress_fee(fun _ _=>True));(strlit "mix_in_length",Ye4 15000)].
Lemma list_table_ok F:@specs_ok F list_table.
Proof. unfold list_table;repeat(apply specs_cons;[|]);[exact(progress_heaped F)|exact(YmxK F)|exact specs_nil]. Qed.
Lemma list_lookup:FLOOKUP Yi(strlit "htr_plist_chunks")=Some([(strlit "roots",One);(strlit "n",One);(strlit "len",One);(strlit "out",One)],(Yh guestFn_htr_plist_chunks,One)).
Proof. vm_compute;reflexivity. Qed.
Definition list_fee:N:=3490000016000.
Ltac hwalk:=repeat first[progress twalk|progress unfold heaped].
Theorem list_heaped F:@spec_ok F(strlit "htr_plist_chunks") (heaped Yli3 list_fee(fun _ _=>True)).
Proof.
apply(body_ok F list_table 20 _ _ _ _ _(list_table_ok F)list_lookup eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[l]|?|? ?] [|[[o]|?|? ?] [|? ?]]]]];try discriminate Sh;try contradiction;unfold Yli3 in G.
unfold guestFn_htr_plist_chunks;open_step;unfold list_table;hwalk;try assumption;unfold progress_fee in*;try solve[apply Hx;unfold after,list_fee in*;lia].
all:apply Hr;[unfold after,list_fee in*;lia|exact Logic.I].
Qed.
Definition bytes_table:specs:=[(strlit "heap_mark",held(fun _=>True)100(fun _ _=>True));(strlit "pack_bytes",held(fun _=>True)pack_fee Yli8); (strlit "htr_plist_chunks",heaped Yli3 list_fee(fun _ _=>True));(strlit "heap_release",Ye4 5)].
Lemma bytes_table_ok F:@specs_ok F bytes_table.
Proof. unfold bytes_table;repeat(apply specs_cons;[|]);[exact(Ylhn F)|exact(pack_held F)|exact(list_heaped F)|exact(Ylhq F)|exact specs_nil]. Qed.
Lemma bytes_lookup:FLOOKUP Yi(strlit "htr_pbytes")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_htr_pbytes,One)).
Proof. vm_compute;reflexivity. Qed.
Definition bytes_fee:N:=7315909844000.
Theorem bytes_heaped F:@spec_ok F(strlit "htr_pbytes") (heaped(fun _=>True)bytes_fee(fun _ _=>True)).
Proof.
apply(body_ok F bytes_table 20 _ _ _ _ _(bytes_table_ok F)bytes_lookup eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[o]|?|? ?] [|? ?]]]];try discriminate Sh.
unfold guestFn_htr_pbytes;open_step;unfold bytes_table;hwalk;try assumption;unfold pack_fee,list_fee in*;try solve[apply Hx;unfold after,bytes_fee in*;lia].
all:first[apply Hr;[unfold after,bytes_fee in*;lia|exact Logic.I]|idtac].
all:match goal with H:Yli8 _(panSem.RStruct ?l) |- _=>destruct l as[|[[b]|?|? ?][|[[c]|?|? ?][|? ?]]];try contradiction;exact H end.
Qed.
Definition round_fee:N:=7315909844100.
Definition round_table:specs:=[(strlit "htr_pbytes",heaped(fun _=>True)bytes_fee(fun _ _=>True))].
Lemma round_table_ok F:@specs_ok F round_table.
Proof. apply specs_cons;[exact(bytes_heaped F)|exact specs_nil]. Qed.
Lemma round_priced F(s:state 64 F):mapped s ->has_heap s ->QbT.Ybq s(loop_part YliB)round_fee.
Proof.
intros M H;refine(goes_work F round_table 20 _ s[]_(round_table_ok F)M(Yhsa s)_).
intros w W;pose proof(proj1(YkYw s w W)H)as Hw.
let v:=eval vm_compute in(loop_part YliB)in change(loop_part YliB)with v.
unfold round_table,round_fee;hwalk;try assumption;unfold bytes_fee in*;unfold after in*;try lia.
Qed.
End QexN.
Module QexO.
Import Base Classical.
Import lemmas.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QJ QN QT QQ.
Import Parameters SourceSemantics.
Import Qa97.
Local Opaque Yi evaluate Yh.
Import Qcg.
Import panProps.
Import QdH.
Open Scope N_scope.
Import Qdtz QduM QaIw QU QaP Qfj Qhu Qaa.
Local Opaque evaluate Yi.
  Lemma YmxL {F} (s t:state 64 F)txs n i r:mapped s ->Ya s(strlit "txs")txs ->Ya s(strlit "i")(n2w i)->w2n txs+16*n+32*n<=2952790016 ->i<n ->evaluate(Yc8j Transactions,s)=(r,t)->(r=None \/r=Some panSem.Continue)->n-i<=5242880.
Proof.
intros M T I Room Less Run A.
assert(D:memaddrs s(Ynm txs i)).
{ destruct(eval s(panLang.Load One Yc8h))eqn:R.
- cbn[eval]in R;rewrite(Yc8o s txs i T I)in R.
cbn[ValWord mem_load mem_load_f]in R.
destruct(is_wf_shape _ _)in R;try discriminate;destruct(classical_dec _)in R;[assumption|discriminate].
- unfold Yc8j in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body Yc8i QaY.discard extra.OPT_MMAP]in Run.
destruct(eval s(panLang.Load One Yc8g));rewrite ?R in Run;cbn[option.OPTION_BIND]in Run;destruct A as[->| ->];discriminate. }
rewrite(proj2 M)in D;pose proof(proj1(YDy _ D))as Lo.
unfold Ynm in Lo;rewrite Yq in Lo by(change(dimword 64)with 18446744073709551616;lia).
unfold sourceBase in Lo;lia.
Qed.
End QexO.
Module QexP.
Import Base Classical.
Import lemmas.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qav QJ QN QT QQ.
Import Parameters SourceSemantics.
Import Qa97 QG.
Local Opaque Yi evaluate Yh.
Import Qcz Qcg.
Import panProps.
Import Qac QdH.
Open Scope N_scope.
Import Qdu0 Qdtz QduM QaIw QaIz QU Qdo Qbn Qao QaP QduN QexN QexO.
Definition fits {F}(start:state 64 F):=exists head n txs,reached QG.entry_call start Yc8y head/\count n head/\ n<=7864320/\ Ya head(strlit "txs")txs/\w2n txs+16*n+32*n<=2952790016.
Lemma YmxM {F} (head s:state 64 F)txs:mapped head ->Ya head(strlit "txs")txs ->reached YNA head YNA s ->Ya s(strlit "txs")txs.
Proof.
intros M Seed R.
set(g:=Yc8f "ntx"). set(b:=Yc8j Transactions).
change(reached(While g b)head YNA s)in R.
assert(I:forall q v,reached(While g b)head q v ->(q=While g b/\Ya v(strlit "txs")txs) \/no_hash q=true).
{ intros q v P;induction P as[|p x q v P IH Step];[left;auto|].
pose proof(path_mapped _ _ _ _ M P)as Mx.
destruct IH as[(-> &T)|Ex];[|right;exact(Yy5 _ _ hash_exclusions _ _ _ _(proj1 Mx)Step Ex)].
inversion Step;subst;[right;vm_compute;reflexivity|left;split;[reflexivity|]].
pose proof(YhI(strlit "txs")b 0 eq_refl(dec_clock x)txs T)as C.
match goal with E:evaluate(b,_)=(?r,_),K:?r=None \/_|- _=>rewrite E in C;destruct K as[->| ->];try contradiction;rewrite(proj1 WORD_ADD_0)in C;exact C end. }
destruct(I _ _ R)as[(_&Q)|Q];[exact Q|unfold no_hash in Q;vm_compute in Q;discriminate].
Qed.
Definition fee:=YA YNA+(YA YNA+round_fee)*5242880.
Theorem tx_priced {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->fits start ->YbZ QG.entry_call start YNA fee.
Proof.
intros M Base(head&n&txs&Site&Init&Bound&Txs&Room)s r t k At Map Run Good W.
assert(Cap:n<=2^32)by(change(2^32)with 4294967296;lia).
destruct(YckA head s n(path_mapped _ _ _ _ M Site)Cap Init(Ylh5 _ _ _(proj1 M)Site At))as(Ns&j&Le&I).
set(g:=Yc8f "ntx"). set(b:=Yc8j Transactions).
unfold fee;eapply N.le_trans.
- refine(Yos YA g b(fun x l=>reached QG.entry_call start YNA x/\ Ya x(strlit "ntx")(n2w n) /\exists i,i<=n/\l=N.min 5242880(n-i) /\Ya x(strlit "i")(n2w i))round_fee _(N.min 5242880(n-j))s r t(conj At(conj Ns(ex_intro _ j(conj Le(conj eq_refl I)))))Run Good k W).
intros x l w z y(Here&Nw&i&Lt& -> &Ix)G V L Step NT;split.
+intros h H;exact(round_priced F(dec_clock x) (path_mapped _ _ _ _ M Here) (Ylh3 start x M Base Here)z y h Step NT H).
+assert(Again:z=None \/z=Some panSem.Continue ->exists m,m<N.min 5242880(n-i) /\reached QG.entry_call start YNA y/\ Ya y(strlit "ntx")(n2w n) /\exists j,j<=n/\m=N.min 5242880(n-j) /\Ya y(strlit "i")(n2w j)).
{ intro Active;destruct(next_count x y n i w z Cap Lt Nw Ix G V Step Active)as(D&N1&I1).
pose proof(YmxM head x txs(path_mapped _ _ _ _ M Site)Txs(Ylh5 _ _ _(proj1 M)Site Here))as T.
pose proof(YmxL(dec_clock x)y txs n i z(path_mapped _ _ _ _ M Here)T Ix Room D Step Active)as Space.
exists(N.min 5242880(n-(i+1)));split;[lia|split].
- change YNA with(While g b)in*;eapply reached_child;[exact Here|eapply while_next_run with(w:=w)(r:=z);eauto;lia].
- split;[exact N1|exists(i+1);split;[lia|auto]]. }
destruct z as[o|];[destruct o|];try solve[apply Again;auto].
all:pose proof(Yc8l x _ i n w Lt Cap Ix Nw G V);lia.
- apply N.add_le_mono_l,N.mul_le_mono_l;lia.
Qed.
End QexP.
Module QexQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp QaHr QaI6 Qdc QaI7 QaI9 QaIA QaIG QaHx QaHt QaHv QaI4 QaIK QaID QaIF QaI8 QaIJ QaIL QaIM QaIN QaIO QaIP QaIQ QaHy QaIS QaIT QaIV QaIU QaIW QaIZ Q1U QaGe QaGf QaGg.
Import QaIb QaIc QaGh QaIa QaId QaIe QaIf QaIg QaIh QaGw QaIi QaGs QaIj QaIk QaIU QaIm QaIn QaIo QaIp QaIq QaIr QaIV QaIs QaIL QaIt QaIu QaIv QaIR QaIQ QaIw QaIP Qhu QaIx.
  Definition YmxN(n:N) (o:N ->N):=(forall j,j<n ->o j<=o(j+1)) /\o n<=2^32.
Definition sliced(mem:word 64->word_lab 64)txs(o:N ->N)n:=forall j,j<n ->mem(Ynm txs j)=panSem.Word(n2w(o(j+1)-o j)).
Definition YmxO(mem:word 64->word_lab 64)txs n:=exists o,YmxN n o/\sliced mem txs o n.
Lemma YmxP n o j k:YmxN n o ->j<=k ->k<=n ->o j<=o k.
Proof.
intros(Up&_)A B;revert B;induction k as[|k IH]using N.peano_ind;intro B;[replace j with 0 by lia;lia|].
destruct(N.eq_dec j(N.succ k))as[->|Ne];[lia|].
specialize(IH ltac:(lia)ltac:(lia));specialize(Up k ltac:(lia));rewrite<-N.add_1_r;lia.
Qed.
Lemma YmxQ mem txs n:YmxO mem txs n ->Yc8n mem txs n.
Proof.
intros(o&St&Cells)j J;exists(o(j+1)-o j);split;[|exact(Cells j J)].
pose proof(YmxP n o(j+1)n St ltac:(lia)ltac:(lia));pose proof(proj2 St);lia.
Qed.
Lemma YmxR mem mem' txs n:YmxO mem txs n ->(forall j,j<n ->mem'(Ynm txs j)=mem(Ynm txs j)) ->YmxO mem' txs n.
Proof. intros(o&St&Cells)K;exists o;split;[exact St|intros j J;rewrite K by exact J;exact(Cells j J)]. Qed.
End QexQ.
Module QexR.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QT QN QdH QdKY QJ QaM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbM.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaP QeQ QbM QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ.
Import QnR Q8A IRBackCapDecoderItems QdIy QdJX.
Import QdJY QJ Qcz Qcg QdJv QeC QduJ.
Import QexJ QduK QexK.
  Definition per_tree m:N:=450000+29000*m.
Lemma YmxS a b(x:word 64):copy_price[a;b;panSem.Val(Word x)]<=38+96*(w2n x/8+7).
Proof. exact(Ylhx 38 96 _ _(N.le_refl _)). Qed.
Lemma YmxT a(x:word 64):Y1k[a;panSem.Val(Word x)]<=36+65*(w2n x/8+7).
Proof. exact(Ylhx 36 65 _ _(N.le_refl _)). Qed.
Ltac lines:=repeat match goal with|H:?k<=copy_price[?a;?b;panSem.Val(Word ?x)] |- _=>pose proof(N.le_trans _ _ _ H(YmxS a b x));clear H|H:?k<=Y1k[?a;panSem.Val(Word ?x)] |- _=>pose proof(N.le_trans _ _ _ H(YmxT a x));clear H end.
Ltac fit_sizes:=match goal with L:rounding[panSem.Val(Word ?n)] (panSem.Val(Word ?d)),S:wordLang.word_sh ast.Lsl(n2w 1) (w2n ?d)=Some ?s,T:space ?a+w2n(?s*n2w 32)%w<=space ?b|- _=>destruct(YmxE n d s a b L S T)as(?Ld& ?Ln& (?Sl& ?Sh) & ?Bound& ?Vn& ?Vr)end.
Theorem small_tree_heaped F m:@spec_ok F(strlit "merkleize") (heaped(YmxB m) (per_tree m) (fun _ _=>True)).
Proof.
apply(body_ok F YmxC 40 _ _ _ _ _(YmxD F)Ylhs eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[l]|?|? ?] [|[[o]|?|? ?] [|? ?]]]]];try discriminate Sh;try contradiction;destruct G as((Gn&Gl) &Len).
unfold guestFn_merkleize;open_step;unfold YmxC;twalk;try solve[apply Hx;unfold after,per_tree in*;lia].
all:try assumption.
all:short.
all:try solve[apply Hx;unfold after,per_tree in*;lia].
all:try solve[apply Hr;[unfold after,per_tree in*;lia|exact Logic.I]].
all:fit_sizes.
all:try solve[unfold QA0.fits,YkQE;cbn[List.rev List.app];unfold wrap;lia].
all:lines.
all:try solve[apply Hx;unfold after,per_tree in*;lia].
assert(Tg:w2n w2<=28)by(destruct H8 as[E|E];injection E as ->;[exact(proj1 H0)|exact Ld]).
match goal with|- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(Ye2(fun l' _ a=>exists cur:word 64,l'=(strlit "cur",ValWord cur)::base/\1<=w2n cur<=w2n w4/\a+14000*w2n cur<=5000+700*m+14000*w2n w4))end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l' u a(cur& -> &Cu&Ac);reduce;split;[apply Hx;unfold after,per_tree;lia|split;intro Gc].
- apply Ytt in Gc;rewrite less_small in Gc by(change(2^28)with 268435456;first[lia|change(w2n(n2w 1:word 64))with 1;lia]);change(w2n(n2w 1:word 64))with 1 in Gc;apply N.ltb_lt in Gc.
twalk;try solve[apply Hx;unfold after,per_tree in*;lia].
all:match goal with R:wordLang.word_sh ast.Lsr _ _=Some ?h|- _=>pose proof(Ylhw _ _ R)as Hf;rename h into hf end.
all:assert(Hb:1<=w2n hf/\2*w2n hf<=w2n cur)by(rewrite Hf;pose proof(N.div_mod(w2n cur)2 ltac:(discriminate));pose proof(N.mod_lt(w2n cur)2 ltac:(discriminate));lia).
match goal with|- goes _ _ _(_::?base)_ ?a0 _ _ _ _=>set(st:=a0);apply(Ye2(fun l' _ a=>exists j:word 64,l'=(strlit "j",ValWord j)::base/\w2n j<=w2n hf/\a<=st+13700*w2n j))end.
{ eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;lia]. }
assert(Bs:st<=a+100)by(unfold st,after;lia);clearbody st.
intros l2 u2 a2(j& -> &Lj&Aj);reduce;split;[apply Hx;unfold after,per_tree;lia|split;intro Gj].
+apply Ytt in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_lt in Gj.
twalk;unfold Ylho in*;try solve[apply Hx;unfold after,per_tree in*;lia].
eexists;split;[reflexivity|rewrite YMP by(unfold wrap;lia);unfold after;lia].
+apply YyW in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_ge in Gj.
twalk;try solve[apply Hx;unfold after,per_tree in*;lia].
eexists;split;[reflexivity|unfold after;lia].
- clear Gc;assert(Ac':a<=19000+28700*m)by lia;clear Ac.
twalk;try solve[apply Hx;unfold after,per_tree in*;lia].
match goal with|- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(Ye2(fun l' _ a=>exists d:word 64,l'=(strlit "d",ValWord d)::base/\w2n d<=28/\a<=19100+28700*m+13800*w2n d))end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l2 u2 a2(d& -> &Lj&Aj);reduce;split;[apply Hx;unfold after,per_tree;lia|split;intro Gj].
+apply Ytt in Gj;rewrite less_small in Gj by(change(2^28)with 268435456;lia);apply N.ltb_lt in Gj.
twalk;unfold Ylho in*;try solve[apply Hx;unfold after,per_tree in*;lia].
eexists;split;[reflexivity|rewrite YMP by(unfold wrap;lia);unfold after;lia].
+twalk;short;try solve[apply Hx;unfold after,per_tree in*;lia].
all:apply Hr;[unfold after,per_tree in*;lia|exact Logic.I].
Qed.
Theorem small_tree_held F m:@spec_ok F(strlit "merkleize") (held(YmxB m) (per_tree m) (fun _ _=>True)).
Proof. exact(Ylha F _ _ _ _ _ _ _ Ylhs ltac:(vm_compute;reflexivity) (small_tree_heaped F m)). Qed.
Definition row_spec:spec:=fun vs=>held Ylht(per_tree(row_n vs)) (fun _ _=>True)vs.
Lemma row_sound F:@spec_ok F(strlit "merkleize")row_spec.
Proof.
intros ps b sh D s w vs kx kr M W L Sh(G&H&X&R).
apply(small_tree_held F(row_n vs)ps b sh D s w vs kx kr M W L Sh).
split;[split;[exact G|]|exact(conj H(conj X R))].
destruct vs as[|p[|[[n]|?|? ?] [|[[l]|?|? ?] [|o[|? ?]]]]];try contradiction;apply N.le_refl.
Qed.
End QexR.
Module QexS.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QT QN QdH QaZ QdKY QJ QaM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbM.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaP QeQ QbM QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ.
Import QnR Q8A IRBackCapDecoderItems QdIy QdJX.
Import QdJY QJ Qcz Qcg QdJv QeC QduJ QduK.
  Import QduL QexK QexR.
  Definition progress_table:specs:=[(strlit "heap_mark",held(fun _=>True)100(fun _ _=>True));(strlit "alloc",Ylhb);(strlit "merkleize",QexR.row_spec); (strlit "memcpy",guarded QA0.fits copy_price YkQF);(strlit "memzero",guarded QA0.fits Y1k(fun _ _=>True));(strlit "sha256_pair",Ye4 Ylho);(strlit "heap_release",Ye4 5)].
Lemma progress_table_ok F:@specs_ok F progress_table.
Proof.
unfold progress_table;repeat(apply specs_cons;[|]);[exact(Ylhn F)|exact(Ylhc F)|exact(QexR.row_sound F)|exact(YkQI F)|exact(YkQJ F)|exact(pair_flat F)|exact(Ylhq F)|exact specs_nil].
Qed.
Definition progress_fee(n:N):N:=8000000+29000*n.
Definition YmxU(vs:list(panSem.v 64)):N:=match vs with panSem.Val(Word _)::panSem.Val(Word n)::_=>w2n n|_=>0 end.
Definition YmxV:spec:=fun vs=>heaped Yli3(progress_fee(YmxU vs)) (fun _ _=>True)vs.
  Definition rounds_at(n:word 64) (base:env) (h:N) (l:env) (w:world) (a:N):Prop:=exists(k:N) (off size kw:word 64),l=(strlit "size",ValWord size)::(strlit "off",ValWord off)::(strlit "k",ValWord kw)::base/\k<=15/\w2n kw=k/\w2n size=4^k/\3*w2n off+1=4^k/\YkYu w/\a<=h+500000*k+29000*w2n off/\a<=h+500000*k+29000*w2n n.
Theorem progress_heaped F:@spec_ok F(strlit "merkleize_progressive")YmxV.
Proof.
apply(body_ok F progress_table 40 _ _ _ _ _(progress_table_ok F)Yli4 eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[o]|?|? ?] [|? ?]]]];try discriminate Sh;try contradiction;unfold Yli3,few in G;cbn[YmxU]in Hx,Hr.
unfold guestFn_merkleize_progressive;open_step;unfold progress_table;twalk;try assumption;try solve[apply Hx;unfold after,progress_fee in*;lia].
match goal with|- goes _ _ _(_::_::_::?base)_ _ _ _ _ _=>apply(Ye2(rounds_at n base 1000))end.
{ exists 0,(n2w 0),(n2w 1),(n2w 0);split;[reflexivity|change(w2n(n2w 0:word 64))with 0;change(w2n(n2w 1:word 64))with 1;change(4^0)with 1;repeat split;try assumption;try lia;unfold after;lia]. }
intros l' u a(r0&off&size&kw& -> &Lk&Vk&Vs&Vo&Hu&Ao&Ak);reduce;split;[apply Hx;unfold after,progress_fee in*;lia|split;intro Gc].
- apply Ytt in Gc;cbn[word_cmp]in Gc;rewrite YpD in Gc;apply N.ltb_lt in Gc.
assert(K14:r0<=14)by(destruct(N.eq_dec r0 15)as[->|];[change(4^15)with 1073741824 in Vo;lia|lia]).
assert(Z28:w2n size<=2^28)by(rewrite Vs;change(2^28)with(4^14);apply N.pow_le_mono_r;lia).
assert(Vc:w2n(n-off)%w=w2n n-w2n off)by(apply sub_value;lia).
assert(Next:4^(r0+1)=4*4^r0)by(rewrite N.pow_add_r;change(4^1)with 4;lia).
pose proof Z28 as Z28';change(2^28)with 268435456 in Z28'.
unfold QexR.row_spec;twalk;try assumption;unfold Ylht,per_tree in*;cbn[row_n]in*;try match goal with|H:(if word_cmp Lower _ _ then n2w 1 else n2w 0) <>n2w 0|- _=>apply Ytt in H;cbn[word_cmp]in H;rewrite YpD in H;apply N.ltb_lt in H|H:(if word_cmp Lower _ _ then n2w 1 else n2w 0) =n2w 0|- _=>apply YyW in H;cbn[word_cmp]in H;rewrite YpD in H;apply N.ltb_ge in H|H:word_cmp Lower _ _=true|- _=>cbn[word_cmp]in H;rewrite YpD in H;apply N.ltb_lt in H|H:word_cmp Lower _ _=false|- _=>cbn[word_cmp]in H;rewrite YpD in H;apply N.ltb_ge in H end;try solve[apply Hx;unfold after,progress_fee in*;lia];try solve[split;change(2^28)with 268435456;lia].
all:match goal with R:wordLang.word_sh ast.Lsl _ _=Some ?r|- _=>pose proof(Yli5 _ r Z28 R)as Vr;eexists(r0+1),_,r,_ end.
all:split;[reflexivity|].
all:rewrite YMP by(unfold wrap;lia);rewrite sum_value by(change wrap with 18446744073709551616;lia).
all:repeat split;first[assumption|unfold after;lia|shown;fail].
- clear Gc;assert(Ak':a<=7505000+29000*w2n n)by lia;clear Ak;twalk;brief;try solve[apply Hx;unfold after,progress_fee in*;lia].
match goal with|- goes _ _ _((_,_)::(_,_)::(_,_)::?base)_ _ _ _ _ _=>apply(Ye2(fun l2 _ a2=>exists c:word 64,l2=(strlit "size",ValWord size)::(strlit "off",ValWord off)::(strlit "k",ValWord c)::base/\w2n c<=15/\a2+13700*w2n c<=7506000+29000*w2n n+13700*15))end.
{ eexists;split;[reflexivity|unfold after;lia]. }
intros l2 u2 a2(c& -> &Lc&Ac);reduce;split;[apply Hx;unfold after,progress_fee;lia|split;intro Gj].
+apply Ytt in Gj;cbn[word_cmp]in Gj;assert(Pc:1<=w2n c)by(destruct(N.eq_dec(w2n c)0)as[e|];[exfalso;assert(c=n2w 0)by(rewrite<-(n2w_w2n c),e;reflexivity);subst c;vm_compute in Gj;discriminate Gj|lia]).
twalk;unfold Ylho in*;try solve[apply Hx;unfold after,progress_fee in*;lia].
eexists;split;[reflexivity|rewrite sub_value by(change(w2n(n2w 1:word 64))with 1;lia);change(w2n(n2w 1:word 64))with 1;unfold after;lia].
+twalk;brief;try solve[apply Hx;unfold after,progress_fee in*;lia].
all:apply Hr;[unfold after,progress_fee in*;lia|exact Logic.I].
Qed.
End QexS.
Module QexT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QT QN QdH QdKY QJ QaM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QN QbM.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import Qgr QN QT QJ QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qsy Qa2 Qem.
Import Qfl.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QduH QaP QeQ QbM QT QN Qds Qg3 QrN QA0 QBr QCE QDr QdJK QdJJ.
Import QnR Q8A IRBackCapDecoderItems QdIy QdJX.
Import QdJY QJ Qcz Qcg QeC QduJ QduK.
  Import QduL.
Import QexM QexN QexR QexS.
Definition pack_table:specs:=[(strlit "alloc",Ylhb);(strlit "memcpy",guarded QA0.fits copy_price YkQF);(strlit "memzero",guarded QA0.fits Y1k(fun _ _=>True))].
Lemma pack_table_ok F:@specs_ok F pack_table.
Proof. unfold pack_table;repeat(apply specs_cons;[|]);[exact(Ylhc F)|exact(YkQI F)|exact(YkQJ F)|exact specs_nil]. Qed.
Definition pack_fee(n:N):N:=3000+12*n.
Definition YmxW(vs:list(panSem.v 64)):N:=match vs with panSem.Val(Word _)::panSem.Val(Word n)::_=>w2n n|_=>0 end.
Definition YmxX(vs:list(panSem.v 64)):Prop:=YmxW vs<=2^32.
Definition YmxY(vs:list(panSem.v 64)) (v:panSem.v 64):Prop:=match v with panSem.RStruct[panSem.Val(Word _);panSem.Val(Word c)]=>w2n c<=few/\32*w2n c<=YmxW vs+31|_=>False end.
Definition YmxZ:spec:=fun vs=>heaped YmxX(pack_fee(YmxW vs))YmxY vs.
Definition Ymxa:spec:=fun vs=>held YmxX(pack_fee(YmxW vs))YmxY vs.
Lemma Ymxb(n r:word 64):w2n n<=2^32 ->wordLang.word_sh ast.Lsr(n+n2w 31)%w 5=Some r ->32*w2n r<=w2n n+31.
Proof.
intros B Sh;change(2^32)with 4294967296 in B;unfold wordLang.word_sh in Sh;destruct(andb(negb _)_);[discriminate Sh|];injection Sh as<-.
rewrite w2n_lsr,YMP by(change(w2n(n2w 31:word 64))with 31;unfold wrap;lia);change(w2n(n2w 31:word 64))with 31;change(2^5)with 32.
apply N.Div0.mul_div_le.
Qed.
Lemma clear_pad a(n r:word 64):wordLang.word_sh ast.Lsr(n+n2w 31)%w 5=Some r ->Y1k[a;panSem.Val(Word(r*n2w 32-n)%w)]<=686.
Proof. intro Sh;exact(Ylhx 36 65 _ 31(YmxF _ _ Sh)). Qed.
Theorem pack_heaped F:@spec_ok F(strlit "pack_bytes")YmxZ.
Proof.
apply(body_ok F pack_table 20 _ _ _ _ _(pack_table_ok F)Yli9 eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;unfold YmxX in G;cbn[YmxW]in*;pose proof G as G';change(2^32)with 4294967296 in G'.
unfold guestFn_pack_bytes;open_step;unfold pack_table;twalk;try assumption;try match goal with R:wordLang.word_sh ast.Lsr _ _=Some ?r|- _=>pose proof(YmxF n r R)as Width;pose proof(Ymxb n r G R)as Count end;try solve[unfold QA0.fits,YkQE;cbn[List.rev List.app];unfold wrap;lia];try match goal with R:wordLang.word_sh ast.Lsr _ _=Some ?r,H:?k<=Y1k[?a;_] |- _=>pose proof(N.le_trans _ _ _ H(clear_pad a n r R));clear H end;lines;try solve[apply Hx;unfold after,pack_fee in*;lia].
all:apply Hr;[unfold after,pack_fee in*;lia|unfold YmxY,ValWord;split;[eapply chunk_count;eassumption|exact Count]].
Qed.
Theorem pack_held F:@spec_ok F(strlit "pack_bytes")Ymxa.
Proof.
intros ps b sh D s w vs kx kr M W L Sh H.
refine(Ylha F _ _ _ _ _ _ _ Yli9 ltac:(vm_compute;reflexivity)_ ps b sh D s w vs kx kr M W L Sh(_:held(fun x=>x=vs) (pack_fee(YmxW vs))YmxY vs w kx kr)).
- intros ps' b' sh' D' s' w' vs' kx' kr' M' W' L' Sh' (-> &H').
destruct H as(G&_);exact(pack_heaped F ps' b' sh' D' s' w' vs kx' kr' M' W' L' Sh' (conj G H')).
- destruct H as(_&H);exact(conj eq_refl H).
Qed.
  Definition list_table:specs:=[(strlit "merkleize_progressive",YmxV);(strlit "mix_in_length",Ye4 15000)].
Lemma list_table_ok F:@specs_ok F list_table.
Proof. unfold list_table;repeat(apply specs_cons;[|]);[exact(QexS.progress_heaped F)|exact(YmxK F)|exact specs_nil]. Qed.
Definition list_fee(n:N):N:=8050000+29000*n.
Definition Ymxc:spec:=fun vs=>heaped Yli3(list_fee(YmxU vs)) (fun _ _=>True)vs.
Ltac hwalk:=repeat first[progress twalk|progress unfold heaped,YmxV,Ymxc,Ymxa;cbn[YmxU YmxW]].
Theorem list_heaped F:@spec_ok F(strlit "htr_plist_chunks")Ymxc.
Proof.
apply(body_ok F list_table 20 _ _ _ _ _(list_table_ok F)list_lookup eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[l]|?|? ?] [|[[o]|?|? ?] [|? ?]]]]];try discriminate Sh;try contradiction;unfold Yli3 in G;cbn[YmxU]in Hx,Hr.
unfold guestFn_htr_plist_chunks;open_step;unfold list_table;hwalk;try assumption;unfold progress_fee in*;try solve[apply Hx;unfold after,list_fee in*;lia].
all:apply Hr;[unfold after,list_fee in*;lia|exact Logic.I].
Qed.
Definition bytes_table:specs:=[(strlit "heap_mark",held(fun _=>True)100(fun _ _=>True));(strlit "pack_bytes",Ymxa); (strlit "htr_plist_chunks",Ymxc);(strlit "heap_release",Ye4 5)].
Lemma bytes_table_ok F:@specs_ok F bytes_table.
Proof. unfold bytes_table;repeat(apply specs_cons;[|]);[exact(Ylhn F)|exact(pack_held F)|exact(list_heaped F)|exact(Ylhq F)|exact specs_nil]. Qed.
Definition bytes_fee(n:N):N:=8200000+1000*n.
Definition Ymxd:spec:=fun vs=>heaped YmxX(bytes_fee(YmxW vs)) (fun _ _=>True)vs.
Theorem bytes_heaped F:@spec_ok F(strlit "htr_pbytes")Ymxd.
Proof.
apply(body_ok F bytes_table 20 _ _ _ _ _(bytes_table_ok F)bytes_lookup eq_refl);intros vs w kx kr Sh(G&Hw&Hx&Hr).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[o]|?|? ?] [|? ?]]]];try discriminate Sh;cbn[YmxW]in Hx,Hr.
unfold guestFn_htr_pbytes;open_step;unfold bytes_table;hwalk;try assumption;try match goal with H:YmxY _(panSem.RStruct ?l) |- _=>destruct l as[|[[b]|?|? ?][|[[c]|?|? ?][|? ?]]];try contradiction;destruct H as(Few&Count);cbn[YmxW]in Count end;unfold list_fee in*;try match goal with C:32*w2n ?c<=_,H:?k<=8050000+29000*_|- _=>change(k<=8050000+29000*w2n c)in H end;unfold pack_fee in*;try solve[apply Hx;unfold after,bytes_fee in*;lia];try exact Few.
all:try solve[apply Hr;[unfold after,bytes_fee in*;lia|exact Logic.I]].
all:shown;fail.
Qed.
End QexT.
Module QexU.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav Qaq QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX QZ Qa2 Qa7 Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaS Qg2 QtU Qpy QY QiP.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import Qd0 Qf0 QaS Qac QaQ QaY QaZ Qaa QU QbC.
Import asm.
Import QxR Qdd.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Qaa Qdo Q3a Q2t Qd0 Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp Qqp Qfd QaHr QaI6 Qdc QaI7 QaI9 QaIA QaIG QaHx QaHs QaHt QaHv QaI4 QaIK QaID QaIF QaI8 QaIJ QaIL QaIM QaIN QaIO QaIP QaIQ QaHy Qdo QaIS QaIT QaIV QaIU QaIW QaIZ Q1U QaGe QaGf QaGg.
Import QaIb QaIc QaGh QaIa QaId QaIe QaIf QaIg QaIh QaGw QaIi QaGs QaIj QaIk QaIU QaIm QaIn QaIo QaIp QaIq QaIr QaIV QaIs QaIL QaIt QaIu QaIv QaIR QaIQ Qao Qay QaIw QaIP Qhu.
Import Base Classical.
Import lemmas.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qav QJ QN QT QQ.
Import Parameters SourceSemantics.
Import Qa97 QG.
Local Opaque Yi evaluate Yh.
Import QbT Qay Qcz Qcg.
Import panProps.
Import QY Qac QdH.
Open Scope N_scope.
Import Qdu0 Qdtz QduM QaIw QaIz QU Qdo Qao QaP QduN QexN QexO QbM Qay Qk9 Qa8 QexP QaIx QexQ QexT QduJ Qro QnS Qg3 Qds QdJv.
Local Opaque Yi evaluate.
    Lemma budget_loop {F} g body(inv:state 64 F ->N ->Prop)c: (forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->exists p,p<=n/\(forall k,source_work YA body(dec_clock s)=Some k ->YA(While g body)+k<=p) /\ match r with None|Some panSem.Continue=>exists m,p+m<=n/\inv u m|_=>True end) ->YA(While g body)=c ->forall s n r t,inv s n ->evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->forall k,source_work YA(While g body)s=Some k ->k<=c+n.
Proof.
intros Step C s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->n r t I E good k W.
rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as<-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as<-;lia|].
destruct(clock s=?0)eqn:T;[injection W as<-;lia|apply N.eqb_neq in T].
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as(p&Pn&Pay&Next).
destruct(Yaz YA body(dec_clock s))as[j J];specialize(Pay _ J).
rewrite<-YaO,J in W;pose proof(evaluate_clock _ _ _ _ B)as Time;change(clock u<=clock s-1)in Time.
destruct res as[res|];[destruct res|];cbn[Ykh]in W;try solve[injection W as<-;lia].
all:destruct Next as(m&Room&In);destruct(Yaz YA(While g body)u)as[h H];pose proof(IH(clock u)ltac:(lia)u eq_refl m _ _ In E good _ H);rewrite H in W;injection W as<-;lia.
Qed.
Definition round_flat:N:=8201000.
Lemma Ymxe {F}(s:state 64 F)txs j l:mapped s ->has_heap s ->Ya s(strlit "txs")txs ->Ya s(strlit "i")(n2w j) ->memory s(Ynm txs j)=panSem.Word(n2w l) ->l<=2^32 ->QbT.Ybq s(Yc8i Transactions)(YA(Yc8i Transactions)+bytes_fee l).
Proof.
intros M H T I Cell Cap;unfold Yc8i,discard;apply YaX4;intros vs p ls sh A L.
cbn[extra.OPT_MMAP]in A;destruct(eval s(panLang.Load One Yc8g))as[v|],(eval s(panLang.Load One Yc8h))as[val|]eqn:Read,(eval s Yc6d)as[o|];try discriminate A.
injection A as<-;destruct(YgT _ _ _ Read)as(w& ->).
pose proof(YlY _ _ _ _(Yc8o s txs j T I)Read)as V;rewrite Cell in V;injection V as<-.
assert(D:FLOOKUP Yi(strlit "htr_pbytes")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_htr_pbytes,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(andb _ _)eqn:Ok;[|discriminate L];injection L as<- <- <-.
apply Bool.andb_true_iff in Ok as[_ Sh];apply bool_decide_spec in Sh.
destruct v as[[a]|?|? ?];try solve[inversion Sh as[|? ? ? ? Q3 _];cbn in Q3;discriminate Q3];destruct o as[[b]|?|? ?];try solve[inversion Sh as[|? ? ? ? _ Q1];inversion Q1 as[|? ? ? ? _ Q2];inversion Q2 as[|? ? ? ? Q3 _];cbn in Q3;discriminate Q3].
assert(Vl:w2n(n2w l:word 64)=l)by(rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Cap;lia);reflexivity).
intros r t k E Nt K;pose proof(YB4 F s)as W.
pose proof(bytes_heaped F _ _ _ D(set_locals _(dec_clock s))_[panSem.Val(Word a);panSem.Val(Word(n2w l));panSem.Val(Word b)] (fun k=>k<=bytes_fee l)(fun _ _ k=>k<=bytes_fee l)M W eq_refl eq_refl ltac:(unfold Ymxd,heaped,YmxX;cbn[YmxW];rewrite Vl;split;[exact Cap|split;[exact(proj1(YkYw _ _ W)H)|split;[auto|auto]]])r t k E Nt K)as Q.
destruct r as[[]|];try exact Q;destruct Q as(? &_&Q);exact Q.
Qed.
Lemma Ymxf {F}(s:state 64 F)txs j l:mapped s ->has_heap s ->Ya s(strlit "txs")txs ->Ya s(strlit "i")(n2w j) ->memory s(Ynm txs j)=panSem.Word(n2w l) ->l<=2^32 ->QbT.Ybq s(Yc8j Transactions)(round_flat+1000*l).
Proof.
intros M H T I Cell Cap r t k E Nt K.
pose proof(YGO(Yc8i Transactions)Yc6g _ 4 s M(Ymxe s txs j l M H T I Cell Cap) (@YdY F Ytj Ywd Yc6g 4 ltac:(vm_compute;reflexivity))r t k E Nt K)as Q.
change(YA(Yc8i Transactions))with(ltac:(let v:=eval vm_compute in(YA(Yc8i Transactions))in exact v))in Q.
unfold bytes_fee,round_flat in*;lia.
Qed.
Section Rows.
Context {F:Type} (head:state 64 F) (n:N) (txs roots scratch:word 64) (o:N ->N).
Let g:=Yc8f "ntx".
Let b:=Yc8j Transactions.
Hypothesis Mh:mapped head.
Hypothesis Cap:n<=2^32.
Hypothesis Floor:YaJ(w2n roots)(globals head).
Hypothesis Sc:FLOOKUP(globals head)(strlit "ssz_len_chunk")=Some(ValWord scratch).
Hypothesis Safe:w2n scratch+32<=dimword 64.
Hypothesis Low:0<n ->w2n scratch+32<=w2n txs.
Hypothesis Gap:w2n txs+16*n<=w2n roots.
Hypothesis Room:w2n roots+32*n<=2952790016.
Hypothesis St:YmxN n o.
Definition row(x:state 64 F)j:=Ya x(strlit "txs")txs/\Ya x(strlit "roots")roots/\Ya x(strlit "ntx")(n2w n) /\ j<=n/\Ya x(strlit "i")(n2w j) /\sliced(memory x)txs o n.
Lemma row_floor st:reached(While g b)head(Yc8i Transactions)st ->YaJ(w2n roots)(globals st) /\ FLOOKUP(globals st)(strlit "ssz_len_chunk")=Some(ValWord scratch).
Proof.
intro Path;change(reached(Yc8k Transactions)head(Yc8i Transactions)st)in Path;set(loop:=Yc8k Transactions)in Path;split.
- refine(Yom loop head _(proj1 Mh)_ Yc8a payload_dynamic_writers eq_refl eq_refl Floor _ st Path eq_refl).
intros q y args Visit Here;pose proof(YaR _ _(proj1 permanent_sponge_checks)loop head q y(proj1 Mh)eq_refl Visit)as Q.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Q.
- destruct length_path_checks as(_&Entries&_);rewrite(proj2(Yaf _ _ Entries loop head _ _(proj1 Mh)eq_refl Path));exact Sc.
Qed.
Lemma Ymxg x j w z y:reached(While g b)head(While g b)x ->row x j ->eval x g=Some(ValWord w) ->w<>n2w 0 ->0<clock x ->evaluate(b,dec_clock x)=(z,y) ->(z=None \/z=Some panSem.Continue) ->j<n/\row y(j+1).
Proof.
intros Site(T&R&Nw&Le&I&Cells)G V L Step Active.
destruct(next_count x y n j w z Cap Le Nw I G V Step Active)as(Less&N1&I1).
assert(z=None)as ->.
{ destruct Active as[->|E];[reflexivity|exfalso;pose proof(YfU b eq_refl _ _ _ Step)as Q;rewrite E in Q;exact Q]. }
assert(D:2952790016<dimword 64)by(vm_compute;reflexivity).
destruct(Ya5 _ _ _ _ Step)as(u&Call&Inc).
assert(Here:reached(While g b)head(Yc8i Transactions)(dec_clock x))by(eapply reached_child;[eapply reached_child;[exact Site|apply(while_body_run g b x w G V ltac:(lia))]|apply seq_left_run]).
destruct(row_floor _ Here)as((hp&H&Lo&Hi) &Key).
assert(Sizes:Yc8n(memory(dec_clock x))txs n)by(apply YmxQ;exists o;split;[exact St|exact Cells]).
pose proof(Yc8q Transactions(dec_clock x)u roots hp scratch j n(path_mapped _ _ _ _ Mh Here)H Hi Lo R I Less ltac:(lia)Key Safe(fun _=>ex_intro _ txs(conj T Sizes))Call)as Frame.
destruct(Yc5 _ _ _ _ Inc)as(v&_&Z).
pose proof(YhI(strlit "roots")b 0 eq_refl(dec_clock x)roots R)as Kr.
pose proof(YhI(strlit "txs")b 0 eq_refl(dec_clock x)txs T)as Kt.
rewrite Step,(proj1 WORD_ADD_0)in Kr,Kt.
split;[exact Less|]. split;[exact Kt|]. split;[exact Kr|]. split;[exact N1|]. split;[lia|]. split;[exact I1|].
intros k K;rewrite Z;change(memory u(Ynm txs k)=panSem.Word(n2w(o(k+1)-o k))).
specialize(Low ltac:(lia)).
assert(A:w2n(Ynm txs k)=w2n txs+(16*k+8))by(unfold Ynm;apply Yq;lia).
rewrite(Frame(Ynm txs k)ltac:(lia)ltac:(right;lia));exact(Cells k K).
Qed.
Lemma Ymxh x:(exists j,row head j) ->reached(While g b)head(While g b)x ->exists j,row x j.
Proof.
intros Seed R.
assert(A:forall q v,reached(While g b)head q v ->(q=While g b/\exists j,row v j) \/no_hash q=true).
{ intros q v P;induction P as[|p y q v P IH Step];[left;auto|].
pose proof(path_mapped _ _ _ _ Mh P)as My.
destruct IH as[(-> &j&Here)|Ex];[|right;exact(Yy5 _ _ hash_exclusions _ _ _ _(proj1 My)Step Ex)].
inversion Step;subst;[right;vm_compute;reflexivity|left;split;[reflexivity|]].
match goal with E:evaluate(b,_)=(?r,_),K:?r=None \/_,G:eval _ g=Some(ValWord ?w),V:?w<>_|- _=>exists(j+1);exact(proj2(Ymxg _ _ _ _ _ P Here G V ltac:(lia)E K))end. }
destruct(A _ _ R)as[(_&Q)|Q];[exact Q|unfold no_hash in Q;vm_compute in Q;discriminate].
Qed.
End Rows.
Definition spanned {F}(start:state 64 F):=exists head n txs roots scratch,reached QG.entry_call start Yc8y head/\count n head/\n<=7864320/\ Ya head(strlit "txs")txs/\Ya head(strlit "roots")roots/\YaJ(w2n roots)(globals head) /\ FLOOKUP(globals head)(strlit "ssz_len_chunk")=Some(ValWord scratch) /\w2n scratch+32<=dimword 64/\(0<n ->w2n scratch+32<=w2n txs) /\ w2n txs+16*n<=w2n roots/\w2n roots+32*n<=2952790016/\YmxO(memory head)txs n.
Definition fee:N:=47300000000000.
Theorem tx_priced {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->spanned start ->YbZ QG.entry_call start YNA fee.
Proof.
intros M Base(head&n&txs&roots&scratch&Site&Init&Bound&Txs&Roots&Floor&Sc&Safe&Low&Gap&Room&o&St&Cells)s r t k At Map Run Good W.
assert(Cap:n<=2^32)by(change(2^32)with 4294967296;lia).
pose proof(path_mapped _ _ _ _ M Site)as Mh.
set(g:=Yc8f "ntx"). set(b:=Yc8j Transactions).
pose proof(Ylh5 _ _ _(proj1 M)Site At)as Path;change(reached(While g b)head(While g b)s)in Path.
assert(Back:forall x,reached(While g b)head(While g b)x ->reached QG.entry_call start YNA x).
{ intros x P;refine(reached_trans _ _ _ _ _ _ Site _);eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact P]. }
assert(Seed:exists j,row n txs roots o head j)by(destruct Init as(Nw&j&Le&I);exists j;exact(conj Txs(conj Roots(conj Nw(conj Le(conj I Cells)))))).
destruct(Ymxh head n txs roots scratch o Mh Cap Floor Sc Safe Low Gap Room St s Seed Path)as(j0&Row0).
set(A:=round_flat+10).
pose(rest:=fun j=>N.min 5242880(n-j)*A+1000*(o n-o j)).
assert(Q:k<=YA(While g b)+rest j0).
{ refine(budget_loop g b(fun x m=>reached(While g b)head(While g b)x/\exists j,row n txs roots o x j/\m=rest j)_ _ eq_refl s(rest j0)r t(conj Path(ex_intro _ j0(conj Row0 eq_refl)))Run Good k W).
intros x m w z y(Here&j&Rx& ->)G V L Step NT;pose proof Rx as(T&R&Nw&Le&I&Cx).
pose proof(Yc8l x _ j n w Le Cap I Nw G V)as Less.
pose proof(YmxP n o j(j+1)St ltac:(lia)ltac:(lia))as O1;pose proof(YmxP n o(j+1)n St ltac:(lia)ltac:(lia))as O2;pose proof(proj2 St)as Top.
exists(A+1000*(o(j+1)-o j)).
split;[unfold rest;assert(1<=N.min 5242880(n-j))by lia;nia|split].
- intros h H;pose proof(Ymxf(dec_clock x)txs j(o(j+1)-o j)(path_mapped _ _ _ _ Mh Here)(Ylh3 start x M Base(Back x Here))T I(Cx j Less)ltac:(lia)z y h Step NT H)as C.
change(YA(While g b))with(ltac:(let v:=eval vm_compute in(YA(Yc8k Transactions))in exact v));unfold A;lia.
- assert(Again:z=None \/z=Some panSem.Continue ->exists m,A+1000*(o(j+1)-o j)+m<=rest j/\reached(While g b)head(While g b)y/\exists j',row n txs roots o y j' /\m=rest j').
{ intro Active;destruct(Ymxg head n txs roots scratch o Mh Cap Floor Sc Safe Low Gap Room St x j w z y Here Rx G V L Step Active)as(_&Ry).
pose proof(YmxL(dec_clock x)y txs n j z(path_mapped _ _ _ _ Mh Here)T I ltac:(lia)Less Step Active)as Space.
exists(rest(j+1));split;[unfold rest;rewrite !N.min_r by lia;replace(n-j)with(n-(j+1)+1)by lia;rewrite N.mul_add_distr_r;lia|].
split;[eapply reached_child;[exact Here|eapply while_next_run with(w:=w)(r:=z);eauto;lia]|exists(j+1);auto]. }
destruct z as[q|];[destruct q|];try exact Logic.I;apply Again;auto. }
refine(N.le_trans _ _ _ Q _);change(YA(While g b))with(ltac:(let v:=eval vm_compute in(YA(Yc8k Transactions))in exact v)).
unfold rest,fee;pose proof(proj2 St)as Top;change(2^32)with 4294967296 in Top.
pose proof(N.mul_le_mono_r _ _ A(N.le_min_l 5242880(n-j0)))as P;unfold A,round_flat in*;lia.
Qed.
End QexU.
Module QexV.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import extra.
Import Ast.
Import Base Classical.
Import words.
Import asm.
Import Parameters SourceSemantics.
Import QtK QaVq QaEf Qox QkG Qa4 QaS Qd0 QyP QdQ QT QU QN Qbg Qa8 Qa09 Qew QaEd QcQ QQ Qdo QaN Qay Qaa QdsX QaHh QaHi Qlw QbT Qu6 QbM QeQ Qao QaNO Qduz QdsY QJ Qaj QaEZ Qad Qae Qdv0 QaVr QexU QexI.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
  Definition short_rows {F}(s:state 64 F)(arr:word 64)(count:N):Prop:=forall i,i<count ->exists n,memory s(YmG arr(n2w i)+n2w 8)%w=panSem.Word n/\w2n n<=row_width.
Lemma Ymxi {F}(s t:state 64 F)(arr:word 64)(top count:N):w2n arr+16*count<=top ->top<dimword 64 ->short_rows s arr count -> (forall a,w2n arr<=w2n a ->w2n a+8<=top ->memory t a=memory s a) ->short_rows t arr count.
Proof.
intros Fits Top Rows Keep i I;destruct(Rows i I)as(n&Cell&Small);exists n;split;[|exact Small].
rewrite Keep;[exact Cell| |];rewrite(proj2(YAm arr i 8)),Yq by lia;lia.
Qed.
Definition row_loop:prog 64:=While(fst YAj)(snd YAj).
Definition loop_step:N:=Eval vm_compute in YA row_loop.
Definition Ymxj:N:=loop_step+QdsW.row_price.
Definition row_fee:N:=loop_step+Ymx7.
Lemma Ymxk:YA row_loop=loop_step.
Proof. vm_compute;reflexivity. Qed.
Theorem Ymxl {F}(s:state 64 F)tab keys nodes order cap total arr st pad out:mapped s ->Yckn s tab keys nodes order cap 0(Ycku arr total) ->YaJ(w2n order+(cap+1)*8)(globals s) ->sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->total<dimword 64 ->Ya s(strlit "i")(n2w 0) ->Ya s(strlit "n")(n2w total) ->Ya s(strlit "t")tab ->Ya s(strlit "slice_arr")arr ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad -> (0<total ->w2n st+200<=w2n arr/\w2n pad+136<=w2n arr/\w2n out+32<=w2n arr) ->w2n out+39<=w2n tab ->w2n arr+16*total<=w2n tab ->2*total+2<=cap ->cap<dimword 64 ->short_rows s arr total ->Ybq s row_loop(loop_step+(Ymxj+total*row_fee)).
Proof.
intros M Index Heap Low An Ao Big Zero N T Arr St Pad Out As Ap Sep KeyFit Fits Room Cap Rows.
set(owns:=Ycku arr total)in*.
set(Inv:=fun(z:state 64 F)i=>mapped z/\Yckn z tab keys nodes order cap i owns/\ YaJ(w2n order+(cap+1)*8)(globals z) /\ Ya z(strlit "i")(n2w i) /\Ya z(strlit "n")(n2w total) /\ Ya z(strlit "t")tab/\Ya z(strlit "slice_arr")arr/\ FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord st) /\ FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord pad) /\ FLOOKUP(globals z)(strlit "mpt_hash_scratch")=Some(ValWord out) /\ short_rows z arr total).
assert(Start:Inv s 0)by(unfold Inv;repeat first[assumption|split]).
intros r t k E Nt W.
refine(budget_loop(fst YAj)(snd YAj)(fun z b=>exists i,i<=total/\Inv z i/\b=Ymxj+(total-i)*row_fee)loop_step _ Ymxk s _ r t _ E Nt k W).
2:{ exists 0;split;[lia|split;[exact Start|rewrite N.sub_0_r;reflexivity]]. }
clear r t k E Nt W;intros z b v r u(i&Li& (Map&Idx&H&Ix&Nn&Tz&Az&Ks&Kp&Ko&Descs) & ->)G NZ Clock R Nt.
assert(Lt:i<total).
{ destruct(lower_true z(strlit "i")(Var Local(strlit "n"))v G NZ)as(j&n&J&W&Hlt).
unfold Ya in Ix,J,Nn;change(FLOOKUP(locals z)(strlit "n")=Some(ValWord n))in W.
rewrite Ix in J;rewrite Nn in W;injection J as<-;injection W as<-.
rewrite !w2n_n2w,!N.mod_small in Hlt by lia;exact Hlt. }
assert(Split:(total-i)*row_fee=row_fee+(total-(i+1))*row_fee)by(replace(total-i)with(1+(total-(i+1)))by lia;rewrite N.mul_add_distr_r,N.mul_1_l;reflexivity).
change(While(fst YAj)(snd YAj))with row_loop;rewrite Ymxk.
destruct r as[r|].
- exists Ymxj;split;[apply N.le_add_r|split].
+intros k K;apply N.add_le_mono_l;exact(QdsW.row_work F(dec_clock z)_ u k Map R Nt K).
+pose proof(YfU(snd YAj)eq_refl _ _ _ R)as Flow;destruct r;try exact Logic.I;contradiction.
- destruct(Sep ltac:(lia))as(S&P&O).
destruct(Descs i Lt)as(len&Cell&Short).
exists row_fee;split;[rewrite Split,N.add_comm,<-N.add_assoc;apply N.le_add_r|split].
+intros k K;apply N.add_le_mono_l.
exact(Ymx8(dec_clock z)u tab keys nodes order cap i total arr st pad out len k Idx Lt Room Cap H Map Tz Az Ix Ks Kp Ko As Ap ltac:(lia)ltac:(lia)KeyFit Cell Short R K).
+destruct(Yckv(dec_clock z)u tab keys nodes order cap i total arr st pad out Idx Lt Room Cap H Low An Ao Map Tz Az Ix Ks Kp Ko As Ap ltac:(lia)ltac:(lia)KeyFit R)as(Next&HeapMid&Keep).
exists(Ymxj+(total-(i+1))*row_fee);split;[rewrite Split,!N.add_assoc,(N.add_comm row_fee Ymxj);apply N.le_refl|].
exists(i+1);split;[lia|split;[|reflexivity]].
unfold Inv;refine(conj _(conj Next(conj HeapMid(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _)))))))))).
*exact(YI _ _ _ _ R Map).
*pose proof(YhI(strlit "i")(snd YAj)1 eq_refl(dec_clock z)_ Ix)as Step.
rewrite R,word_add_n2w in Step;exact Step.
*pose proof(YhI(strlit "n")(snd YAj)0 eq_refl(dec_clock z)_ Nn)as Step.
rewrite R,(proj1 WORD_ADD_0)in Step;exact Step.
*pose proof(YhI(strlit "t")(snd YAj)0 eq_refl(dec_clock z)_ Tz)as Step.
rewrite R,(proj1 WORD_ADD_0)in Step;exact Step.
*pose proof(YhI(strlit "slice_arr")(snd YAj)0 eq_refl(dec_clock z)_ Az)as Step.
rewrite R,(proj1 WORD_ADD_0)in Step;exact Step.
*rewrite(YbU _ _(YbM(strlit "keccak_st")6)(snd YAj)eq_refl(dec_clock z)u None(proj1 Map)R);exact Ks.
*rewrite(YbU _ _(YbM(strlit "keccak_pad")6)(snd YAj)eq_refl(dec_clock z)u None(proj1 Map)R);exact Kp.
*rewrite(YbU _ _(YbM(strlit "mpt_hash_scratch")6)(snd YAj)eq_refl(dec_clock z)u None(proj1 Map)R);exact Ko.
*apply(Ymxi z u arr(w2n tab)total Fits(w2n_lt tab)Descs).
intros a A Before;apply Keep;lia.
Qed.
Definition short_loop_price:N:=loop_step+(Ymxj+1048575*row_fee).
Definition Ymxm:N:=2+(1+(short_loop_price+2)).
Definition short_price:N:=Eval vm_compute in 2+(1+(Yc3V+(YA Ya6F+(163065+Ymxm)))).
Print short_price.
Theorem Ymxn {F}(s:state 64 F)tab n arr st pad out:mapped s ->Yn s tab ->sourceBase<=w2n tab<=w2n Yy ->w2n tab mod 8=0 ->Ya s(strlit "n")(n2w n) ->n<1073741824 ->Ya s(strlit "slice_arr")arr ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad -> (0<n ->w2n st+200<=w2n arr/\w2n pad+136<=w2n arr/\w2n out+32<=w2n arr) ->w2n out+39<=w2n tab ->w2n arr+16*n<=w2n tab ->short_rows s arr n ->Ybq s(Yh guestFn_nodedb_build)short_price.
Proof.
intros M Hp Range Al Nn Small Arr St Pad Out As Ap Sep KeyFit Fits Rows r t k E Nt W.
change(k<=2+(1+(Yc3V+(YA Ya6F+(163065+Ymxm))))).
apply(Ypt(strlit "cap")One(panLang.Const(n2w 4)) (Seq YOI Ya6F)s t r k _);[|exact E|exact Nt|exact W].
intros v Eq;injection Eq as<-;set(en:=set_var(strlit "cap")(ValWord(n2w 4))s).
intros fin0 out0 k0;refine(Yxw YOI Ya6F en _ _ _ _ out0 fin0 k0).
- intros o u h;exact(@Yc3W F en o u h M).
- intros mid Made;pose proof(YI _ en _ _ Made M)as Mm.
destruct(Ylic en mid n ltac:(unfold en;apply Yat;[discriminate|exact Nn])ltac:(unfold Ya,en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Small Made)as(cap&Cp&Bounds&Pow&Fixed).
pose proof(YgH(fun _=>false) (fun f H=>False_rect _ ltac:(discriminate H))YOI eq_refl en mid None(proj1 M)Made)as Data.
pose proof(f_equal fst Data)as Mem;change(memory mid=memory s)in Mem.
pose proof(f_equal snd Data)as G;change(globals mid=globals s)in G.
assert(Ptr:Yn mid tab)by(unfold Yn;rewrite G;exact Hp).
assert(ArrM:Ya mid(strlit "slice_arr")arr)by(unfold Ya;rewrite(Ybg(strlit "slice_arr")YOI eq_refl en mid None Made Logic.I);apply Yat;[discriminate|exact Arr]).
set(post:=fun(v:panSem.v 64)(u:state 64 F)=>v=ValWord tab/\n<=1048575/\ (exists keys nodes order,YKJ u tab keys nodes order cap 0/\YaJ(w2n order+(cap+1)*8)(globals u) /\ sourceBase<=w2n keys/\aligned 3 nodes/\aligned 3 order) /\ (forall a,w2n a+8<=w2n tab ->memory u a=memory mid a) /\ FLOOKUP(globals u)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals u)(strlit "keccak_pad")=Some(ValWord pad) /\ FLOOKUP(globals u)(strlit "mpt_hash_scratch")=Some(ValWord out)).
apply(Ylid _ _ _ _ db_iter _ _ mid post);[exact Mm| |].
+intros ps b sh ls D(vs&Args&Look&_);split.
*intros o u h;exact(Yc3b _ _ _ _ 163065 D eq_refl(set_locals ls(dec_clock mid))o u h Mm).
*intros v u Call;cbn[extra.OPT_MMAP eval]in Args;rewrite Cp in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as PC LS RT;subst b ls sh.
lazymatch type of Call with evaluate(_,?entry)=_=>set(c:=entry)in*end.
destruct(YcRE c u tab n cap v Mm Ptr Range Al eq_refl eq_refl Bounds Call)as(-> & (keys&nodes&order&Index) &Old).
assert(Cap:N.max 2(w2n(n2w cap:word 64))=cap)by(rewrite w2n_n2w,N.mod_small,N.max_r;change(dimword 64)with 18446744073709551616 in*;lia).
destruct(YbdR c u tab(n2w 32)(n2w cap)(ValWord tab) (proj1 Mm)Ptr(proj2 Range)eq_refl eq_refl ltac:(rewrite Cap;change((cap+1)*32<18446744073709551616);lia)Call)as(ks&ns&os&frontier&Ks&Ns&Os&_&An&Ao&Front&_&Space).
rewrite Cap in Space.
assert(Layout:YdN u tab keys nodes order(n2w 0)32 32 cap).
{ destruct Index as[(_&_&L)|(pos&next&_&B&_)];[exact(proj1 L)|lia]. }
destruct Layout as(_&Low&_&_&_&_&_& [_ K] & [_ N0] &_& [_ O0]).
rewrite K in Ks;injection Ks as<-;rewrite N0 in Ns;injection Ns as<-;rewrite O0 in Os;injection Os as<-.
destruct(Ybex c u tab(ValWord tab)Mm Ptr(proj2 Range)Call)as(stop&Pstop&_&Limit).
unfold Yn in Front;rewrite Front in Pstop;injection Pstop as<-.
assert(Gk:forall key,call_global_check key(preserves_key key 6)(Yh guestFn_htab_new)=true ->FLOOKUP(globals u)key=FLOOKUP(globals s)key).
{ intros key Kc;rewrite(YbU key _(YbM key 6)_ Kc c u _(proj1 Mm)Call);change(globals c)with(globals mid);rewrite G;reflexivity. }
split;[reflexivity|split;[exact(Ylie u tab keys nodes order cap n(proj1 Range) (proj1 Bounds)Index Pow)|]].
split;[exists keys,nodes,order;split;[exact Index|split;[exists frontier;auto|split;[lia|split;assumption]]]|].
split;[intros a A;exact(Old a A)|].
rewrite !Gk by reflexivity;auto.
+intros u val Mu(-> &Bound& (keys&nodes&order&Index&Heap&Low&An&Ao) &Old&Ku&Kp&Ko).
set(b:=set_var(strlit "t")(ValWord tab)(set_locals(locals mid)u)).
change(QbT.Ybq b db_iter Ymxm);intros o z h Run Ok Work.
unfold Ymxm;apply(Ypt(strlit "i")One(panLang.Const(n2w 0)) (Seq row_loop db_result)b z o h _);[|exact Run|exact Ok|exact Work].
intros v Eq;injection Eq as<-;set(c:=set_var(strlit "i")(ValWord(n2w 0))b).
intros fin1 out1 k1;refine(Yxw row_loop db_result c _ _ _ _ out1 fin1 k1).
*assert(Tb:Ya c(strlit "t")tab)by(apply Yat;[discriminate|apply YaS]).
assert(Nb:Ya c(strlit "n")(n2w n))by(do 2(apply Yat;[discriminate|]);exact Fixed).
assert(Ab:Ya c(strlit "slice_arr")arr)by(do 2(apply Yat;[discriminate|]);exact ArrM).
assert(RowsC:short_rows c arr n).
{ apply(Ymxi s c arr(w2n tab)n Fits(w2n_lt tab)Rows);intros a _ Before;change(memory c a)with(memory u a);rewrite(Old a Before),Mem;reflexivity. }
assert(Ic:Yckn c tab keys nodes order cap 0(Ycku arr n))by(split;[exact Index|left;reflexivity]).
intros o1 u1 h1 R1 N1 W1.
pose proof(Ymxl c tab keys nodes order cap n arr st pad out Mu Ic Heap Low An Ao ltac:(change(n<18446744073709551616);lia) (YaS _ _ _)Nb Tb Ab Ku Kp Ko As Ap Sep KeyFit Fits(proj1 Bounds)ltac:(change(cap<18446744073709551616);lia)RowsC o1 u1 h1 R1 N1 W1)as Cost.
refine(N.le_trans _ _ _ Cost _);unfold short_loop_price;do 2 apply N.add_le_mono_l;apply N.mul_le_mono_r,Bound.
*intros u1 Pass;intros o1 t0 h1;apply(@YdY F Yc3Y Yc3b db_result 2 eq_refl u1 o1 t0 h1(YI _ c _ _ Pass Mu)).
Qed.
End QexV.
Module QexW.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Import asm.
Import QU QiB Qda QaM QaX QaN Qa2 Qax Qa7 Qad Qam Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaO QaB QaS Qa1 Qg2 QtU Qpy Qbg QaA QiP Qae.
Import alignment.
Import Qd0 Qf0 QaS QaQ QaZ QU QxR QaB Qa6l.
Import Q4g Q2t Qd0 Qa1 QgI QaGY.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 Qdc QaIZ QaA QaIe QaIL QaIw QgI Q2t QaGX.
Import QaJC ProtectedGlobal.
Import ast.
Import QaJC QaJE.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Theorem Ymxo {F}(s t:state 64 F)arr p len first n ret:code s=Yi ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ya s(strlit "first")first ->Ya s(strlit "count")(n2w n) ->n<1073741824 ->evaluate(Ybyn,s)=(Some(panSem.Return ret),t) ->ret=YSn arr n.
Proof.
intros C A P L Fst Count Small E;rewrite Ybz0 in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(i&z& [= <-] &Init& ->).
destruct(returned_decl _ _ _ _ _ _ _ Init)as(v&fin&Read&Body& ->).
assert(V:eval(set_var(strlit "i")(ValWord(n2w 0))s)(loc "first")=Some(ValWord first))by(apply Yat;[discriminate|exact Fst]).
rewrite V in Read;injection Read as<-;lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(K:forall key w,key<>strlit "i" ->key<>strlit "prev" ->Ya s key w ->Ya b key w)by(intros;unfold b;apply Yat;[congruence|apply Yat;congruence]).
destruct(QaA.YdO(While YPb split_row)_ _ _ _(fun st fin r X=>YfU(While YPb split_row)eq_refl st fin _ X)Body)as(u&Loop&Tail).
assert(Ib:Ya b(strlit "i")(n2w 0))by(apply Yat;[discriminate|apply YaS]).
assert(Ab:Ya b(strlit "arr")arr)by(apply K;congruence||discriminate).
assert(Lb:Ya b(strlit "len")len)by(apply K;congruence||discriminate).
assert(Nb:Ya b(strlit "count")(n2w n))by(apply K;congruence||discriminate).
assert(Ku:forall key w,QaN.framed key(While YPb split_row)=true ->Ya b key w ->Ya u key w)by(intros key w Good H;unfold Ya;rewrite(QaN.Ybg _ _ Good _ _ _ Loop Logic.I);exact H).
pose proof(Ku(strlit "arr")_ eq_refl Ab)as Au;pose proof(Ku(strlit "count")_ eq_refl Nb)as Nu;pose proof(Ku(strlit "len")_ eq_refl Lb)as Lu.
destruct(Yc4 _ _ _ _ _ _ Tail)as(y&Put&End).
pose proof(proj1(Ybr _ _ _ _ Put))as Ly.
assert(Ay:Ya y(strlit "arr")arr)by(unfold Ya;rewrite Ly;exact Au).
assert(Ny:Ya y(strlit "count")(n2w n))by(unfold Ya;rewrite Ly;exact Nu).
rewrite evaluate_eqn in End;cbn[Ybyz evaluate_body eval loc extra.OPT_MMAP]in End;rewrite Ay,Ny in End;cbn[option.OPTION_BIND option_map]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
reflexivity.
Qed.
Theorem Ymxp {F}(s t:state 64 F)hp p len first n ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ya s(strlit "first")first ->Ya s(strlit "count")(n2w n) ->n<1073741824 ->evaluate(Ybye,s)=(Some(panSem.Return ret),t) ->ret=YSn hp n/\YaJ(w2n hp+16*n)(globals t).
Proof.
intros M H Hi P L Fst Nw Small E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&fin&Args&Look&Run&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nw in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(Yd8 en z _ val(proj1 M)eq_refl Run)as(arr&Ptr&Room&Limit& -> &_&Gl)end.
change(Yn s arr)in Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-;specialize(Room Hi).
change(w2n hp+w2n(n2w n*n2w 16:word 64)%w<=w2n(Yac hp(n2w n*n2w 16)%w))in Room;rewrite word_mul_n2w,w2n_n2w,N.mod_small in Room by(change(dimword 64)with 18446744073709551616;lia).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end;pose proof(YI _ _ _ _ Run M)as Mb.
assert(C:code b=Yi)by exact(proj1 Mb).
assert(K:forall k w,k<>strlit "arr" ->Ya s k w ->Ya b k w)by(intros k w Ne V;unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact V).
pose proof(w2n_lt(Yac hp(n2w n*n2w 16)%w))as Dim;rewrite word_mul_n2w in Dim,Limit.
pose proof(Ymxo b fin hp p len first n ret C(YaS _ _ _) (K(strlit "p")_ ltac:(discriminate)P) (K(strlit "len")_ ltac:(discriminate)L)(K(strlit "first")_ ltac:(discriminate)Fst)(K(strlit "count")_ ltac:(discriminate)Nw)Small Tail)as Answer.
split;[exact Answer|].
exists(Yac hp(n2w n*n2w 16)%w);split;[|rewrite word_mul_n2w;lia].
change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord(Yac hp(n2w n*n2w 16)%w))).
rewrite(ProtectedGlobal.globals_check_sound(strlit "heap_ptr")_(@Yuj F(strlit "heap_ptr")4)Ybyn eq_refl b fin _ C Tail).
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yac hp(n2w n*n2w 16)%w)));rewrite Gl,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Ymxq {F}(s t:state 64 F)hp p len ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->evaluate(YX2,s)=(Some(panSem.Return ret),t) ->exists n,n<1073741824/\ret=YSn hp n/\YaJ(w2n hp+16*n)(globals t).
Proof.
intros M H Hi P L E.
destruct(YaG(Yc9n YX2)Ybya _ _ _ eq_refl E)as(u&Low&Decl).
destruct(YPV s u _(n2w 20)(proj1 M)Low)as(_& ->).
destruct(returned_decl(strlit "first")One Ybyb Ybyc _ _ _ Decl)as(v&z&R&Body& ->).
destruct(installed_split_first F s v R)as(first& -> &FirstFit);set(b:=set_var(strlit "first")(ValWord first)s)in*.
destruct(YaG(Yc9n Ybyc) (Dec(strlit "count")One Yc9o Ybyd)_ _ _ eq_refl Body)as(w&Checked&Counted).
destruct(YPV b w _(n2w 21)(proj1 M)Checked)as(_& ->).
destruct(returned_decl _ _ _ _ _ _ _ Counted)as(v&fin&Count&More& ->).
assert(Fb:Ya b(strlit "first")first)by apply YaS.
cbn[Yc9o loc eval]in Count;rewrite Fb in Count;injection Count as<-.
set(cnt:=word_lsr first 2);set(c:=set_var(strlit "count")(ValWord cnt)b)in*.
destruct(YaG(Yc9n Ybyd)Ybye _ _ _ eq_refl More)as(y&Lim&Alloc).
destruct(YPV c y _(n2w 22)(proj1 M)Lim)as(_& ->).
assert(Small:w2n cnt<1073741824)by(unfold cnt;rewrite w2n_lsr;change(w2n first/4<1073741824);change(w2n first<4294967296)in FirstFit;lia).
assert(K:forall k w,k<>strlit "count" ->k<>strlit "first" ->Ya s k w ->Ya c k w)by(intros;unfold c,b;apply Yat;[congruence|apply Yat;congruence]).
exists(w2n cnt);split;[exact Small|];exact(Ymxp c fin hp p len first(w2n cnt)ret M H Hi(K(strlit "p")_ ltac:(discriminate)ltac:(discriminate)P)(K(strlit "len")_ ltac:(discriminate)ltac:(discriminate)L)ltac:(apply Yat;[discriminate|exact Fb])ltac:(rewrite n2w_w2n;apply YaS)Small Alloc).
Qed.
Theorem Ymxr {F}(s t:state 64 F)hp p len ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->evaluate(YbyZ,s)=(Some(panSem.Return ret),t) ->exists arr n,ret=YSn arr n/\n<1073741824/\(0<n ->arr=hp) /\YaJ(w2n arr+16*n)(globals t).
Proof.
intros M H Hi P L E;change(evaluate(Seq Ybz3 YX2,s)=(Some(panSem.Return ret),t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(G:eval s(Cmp asm.Equal(loc "len")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(len=n2w 0)then n2w 1 else n2w 0)))by(cbn[loc eval];rewrite L;reflexivity).
rewrite(evaluate_eqn Ybz3 s)in E;change Ybz3 with(If(Cmp asm.Equal(loc "len")(panLang.Const(n2w 0))) (panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]))panLang.Skip)in E;cbn[evaluate_body]in E;rewrite G in E.
destruct(bool_decide(len=n2w 0)).
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]),s)with|(None,u)=>evaluate(YX2,u)|(Some _ as r,u)=>(r,u)end=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP option.OPTION_BIND option_map]in E;destruct(_<=?_)in E;[injection E as<- <-|discriminate].
exists(n2w 0),0;split;[reflexivity|];split;[lia|];split;[lia|exists hp;split;[exact H|change(0<=w2n hp<=w2n Yy);lia]].
- change(match evaluate(panLang.Skip,s)with|(None,u)=>evaluate(YX2,u)|(Some _ as r,u)=>(r,u)end=(Some(panSem.Return ret),t))in E.
rewrite(evaluate_eqn panLang.Skip s)in E;destruct(Ymxq s t hp p len ret M H Hi P L E)as(n&Small&Answer&Heap).
exists hp,n;auto.
Qed.
End QexW.
Module QexX.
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
Import Base.
Import words alignment.
Import Parameters.
Import extra.
Import finite_map alist.
Import alignment.
Import Qdo QtK Qbf QyP QN QT QJ QaH QiB QaM QaX QaN QZ Qa2 Qax Qa7 Qad Qbe QQ QbX Qa1 Qg2 QtU Qpy Qbg QaA QiP Qae QcQ Qd0 Qf0 QaS QhC QaQ QaZ QU QxR QaGV QaJC QaNJ QdVi QexI QexV QexW.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition scan_seq:prog 64:=match YcR3 with Dec _ _ _ p=>p|p=>p end.
Definition scan_loop:prog 64:=match scan_seq with Seq p _=>p|p=>p end.
Definition scan_guard:exp 64:=match scan_loop with While g _=>g|_=>panLang.Const(n2w 0)end.
Definition scan_body:prog 64:=match scan_loop with While _ b=>b|p=>p end.
Definition Ymxs:prog 64:=match scan_body with Seq p _=>p|p=>p end.
Definition Ymxt:exp 64:=match Ymxs with If g _ _=>g|_=>panLang.Const(n2w 0)end.
Definition Ymxu:exp 64:=match Ymxt with Cmp _ _ e=>e|e=>e end.
Definition scan_address:exp 64:=match Ymxu with panLang.Load _ e=>e|e=>e end.
Definition Ymxv:prog 64:=match Ymxs with If _ p _=>p|p=>p end.
Definition Ymxw:prog 64:=match scan_body with Seq _ p=>p|p=>p end.
Definition scan_return:prog 64:=match scan_seq with Seq _ p=>p|p=>p end.
Lemma Ymxx:YcR3=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq scan_loop scan_return) /\scan_loop=While scan_guard scan_body/\ scan_body=Seq(If(Cmp asm.Lower(Var Local(strlit "maxb"))(panLang.Load One scan_address))Ymxv panLang.Skip)Ymxw/\ scan_guard=Cmp asm.Less(Var Local(strlit "i"))(RField 1(Var Local(strlit "r"))) /\ Ymxv=panLang.Call(Some(None,None))(strlit "ssz_fail")[panLang.Const(n2w 70)].
Proof. repeat split;reflexivity. Qed.
Definition Ymxy {F}(s:state 64 F)(arr n:word 64):Prop:=FLOOKUP(locals s)(strlit "r")=Some(panSem.RStruct[ValWord arr;ValWord n]).
Lemma Ymxz {F}(s:state 64 F)arr n i:Ymxy s arr n ->Ya s(strlit "i")i ->eval s scan_address=Some(ValWord(YmG arr i+n2w 8)%w).
Proof.
intros A I;unfold scan_address,Ymxu,Ymxt,Ymxs,scan_body,scan_loop,scan_seq,YcR3;cbn[Yh guestFn_decode_bytes_list panLang.body].
cbn[eval extra.OPT_MMAP];unfold Ymxy,Ya in A,I;rewrite A,I;cbn.
unfold YmG,Yg1;rewrite ?(proj1 WORD_ADD_0),?(proj2 WORD_ADD_0),<-?WORD_ADD_ASSOC,?(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma Ymy0 {F}(s t:state 64 F):code s=Yi ->evaluate(Ymxv,s)=(None,t) ->False.
Proof.
intros C E;rewrite(proj2(proj2(proj2(proj2 Ymxx))))in E.
destruct(YbP _ _ _ _ _ E Logic.I)as(args&body&ls&sh&rv&u&Args&Look&Call&_).
assert(Fn:FLOOKUP Yi(strlit "ssz_fail")=Some([(strlit "code",One)],(Yh guestFn_ssz_fail,One)))by(vm_compute;reflexivity).
rewrite C in Look;unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
exact(YbyO _ _ _ Call).
Qed.
Lemma Ymy1 {F}(s t:state 64 F)arr n i m:code s=Yi ->Ymxy s arr n ->Ya s(strlit "i")i ->Ya s(strlit "maxb")m ->evaluate(scan_body,s)=(None,t) -> (exists len,memory s(YmG arr i+n2w 8)%w=panSem.Word len/\w2n len<=w2n m) /\ memory t=memory s/\code t=Yi/\Ymxy t arr n/\Ya t(strlit "i")(i+n2w 1)%w/\Ya t(strlit "maxb")m.
Proof.
intros C R I Mb E.
pose proof(YhI(strlit "i")scan_body 1 eq_refl s i I)as Step;rewrite E in Step.
pose proof(YhI(strlit "maxb")scan_body 0 eq_refl s m Mb)as Same;rewrite E,(proj1 WORD_ADD_0)in Same.
pose proof(Ybg(strlit "r")scan_body eq_refl s t None E Logic.I)as Keep.
pose proof(f_equal fst(YdJ _(Yb3 3)scan_body eq_refl s t _ C E))as Mem;change(memory t=memory s)in Mem.
pose proof(evaluate_code_invariant _ _ _ _ E)as Ct.
split;[|split;[exact Mem|split;[congruence|split;[unfold Ymxy;rewrite Keep;exact R|split;assumption]]]].
rewrite(proj1(proj2(proj2 Ymxx)))in E;destruct(Ya5 _ _ _ _ E)as(u&Check&_).
rewrite evaluate_eqn in Check;cbn[evaluate_body]in Check.
destruct(eval s(Cmp asm.Lower(Var Local(strlit "maxb"))(panLang.Load One scan_address)))as[[[w]| |]|]eqn:G;try discriminate Check.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in Check;[|exfalso;exact(Ymy0 _ _ C Check)].
apply bool_decide_spec in Z;subst w.
destruct(YQu s _ _ G)as(x&y&X&Y&Ge).
change(FLOOKUP(locals s)(strlit "maxb")=Some(ValWord x))in X;unfold Ya in Mb;rewrite Mb in X;injection X as<-.
pose proof(YlY s _ _ _(Ymxz s arr n i R I)Y)as Cell.
exists y;split;[exact Cell|lia].
Qed.
Lemma Ymy2 {F}(s t:state 64 F)arr n i m:n<1073741824 ->i<=n ->w2n m<=row_width ->code s=Yi ->Ymxy s arr(n2w n) ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "maxb")m ->short_rows s arr i ->evaluate(scan_loop,s)=(None,t) ->short_rows t arr n/\memory t=memory s.
Proof.
intros Small;remember(clock s)as fuel;revert s i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s i ->Li Wide C R I Mb Rows E;rewrite(proj1(proj2 Ymxx))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Word:forall j,j<=n ->w2n(n2w j:word 64)=j)by(intros;rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
destruct(eval s scan_guard)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof G as G0;rewrite(proj1(proj2(proj2(proj2 Ymxx))))in G0;cbn[eval]in G0.
unfold Ymxy,Ya in R,I;rewrite R,I in G0.
change(Some(ValWord(if word_cmp asm.Less(n2w i:word 64)(n2w n:word 64)then n2w 1 else n2w 0))=Some(ValWord w))in G0.
apply(f_equal(fun o:option(panSem.v 64)=>match o with Some(panSem.Val(panSem.Word x))=>x|_=>w end))in G0.
change((if word_cmp asm.Less(n2w i:word 64)(n2w n:word 64)then n2w 1 else n2w 0)=w)in G0.
rewrite QcJe.Yhx9 in G0 by(rewrite Word by lia;change(QcJe.half)with 9223372036854775808;lia).
rewrite !Word in G0 by lia.
destruct(negb(bool_decide(w=n2w 0)))eqn:On.
- destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick].
destruct(evaluate(scan_body,dec_clock s))as[[r|]u]eqn:B.
{ pose proof(YfU scan_body eq_refl _ _ _ B)as Flow;destruct r;try discriminate E;contradiction. }
destruct(Ymy1(dec_clock s)u arr(n2w n)(n2w i)m C R I Mb B)as((len&Cell&Short) &Mem&Cu&Ru&Iu&Mu).
assert(Lt:i<n).
{ destruct(N.eq_dec i n)as[Q|];[exfalso|lia];subst i.
rewrite N.ltb_irrefl in G0;subst w;discriminate On. }
pose proof(evaluate_clock _ _ _ _ B)as Time;change(clock u<=clock s-1)in Time.
destruct(IH(clock u)ltac:(lia)u(i+1)eq_refl ltac:(lia)Wide Cu Ru ltac:(rewrite word_add_n2w in Iu;exact Iu)Mu)as(Q&Qm);[|exact E|split;[exact Q|rewrite Qm;exact Mem]].
intros j J;rewrite Mem;destruct(N.eq_dec j i)as[->|];[exists len;split;[exact Cell|lia]|apply Rows;lia].
- injection E as<-;split;[|reflexivity].
assert(Done:i=n);[|subst i;exact Rows].
destruct(N.eq_dec i n)as[|Ne];[assumption|exfalso].
rewrite(proj2(N.ltb_lt i n))in G0 by lia;subst w;discriminate On.
Qed.
Theorem Ymy3 {F}(s t:state 64 F)hp p len m ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ya s(strlit "maxb")m ->w2n m<=row_width ->evaluate(Yh guestFn_decode_bytes_list,s)=(Some(panSem.Return ret),t) ->exists arr n,ret=YSn arr n/\n<1073741824/\short_rows t arr n/\(0<n ->arr=hp) /\YaJ(w2n arr+16*n)(globals t).
Proof.
intros M Hp Fit P Len Mb Wide Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(args&pc&ls&rt&val&u&final&Args&Look&Call&Rest& ->).
assert(Fn:FLOOKUP Yi(strlit "ssz_split_var_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One)],(Yh guestFn_ssz_split_var_list,Comb[One;One])))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval]in Args;rewrite(P:FLOOKUP(locals s)(strlit "p")=_),(Len:FLOOKUP(locals s)(strlit "len")=_)in Args;destruct(FLOOKUP(locals s)(strlit "lim"));[injection Args as<-|discriminate Args].
rewrite(proj1 M)in Look;unfold lookup_code in Look;rewrite Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?x)=_=>set(en:=x)in Call end.
destruct(Ymxr en u hp p len val M Hp Fit ltac:(reflexivity)ltac:(reflexivity)Call)as(arr&n& -> &Small&Origin&Allocated).
lazymatch type of Rest with evaluate(_,?x)=_=>set(b:=x)in Rest end.
assert(Val:Ymxy b arr(n2w n))by(unfold Ymxy,b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YcR4 b final _ ret Val Rest)as ->.
assert(C:code b=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
pose proof(YdJ _(Yb3 3)YcR3 eq_refl b final _ C Rest)as Frame.
pose proof(f_equal snd Frame)as Global;change(globals final=globals u)in Global.
pose proof(f_equal fst Frame)as Mem;change(memory final=memory b)in Mem.
exists arr,n;split;[reflexivity|split;[exact Small|split;[|split;[exact Origin|change(YaJ(w2n arr+16*n)(globals final));rewrite Global;exact Allocated]]]].
change(short_rows final arr n).
change(evaluate(YcR3,b)=(Some(panSem.Return(YSn arr n)),final))in Rest.
change(evaluate(YcR3,b)=(Some(panSem.Return(YSn arr n)),final))in Rest.
rewrite(proj1 Ymxx)in Rest;destruct(returned_decl _ _ _ _ _ _ _ Rest)as(zero&z&Zero&Body&End).
change(Some(ValWord(n2w 0))=Some zero)in Zero;injection Zero as<-.
set(e:=set_var(strlit "i")(ValWord(n2w 0))b)in*.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(scan_loop,e))as[[r|]w]eqn:Loop.
{ injection Body as ->_;exact(False_rect _(YfU scan_loop eq_refl _ _ _ Loop)). }
destruct(Ymy2 e w arr n 0 m Small(N.le_0_l _)Wide C ltac:(unfold Ymxy,e;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Val)(YaS _ _ _)ltac:(unfold e,b;do 2(apply Yat;[discriminate|]);exact Mb)ltac:(intros j J;lia)Loop)as(Rows&Same).
intros j J;destruct(Rows j J)as(x&Cell&Bound);exists x;split;[|exact Bound].
rewrite Mem,<-Cell,Same;reflexivity.
Qed.
End QexX.
Module QexY.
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
Import QT QU QN Qbg Qax QaM QJ Qam QaO QaK QaV1 QaGx QaH3 QaGu QaS Qc6 Qbq QQ QG Qac Qa4 Qaa QaV2 QcA QfX Qbl QaV3 QaGm.
Import list.
Import SourceSemantics Parameters.
Import HostMemory.
Import QaGm QQ QaV1 QaV2 QaV3 QyP QexI QexV QexX.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition short_table {F}(s:state 64 F)(si:word 64)off:Prop:=exists arr n,n<1073741824/\ memory s(si+n2w off)%w=panSem.Word arr/\memory s(si+n2w(off+8))%w=panSem.Word(n2w n) /\short_rows s arr n/\ (0<n ->w2n si+96<=w2n arr) /\YaJ(w2n arr+16*n)(globals s).
Definition Ymy4(args:list(exp 64)):Prop:=exists a b c m,args=[a;b;c;panLang.Const m] /\w2n m<=row_width.
Lemma Ymy5 {F} root(start s t:state 64 F)name off args tail si scratch ret:mapped s ->Ymy4 args ->Ychd(w2n si+96)scratch(globals s) ->name<>strlit "si" ->Ya s(strlit "si")si ->w2n si+off+16<=w2n si+96 ->reached root start(Ychb name off args tail)s ->evaluate(Ychb name off args tail,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start tail u/\evaluate(tail,u)=(Some(panSem.Return ret),last) /\ Ya u(strlit "si")si/\memory t=memory last/\globals t=globals last/\Ychd(w2n si+96)scratch(globals u) /\short_table u si off.
Proof.
intros Ms(e1&e2&e3&m& -> &Wide)Pres Ne Si Room Path E;pose proof Pres as((hp&Hp&Above&Fit) &_);pose proof(proj1 Ms)as C;pose proof(w2n_lt hp)as Top.
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ Path E)as(vs&b&ls&rt&val&z&last&Args&Look&Visit&Call&Cont&Body).
assert(Fn:FLOOKUP Yi(strlit "decode_bytes_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One);(strlit "maxb",One)],(Yh guestFn_decode_bytes_list,Comb[One;One])))by(vm_compute;reflexivity).
pose proof Args as Args0;pose proof Look as Look0;cbn[extra.OPT_MMAP]in Args.
destruct(eval s e1)as[v1|]eqn:V1;[|discriminate Args];destruct(eval s e2)as[v2|]eqn:V2;[|discriminate Args].
destruct(eval s e3)as[v3|]eqn:V3;[|discriminate Args].
change(eval s(panLang.Const m))with(Some(ValWord m))in Args;injection Args as<-.
rewrite C in Look;unfold lookup_code in Look;rewrite Fn in Look.
destruct(_&&_)%bool eqn:Shapes in Look;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in Shapes as[_ Shapes].
apply bool_decide_spec in Shapes.
inversion Shapes as[|? ? ? ? One1 Rest1];subst;inversion Rest1 as[|? ? ? ? One2 Rest2];subst.
destruct v1 as[[p]|?|? ?];try discriminate One1;destruct v2 as[[len]|?|? ?];try discriminate One2.
clear One1 One2 Rest1 Rest2 Shapes.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Ymy3 entry z hp p len m val Ms Hp Fit ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Wide Call)as(arr&n& -> &Small&Rows&Origin&Allocated).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
destruct(Yc4 _ _ _ _ _ _ Body)as(mid&First&Next).
destruct(Yc4 _ _ _ _ _ _ Next)as(u&Second&Tail).
destruct(Ybr _ _ _ _ First)as(L&G).
assert(P0:Ya bound(strlit "si")si)by(apply Yat;assumption).
assert(P:Ya mid(strlit "si")si)by(unfold Ya;rewrite L;exact P0).
assert(V0:FLOOKUP(locals bound)name=Some(panSem.RStruct[ValWord arr;ValWord(n2w n)]))by(unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]).
assert(V:FLOOKUP(locals mid)name=Some(panSem.RStruct[ValWord arr;ValWord(n2w n)]))by(rewrite L;exact V0).
assert(Q0:eval bound(RField 0(Var Local name))=Some(ValWord arr))by(cbn[eval];rewrite V0;reflexivity).
assert(Q:eval mid(RField 1(Var Local name))=Some(ValWord(n2w n)))by(cbn[eval];rewrite V;reflexivity).
destruct(YbT _ _ _ _ _ _(Ybj _ _ _(n2w off)P0)Q0 First)as(_&Saved0&Keep0).
destruct(YbT _ _ _ _ _ _(Ybj _ _ _(n2w(off+8))P)Q Second)as(_&Saved&Keep).
destruct(Ybr _ _ _ _ Second)as(L2&G2).
assert(Place:forall x,x<=96 ->w2n(si+n2w x)%w=w2n si+x)by(intros;apply Yq;lia).
assert(Siu:Ya u(strlit "si")si)by(unfold Ya;rewrite L2;exact P).
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs2&b2&ls2&rt2&val2&z2&last2&A2&Lk&C2&B2& ->).
rewrite Args0 in A2;injection A2 as<-;rewrite Look0 in Lk;injection Lk as<- <- <-.
lazymatch type of Call with ?l=_=>assert(C3:l=(Some(panSem.Return val2),z2))by exact C2 end;rewrite Call in C3;injection C3 as<- <-;change(evaluate(Seq(list_field name 0 off)(Seq(list_field name 1(off+8))tail),bound)=(Some(panSem.Return ret),last2))in B2;rewrite Body in B2;injection B2 as<-.
exists u,last;split;[eapply reached_child;[eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ First)]|exact(seq_right_run _ _ _ _ Second)]|].
split;[exact Tail|split;[exact Siu|split;[reflexivity|split;[reflexivity|split;[rewrite G2,G;exact(Yche _ _ entry z _ Ms Pres Call)|]]]]].
exists arr,n;split;[exact Small|split;[|split;[exact Saved|split;[|split;[intros Pos;rewrite(Origin Pos);exact Above|rewrite G2,G;exact Allocated]]]]].
- rewrite Keep;[exact Saved0|intro D;apply(f_equal w2n)in D;rewrite !Place in D by lia;lia].
- intros i I;destruct(Rows i I)as(x&Cell&Bound);exists x;split;[|exact Bound].
assert(Sep:w2n si+96<=w2n(YmG arr(n2w i)+n2w 8)%w).
{ rewrite(Origin ltac:(lia)),(proj2(YAm hp i 8))by lia.
destruct Allocated as(fr&_&Span);rewrite(Origin ltac:(lia))in Span;pose proof(w2n_lt fr).
rewrite Yq by lia;lia. }
rewrite Keep,Keep0;[exact Cell| |];intro D;rewrite D,Place in Sep by lia;lia.
Qed.
Lemma Ymy6 first name: (first=56/\name=strlit "st0") \/ (first=72/\name=strlit "cd") ->Yc0R first[] (Ycha(witness_binding name)).
Proof. exact(Ychf first name). Qed.
Lemma table_arguments name:name=strlit "st0" \/name=strlit "cd" ->Ymy4(YchZ(witness_binding name)).
Proof. intros[->| ->];do 4 eexists;(split;[reflexivity|vm_compute;discriminate]). Qed.
Theorem Ymy7 {F}(start s t:state 64 F)name off si scratch ret: (name=strlit "st0" /\off=40) \/ (name=strlit "cd" /\off=56) ->mapped start ->reached QG.entry_call start(witness_binding name)s ->Ya s(strlit "si")si ->w2n si+96<dimword 64 ->w2n scratch+40<=w2n si+off ->Ychd(w2n si+96)scratch(globals s) ->evaluate(witness_binding name,s)=(Some(panSem.Return ret),t) ->short_table t si off.
Proof.
intros Choice M At P Fits Low(Floor&Sc)E;pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Shape:witness_binding name=Ychb name off(YchZ(witness_binding name))(Ycha(witness_binding name)))by(destruct Choice as[(-> & ->)|(-> & ->)];apply witness_store_sites).
assert(Bound:off+16<=96)by(destruct Choice as[(_& ->)|(_& ->)];lia).
assert(Args:Ymy4(YchZ(witness_binding name)))by(apply table_arguments;destruct Choice as[(-> &_)|(-> &_)];auto).
assert(Frame:Yc0R(off+16) [] (Ycha(witness_binding name)))by(apply Ymy6;destruct Choice as[(-> & ->)|(-> & ->)];auto).
assert(Heap:forall fl(a b:state 64 F)r,mapped a ->YaJ fl(globals a) ->evaluate(Ycha(witness_binding name),a)=(Some(panSem.Return r),b) ->YaJ fl(globals b)).
{ intros fl a b r Ma Fa Run;refine(Yqo _(Yts fl)_(decoder_heap_sound fl)(Ycha(witness_binding name))_ a b _ Ma Fa Run Logic.I);destruct Choice as[(-> &_)|(-> &_)];vm_compute;reflexivity. }
pose proof At as At0;pose proof E as E0;rewrite Shape in At,E.
destruct(Ymy5 QG.entry_call start s t name off _ _ si scratch ret Ms Args(conj Floor Sc)ltac:(destruct Choice as[(-> &_)|(-> &_)];discriminate)P ltac:(lia)At E)as(u&last&R&Tail&Si&End&Glob& (Fu&Scu) &arr&n&Small&A&Cnt&Rows&Above&Allocated).
pose proof(path_mapped _ _ _ _ M R)as Mu.
assert(Move:forall a,w2n scratch+40<=w2n a ->(w2n a<w2n si+(off+16) \/w2n si+96<=w2n a) ->YaJ(w2n a+8)(globals u) ->memory t a=memory u a).
{ intros a Lo Sep Al;rewrite End;refine(Frame F start u last si a scratch ret M R _ Fits Lo Sep Tail).
split;[exact Si|split;[intros k sh Bad;discriminate Bad|split;[exact Scu|exact Al]]]. }
assert(Weak:forall x y gs,x<=y ->YaJ y gs ->YaJ x gs)by(intros x y gs Le(h&H&U&V);exists h;split;[exact H|lia]).
assert(Place:forall x,x<=96 ->w2n(si+n2w x)%w=w2n si+x)by(intros;apply Yq;lia).
exists arr,n;split;[exact Small|split;[|split;[|split;[|split;[exact Above|rewrite Glob;exact(Heap _ _ _ _ Mu Allocated Tail)]]]]].
- rewrite Move;[exact A|rewrite Place by lia;lia|left;rewrite Place by lia;lia|apply(Weak _(w2n si+96));[rewrite Place by lia;lia|exact Fu]].
- rewrite Move;[exact Cnt|rewrite Place by lia;lia|left;rewrite Place by lia;lia|apply(Weak _(w2n si+96));[rewrite Place by lia;lia|exact Fu]].
- intros i I;destruct(Rows i I)as(x&Cell&Bd);exists x;split;[|exact Bd].
specialize(Above ltac:(lia));pose proof Allocated as(fr&_&Span);pose proof(w2n_lt fr).
assert(W:w2n(YmG arr(n2w i)+n2w 8)%w=w2n arr+i*16+8)by(rewrite(proj2(YAm arr i 8)),Yq by lia;lia).
rewrite Move;[exact Cell|rewrite W;lia|right;rewrite W;lia|apply(Weak _(w2n arr+16*n));[rewrite W;lia|exact Allocated]].
Qed.
Theorem short_prefix {F}(start s t:state 64 F)p name off si scratch ret: (name=strlit "st0" /\off=40) \/ (name=strlit "cd" /\off=56) ->prefix_target(Ychh name)[strlit "si"]p=Some(witness_binding name) ->arena_check Yc0H(before_mark(Ychh name)p)=true ->call_global_check(strlit "ssz_offs")(preserves_key(strlit "ssz_offs")6)(before_mark(Ychh name)p)=true ->mapped start ->reached QG.entry_call start p s ->Ya s(strlit "si")si ->w2n si+96<dimword 64 ->w2n scratch+40<=w2n si+off ->Ychd(w2n si+96)scratch(globals s) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->short_table t si off.
Proof.
intros Choice P Credit Safe M At Si Fits Low(Floor&Sc)E.
destruct(Yhh _ _ _ _ P _ _ _ _ _ At E)as(b&last&Path&R&Slots&Body).
destruct(YfS _ _ _ _ _ Path)as(pre&Cut&Gl).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(prefix:=before_mark(Ychh name)p)in*.
pose proof(Yqo _(Yts _)_(decoder_heap_sound _)prefix Credit s pre _ Ms Floor Cut Logic.I)as Bound.
pose proof(YbU(strlit "ssz_offs")_(YbM(strlit "ssz_offs")6)prefix Safe s pre _(proj1 Ms)Cut)as CC.
pose proof(f_equal snd Gl)as G;change(globals pre=globals b)in G.
pose proof(Ymy7 start b last name off si scratch ret Choice M R ltac:(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Si)Fits Low ltac:(split;rewrite<-G;[exact Bound|rewrite CC;exact Sc])Body)as Done.
destruct(YsJ _ _ _ _ _ Path _ _ Body)as(z&Out&Keep);rewrite E in Out;injection Out as<-.
pose proof(f_equal fst Keep)as Mem;change(memory t=memory last)in Mem;pose proof(f_equal snd Keep)as Gs;change(globals t=globals last)in Gs.
unfold short_table,short_rows in*;rewrite Mem,Gs;exact Done.
Qed.
Theorem Ymy8 {F}(start s t:state 64 F)name off si scratch ret: (name=strlit "st0" /\off=40) \/ (name=strlit "cd" /\off=56) ->mapped start ->reached QG.entry_call start YZl s ->Ya s(strlit "si")si ->w2n si+96<dimword 64 ->w2n scratch+40<=w2n si+off ->Ychd(w2n si+96)scratch(globals s) ->evaluate(YZl,s)=(Some(panSem.Return ret),t) ->short_table t si off.
Proof.
intros Choice;apply(short_prefix start s t YZl name off si scratch ret Choice);destruct Choice as[(-> & ->)|(-> & ->)];vm_compute;reflexivity.
Qed.
End QexY.
Module QexZ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Import asm.
Import QU QiB Qda QaM QaX Qa2 Qa7 Qad Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaB Qg2 QtU Qsg Qpy QiP Qae.
Import alignment.
Import Qf0 Qac QaQ QaZ Qaa QU QxR QaB QaGV Qa6l.
Import Qaa Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaGq QfC Qa01 QaHA QaH6 QaHB QLW.
Import QaHC QaHE Qa38 QaHF QaF7 QjN QkL Qsg QaHG QaHK QaHL QaHJ QaHH QaHI Qah Qaw QtQ Qog Qty Qbs QaHO QaHP QaHN Qgt.
Import finite_map.
Import QN QT QU Qda QJ QQ Q3a Q2t Q5i QaZ QaX QG QaGm QaH7 QaH6 QaH8 QaM QgI QaGn QaGo Qac QaB QLW Qad Qae QaGp QaGk QaGi Qaa QaGa Q1U Q13 QaHN Qgt Qgr QtK.
Import GasLimit.
Import Parameters SourceSemantics.
Import HostMemory.
Import QaHP Qah QjN Qog QUd QaHO QfC QaHk QaHl Qad QT QU QN QaM QJ QaGx QaH3 QLW QaH1 QaH2 QaGt QaGu QQ QG Qac Qaa QaGj.
Import SourceSemantics Parameters.
Import Qae Qah QaGm Qa01 Qad QQ QjN QaF7 Qty Qog QaHI QaHO QUd QaJC QexV QexY.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Definition decoder:=Yh guestFn_decode_payload.
  Local Lemma returned_tail_actual_state {F}(s t:state 64 F)fn args ret:evaluate(panLang.Call None fn args,s)=(Some(panSem.Return ret),t) ->exists vs body ls sh u,extra.OPT_MMAP(eval s)args=Some vs/\ lookup_code(code s)fn vs=Some(body,(ls,sh)) /\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\t=empty_locals u.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]u]eqn:Run;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|];injection E as -> <-.
exists vs,b,ls,rt,u;repeat split;assumption||reflexivity.
Qed.
Definition Ymy9 input(start final:state 64 HostMemory)base scratch:=let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in exists entry last ret,reached QG.entry_call start Yc1t entry/\ evaluate(Yc1t,entry)=(Some(panSem.Return ret),last) /\memory final=memory last/\globals final=globals last/\ Ya entry(strlit "p")base/\Ya entry(strlit "len")(n2w(LENGTH input)) /\ FLOOKUP(globals entry)(strlit "ssz_offs")=Some(ValWord scratch) /\Yn entry si/\ YaBx entry base input 0(Yy6 input) /\ w2n scratch+32<=w2n base/\w2n base+Yy6 input+8<=w2n si/\w2n si<=w2n Yy/\Yy6 input<=134217712.
Theorem YmyA input(start s t:state 64 HostMemory)base scratch ret:mapped start ->reached QG.entry_call start YRI s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n Yy ->be s=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(YRI,s)=(Some(panSem.Return ret),t) ->Ymy9 input start t base scratch.
Proof.
intros M R Hp Sc Low Fit BE Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ R E)as(vs&pc&ls&sh&val&z&last&Args&Look&Visit&Call&_&Cont&Body& ->).
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "input_blob")=Some([],(blob,Comb[One;One])))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(QxR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(proj2(YaMt input base en z val C Hp Al BE Oracle Host Dom Call))as Bytes;destruct(Ybzx input base en z val C Hp Fit Al Oracle Host Dom Call)as(-> &Size&Hnew&Space&Limit&Snew)end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Cb:code b=Yi)by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(returned_tail_actual_state _ _ _ _ _ Body)as(args&pc2&ls2&sh2&end_&Args2&Look2&Run&Same).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))])by(exact(f_equal(fun a=>match a with Some v=>v|None=>[]end)(eq_sym Args2))).
subst args.
assert(Enter:QJ.entry_call b(strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")]pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached QG.entry_call start pc2(set_locals ls2(dec_clock b)))by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP Yi(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_stateless_input,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
lazymatch type of Run with evaluate(_,?entry)=_=>exists entry,end_,ret end.
split;[exact EndR|];split;[exact Run|];split;[rewrite Same;reflexivity|];split;[rewrite Same;reflexivity|];split;[reflexivity|];split;[reflexivity|].
split;[exact(eq_trans Snew Sc)|];split;[exact Hnew|];split;[exact Bytes|];repeat split;assumption.
Qed.
Theorem YmyB input(start s t:state 64 HostMemory)base scratch ret:mapped start ->reached QG.entry_call start(Yh guestFn_decode_host_input)s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n Yy ->be start=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate((Yh guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->Ymy9 input start t base scratch.
Proof.
intros M R Hp Sc Gap Fit BE Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct(YaG Y8r YRI s t ret eq_refl E)as(a&Pre&Tail).
assert(Ra:reached QG.entry_call start YRI a)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(Yc1P(guestHostMemory input)s a Ms(conj Oracle Host)Pre)as(Oa&Ha).
destruct(evaluate_invariants _ _ _ _ Pre)as(_&Shared&_).
exact(YmyA input start a t base scratch ret M Ra ltac:(unfold Yn;rewrite(Yc1O s a _(proj1 Ms)Pre);exact Hp)ltac:(rewrite(Yc1O s a _(proj1 Ms)Pre);exact Sc)Gap Fit(eq_trans(reached_byte_order _ _ _ _ Ra)BE)Align Oa Ha(eq_trans Shared Dom)Tail).
Qed.
Theorem YmyC input(start s t:state 64 HostMemory)base scratch:mapped start ->reached QG.entry_call start Yf4 s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n Yy ->be start=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(Yf4,s)=(None,t) ->Ymy9 input start t base scratch.
Proof.
intros M Site Hp Sc Gap Fit BE Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site))as C.
unfold Yf4 in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:Run;[destruct exit|];try lazymatch type of E with(Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:QJ.entry_call s(strlit "decode_host_input") []pc ls sh)by(exists[];repeat split;assumption||reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached QG.entry_call start pc en)by(eapply reached_child;[exact Site|eapply called_run;exact Entry])end.
rewrite C in L;pose proof(QxR.lookup_body _ _ _ _ _ _ _ _ Ybrl L)as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>pose proof(YmyB input start en u base scratch rv M At Hp Sc Gap Fit BE Al O H Dom Run)as Bytes end.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
exact Bytes.
- destruct(bool_decide _)in E;[|discriminate E];destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_&&_)%bool in E;[|discriminate E].
exfalso;eapply(Y7w Ya1b);[reflexivity|exact E].
Qed.
Theorem YmyD input ctxt s0 k s t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yf4 s ->evaluate(Yf4,s)=(None,t) ->exists base scratch,Yn s base/\ Ymy9 input(set_clock k s0)t base scratch.
Proof.
intros D At Run;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yaa _ _ _ D).
destruct(Yc1g start s Yf4 M Base(Yc1Z _ _ D)eq_refl At)as(scratch&Sc&base&Hp&Low&Fit).
destruct(Yc1q start s Yf4 M Base eq_refl At)as(hp&Ptr&_&_&Align).
unfold Yn in Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(Ya3 _ _ _ _ At)as[(Bad&_)|(p&a&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?en _ _=>exact(Yc1p HostMemory en s M Tail)end. }
assert(O:panSem.ffi s=sourceFfi input)by(exact(eq_trans Ffi(Ybs6 _ _ _ D))).
exists base,scratch;split;[exact Hp|].
exact(YmyC input start s t base scratch M At Hp Sc Low Fit(Yc1z _ _ _ D)Align ltac:(rewrite O;reflexivity)ltac:(rewrite O;reflexivity) (eq_trans(Yajf _ _ _ _ At)(YamC guestAst _ s0 D))Run).
Qed.
Definition YmyE input(start final:state 64 HostMemory)base scratch:=let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yac si(n2w 96)in let np:=(base+n2w 18)%w in exists b z n ret,reached QG.entry_call start YZl b/\ evaluate(YZl,b)=(Some(panSem.Return ret),z) /\memory final=memory z/\globals final=globals z/\ Ya b(strlit "np")np/\Ya b(strlit "nlen")n/\Ya b(strlit "si")si/\ FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch) /\Yn b pl/\ w2n np+w2n n<=w2n si/\w2n scratch+32<=w2n np/\w2n si+96<=w2n pl/\w2n pl<=w2n Yy/\ YaBx b np input 18(w2n n).
Theorem YmyF input(start final:state 64 HostMemory)base scratch:mapped start ->Ymy9 input start final base scratch ->YUG input=62/\YmyE input start final base scratch.
Proof.
intros M(en&last&ret&Visit&Ev&Mem&Glo&P&Len&Sc&Hp&Bytes&Low&Room&Cap&Size).
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*.
set(n:=n2w(LENGTH input):word 64)in*;change(Yy6 input)with(w2n n)in*.
change(w2n si<=2952790016)in Cap.
set(stop:=(base+n)%w).
assert(End:w2n stop=w2n base+w2n n)by(unfold stop;rewrite<- (n2w_w2n n)at 1;apply Yq;change(w2n base+w2n n<18446744073709551616);lia).
assert(Small:w2n scratch+16<dimword 64)by(change(w2n scratch+16<18446744073709551616);lia).
destruct(Yc1x input start en last scratch base n stop ret M Visit Sc ltac:(lia)P Len ltac:(lia)Bytes Ev)as(First&outer&R1&E1&G1&P1&N1&Fit1&Cells1).
destruct(Yc3o start outer last scratch(base+n2w 2)%w(n-n2w 2)%w si stop ret M R1 ltac:(rewrite G1;exact Sc)ltac:(unfold Yn in*;rewrite G1;exact Hp)P1 N1 ltac:(lia)Cap Fit1 E1)as(alloc&done1&wit&R2&E2&M1&G2&P2&O&W&Fit2&Cells2).
destruct(Yc3q start alloc done1 scratch(base+n2w 2)%w wit si ret M R2 ltac:(rewrite G2,G1;exact Sc)ltac:(unfold Yn in*;rewrite G2,G1;exact Hp)P2 O W ltac:(lia)Cap E2)as(b&done2&R3&E3&M2&G3&SiRoom&Hi&Si&Np&Nlen&Min&Cells3).
rewrite<-WORD_ADD_ASSOC,word_add_n2w in Fit2,Np;change(2+16)with 18 in Fit2,Np.
assert(Start:w2n(base+n2w 18)%w=w2n base+18)by(apply Yq;change(w2n base+18<18446744073709551616);lia).
assert(Window:YaBx b(base+n2w 18)%w input(Y6s input) (w2n(wit-n2w 16)%w)).
{ intros j J;rewrite First,<-WORD_ADD_ASSOC,word_add_n2w.
pose proof(Bytes(18+j)ltac:(lia))as Original.
assert(A:w2n(base+n2w(18+j))%w=w2n base+(18+j))by(apply Yq;change(w2n base+(18+j)<18446744073709551616);lia).
assert(B:w2n(byte_align(base+n2w(18+j))%w)<=w2n base+18+j/\w2n base+18+j<w2n(byte_align(base+n2w(18+j))%w)+8).
{ unfold byte_align;rewrite w2n_align,A;change((w2n base+(18+j))/8*8<=w2n base+18+j/\w2n base+18+j<(w2n base+(18+j))/8*8+8);lia. }
assert(S8:w2n(scratch+n2w 8)%w=w2n scratch+8)by(apply Yq;lia).
assert(Dom:memaddrs b=memaddrs en)by(exact(eq_trans(proj2(path_mapped _ _ _ _ M R3))(eq_sym(proj2(path_mapped _ _ _ _ M Visit))))).
assert(BE:be b=be en)by(exact(eq_trans(reached_byte_order _ _ _ _ R3)(eq_sym(reached_byte_order _ _ _ _ Visit)))).
unfold mem_load_byte;rewrite Cells3,Cells2,Cells1,Dom,BE by(try lia;intro Eq;apply(f_equal w2n)in Eq;lia);exact Original. }
pose proof(Yc3r input start b done2 scratch(base+n2w 18)%w(wit-n2w 16)%w stop ret M R3 ltac:(rewrite G3,FLOOKUP_UPDATE,G2,G1;exact Sc)Np Nlen Small Fit2 ltac:(intros j J;apply Window;lia)E3)as Payload.
split;[rewrite Payload,First;reflexivity|].
exists b,done2,(wit-n2w 16)%w,ret;cbn zeta;fold n si;split;[exact R3|];split;[exact E3|].
split;[exact(eq_trans Mem(eq_trans(f_equal fst M1)(f_equal fst M2)))|].
split;[exact(eq_trans Glo(eq_trans(f_equal snd M1)(f_equal snd M2)))|].
split;[exact Np|];split;[exact Nlen|];split;[exact Si|];split;[rewrite G3,FLOOKUP_UPDATE,G2,G1;exact Sc|].
split;[unfold Yn;rewrite G3,FLOOKUP_UPDATE;reflexivity|];split;[lia|];split;[lia|];split;[exact SiRoom|];split;[exact Hi|rewrite First in Window;exact Window].
Qed.
Theorem YmyG input ctxt s0 k s t base name off: (name=strlit "st0" /\off=40) \/ (name=strlit "cd" /\off=56) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yf4 s ->evaluate(Yf4,s)=(None,t) ->Yn s base ->short_table t(Yac base(n2w(LENGTH input)+n2w 8)%w)off.
Proof.
intros Choice D At E Hp;destruct(YmyD input ctxt s0 k s t D At E)as(b&scratch&Hb&Bytes).
unfold Yn in Hp,Hb;rewrite Hp in Hb;injection Hb as<-.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YmyF input(set_clock k s0)t base scratch M Bytes)as(_& (b&z&len&ret&R&Run&Last&Glo&Np&Len&Si&Sc&H&Room&Away&Sep&Fit&_)).
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yac si(n2w 96))in*.
assert(Done:short_table z si off).
{ apply(Ymy8(set_clock k s0)b z name off si scratch ret Choice M R Si).
- change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia.
- destruct Choice as[(_& ->)|(_& ->)];lia.
- split;[exists pl;split;[exact H|lia]|exact Sc].
- exact Run. }
unfold short_table,short_rows in*;rewrite Last,Glo;exact Done.
Qed.
End QexZ.
Module Qexa.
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
Import QN QT QU Qbg QJ QQ QaZ QaX QG QaM QgI Qac QaB Qad Qae Qaa.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaHn Qah Qaw QaHs Qag QaZ QaUv QaUw Qdue Qduf QaS QaUx QaHq QaV0 QcB Qan Qduc QjN Qac QxR Qdup Qae QQ QtU QaHU Qg2 QaB Qar.
Import Parameters.
Import QaB ProtectedGlobal Qac.
Import QaVy Qaa QaS Qan QmQ Qag QcB Qdun Qduo Qdup Qduq.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque guestAst evaluate_decls.
  Theorem YmyH input ctxt s0 k d c p u base:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yf4 d ->evaluate(Yf4,d)=(None,c) ->reached Ynw c p u ->transaction_array_mark p=true ->Yn d base ->let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yac si(n2w 96)in memory c si=panSem.Word pl ->memory c pl=panSem.Word(base+n2w 62)%w ->exists fin t,Yn c fin/\N.max(w2n si+96)(w2n pl+136)<=w2n fin/\reached Ya1m t p u/\mapped t/\YZ t/\Yb5 t YcZ YcY YG/\w2n YG<=w2n si/\w2n si<=w2n pl/\YaJ(w2n fin)(globals t) /\Ya t(strlit "si")si/\memory t si=panSem.Word pl/\memory t pl=panSem.Word(base+n2w 62)%w/\ (forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
Proof.
intros D At Dec Path Mark Hp si pl Obj Raw.
set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YI _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(YchF input ctxt s0 k d c D At Dec)as(other&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
unfold Yn in Hp,Hb;rewrite Hp in Hb;injection Hb as<-;fold si in Si,Layout.
assert(Floor:YaJ(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(transaction_runs_payload_hash c u p si(w2n fin)Mc Si Floor Path Mark)as(h&t&root&Sih&Rth&Mem&Above&Heap&Room&Hi&Rh&Hash&Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yaf _ _ Post Ynw c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(YchI h t si root(Yac root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)ltac:(pose proof(w2n_lt(Yac root(n2w 32)));lia)ltac:(rewrite Mem;apply(YchG _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss&SiRoom&pl' &rq&n&P&_&_&_&_&_&_&Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as<-.
destruct Input as(Sp&PlRoom&_).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite<-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(Yc4F input ctxt s0 k d c D At Dec)as(base' &Hb' &hp' &G' &Span&_).
unfold Yn in Hb';rewrite Hp in Hb';injection Hb' as<-.
change(Yn c hp')in G';unfold Yn in G',Hfin;rewrite Hfin in G';injection G' as<-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaJ(w2n fin)(globals t)).
{ apply(YchK h t _ Mh);[exists(Yac root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yaa _ _ _ D).
destruct(YchY start d c h t base M Base At Dec Rh Hash Hp)as(AtArena&Sponge&Front&BaseCap).
destruct(Yc41 input ctxt s0 k d c D At Dec)as(bb&PtrB&_&_&_&Gap).
unfold Yn in PtrB;rewrite Hp in PtrB;injection PtrB as<-;fold si in Gap.
rewrite Yq in Gap by(change(w2n Yy)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yy)by lia.
assert(PlGap:w2n si<=w2n pl).
{ unfold pl;pose proof(YaAF si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yy-w2n si);lia|apply WORD_LS;lia]))as Space;change(w2n si+96<=w2n(Yac si(n2w 96)))in Space;lia. }
exists fin,t;split;[exact Hfin|];split;[exact Span|];split;[exact Rt|];split;[exact(YI _ _ _ _ Hash Mh)|];split;[exact AtArena|];split;[exact Sponge|];split;[lia|];split;[exact PlGap|];split;[exact A|];split;[unfold Ya;rewrite(proj1(Yy4 _ _ _ _ Hash));exact Sih|].
split;[rewrite Saved by lia;exact Obj|];split;[rewrite Saved by lia;exact Raw|].
intros a AboveSi Inside;apply Saved;lia.
Qed.
Theorem YmyI {F}(s u:state 64 F)p si pl raw st pad top:mapped s ->YZ s ->N.max(w2n si+96)(w2n pl+136)<=top ->YaJ top(globals s) ->Ya s(strlit "si")si ->Ya s(strlit "pl")pl ->memory s si=panSem.Word pl ->memory s pl=panSem.Word raw ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n si<=w2n pl ->reached Qduo.attempt_validation s p u ->transaction_array_mark p=true ->exists v,reached headers_after v p u/\mapped v/\YZ v/\ Ya v(strlit "si")si/\Ya v(strlit "pl")pl/\memory v si=panSem.Word pl/\memory v pl=panSem.Word raw/\ YaJ top(globals v) /\ FLOOKUP(globals v)(strlit "keccak_st")=Some(ValWord st) /\ FLOOKUP(globals v)(strlit "keccak_pad")=Some(ValWord pad) /\ (forall a,w2n si<=w2n a ->w2n a+8<=top ->memory v a=memory s a).
Proof.
intros M(hp&fp&sp&P&O)Wide(other&Ptr&Floor&Cap)Si Pl Obj Raw St Pad As Ap S B Order Path Mark.
rewrite(proj1 P)in Ptr;injection Ptr as<-.
destruct(attempt_passes_headers s u p si(proj1 M)Si Path Mark)as(arr&n&en&mid&ret&A&N&Count&C&D&Mem&G&Ae&Ne&Run&Suffix).
assert(Me:mapped en)by(split;[rewrite C;apply M|rewrite D;apply M]).
assert(Pe:YaH en hp fp sp)by(unfold YaH;rewrite G;exact P).
pose proof(fun a L R Top=>YclE en mid hp fp sp st pad a ret Me Pe O ltac:(rewrite G;exact St)ltac:(rewrite G;exact Pad)As Ap L R Top Run)as Keep.
destruct(Keep si S B ltac:(lia))as(fin&Grow&Pf&Of&SiMem).
destruct(Keep pl ltac:(lia)ltac:(lia)ltac:(lia))as(_&_&_&_&PlMem).
lazymatch type of Suffix with reached _ ?v _ _=>exists v end.
split;[exact Suffix|];split;[exact(YI _ en _ _ Run Me)|].
split;[exists fin,fp,sp;auto|];split;[apply Yat;[discriminate|exact Si]|];split;[apply Yat;[discriminate|exact Pl]|].
split;[change(memory mid si=panSem.Word pl);rewrite SiMem,Mem;exact Obj|];split;[change(memory mid pl=panSem.Word raw);rewrite PlMem,Mem;exact Raw|].
split.
- exists fin;split;[exact(proj1 Pf)|];destruct Of as(_&Bound&_);change(w2n fin<=scratchStart)in Bound;split;[lia|exact Bound].
- destruct(proj1(andb_true_iff _ _)headers_scratch_keys)as(Ks&Kp).
destruct(proj1(andb_true_iff _ _)checked_scratch_keys)as(Ts&Tp).
assert(EnSt:FLOOKUP(globals en)(strlit "keccak_st")=Some(ValWord st))by(rewrite G;exact St).
assert(EnPad:FLOOKUP(globals en)(strlit "keccak_pad")=Some(ValWord pad))by(rewrite G;exact Pad).
split;[exact(eq_trans(Yao _ _ Ts(headers_body,en) (proj1 Me)Ks _ _ Run)EnSt)|split;[exact(eq_trans(Yao _ _ Tp(headers_body,en) (proj1 Me)Kp _ _ Run)EnPad)|]].
intros a Low High;destruct(Keep a ltac:(lia)ltac:(lia)ltac:(lia))as(_&_&_&_&Saved).
change(memory mid a=memory s a);rewrite Saved,Mem;reflexivity.
Qed.
Theorem YmyJ input ctxt s0 k p u array:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)p u ->transaction_array_mark p=true ->Yn u array ->exists base fin v,let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yac si(n2w 96)in reached headers_after v p u/\mapped v/\YZ v/\Ya v(strlit "si")si/\Ya v(strlit "pl")pl/\ memory v si=panSem.Word pl/\memory v pl=panSem.Word(base+n2w 62)%w/\YaJ(w2n fin)(globals v) /\ FLOOKUP(globals v)(strlit "keccak_st")=Some(ValWord YcZ) /\ FLOOKUP(globals v)(strlit "keccak_pad")=Some(ValWord YcY) /\ w2n YG<=w2n si<=w2n pl/\ exists d c,reached QG.entry_call(set_clock k s0)Yf4 d/\evaluate(Yf4,d)=(None,c) /\Yn d base/\Yn c fin/\N.max(w2n si+96)(w2n pl+136)<=w2n fin/\ (forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory v a=memory c a).
Proof.
intros D Path Mark Arr.
destruct(array_decoded_storage input ctxt s0 k p u array D Path Mark Arr)as(d&c&base&At&Dec&Suffix&Hp&_&Obj&Raw&_).
destruct(YmyH input ctxt s0 k d c p u base D At Dec Suffix Mark Hp Obj Raw)as(fin&t&Hfin&Wide&Rt&Mt&Arena& (St&Pad&As&Ap&Pads&Top) &Front&Order&Floor&Si&O&R&Before).
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yac si(n2w 96))in*.
destruct(forwards_verify_call _ t u p si(proj1 Mt)Si Rt Mark)as(b&Rb&Sib&Mem&Gl&Cb&Db).
assert(Mb:mapped b)by(split;[rewrite Cb;apply Mt|rewrite Db;apply Mt]).
assert(Ab:YZ b)by(destruct Arena as(h&fp&sp&P&Or);exists h,fp,sp;split;[unfold YaH;rewrite Gl;exact P|exact Or]).
assert(Ob:memory b si=panSem.Word pl)by(rewrite Mem;exact O).
destruct(attempt_reads_payload b u p si pl Rb Mark Sib Ob)as(V&Plb&Siv).
lazymatch type of V with reached _ ?en _ _=>set(entry:=en)in*end.
assert(Fb:YaJ(w2n fin)(globals b))by(rewrite Gl;exact Floor).
destruct(YmyI entry u p si pl(base+n2w 62)%w YcZ YcY(w2n fin)Mb Ab Wide Fb Siv Plb Ob ltac:(change(memory b pl=panSem.Word(base+n2w 62)%w);rewrite Mem;exact R)ltac:(change(FLOOKUP(globals b)(strlit "keccak_st")=Some(ValWord YcZ));rewrite Gl;exact St)ltac:(change(FLOOKUP(globals b)(strlit "keccak_pad")=Some(ValWord YcY));rewrite Gl;exact Pad)As Ap ltac:(lia)ltac:(lia)Order V Mark)as(v&Tail&Mv&Av&Sv&Pv&ObjV&RawV&Fv&Stv&Padv&After).
exists base,fin,v;cbn zeta;repeat first[assumption|split].
exists d,c;split;[exact At|];split;[exact Dec|];split;[exact Hp|];split;[exact Hfin|];split;[exact Wide|].
intros a Low High;rewrite(After a Low High);change(memory b a=memory c a);rewrite Mem;exact(Before a Low High).
Qed.
End Qexa.
Module Qexb.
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
Import QN QT QU QJ QQ QaX Qa5 QG QaM QgI Qad Qae QZ Qaa.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QxR QjN Qduc QaS Qan Qar QaWD Qdut Qduu Qexa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque guestAst evaluate_decls.
  Theorem YmyK input ctxt s0 k p u array:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->declaredGasLimit input<=200000000 ->reached QG.entry_call(set_clock k s0)p u ->transaction_array_mark p=true ->Yn u array ->exists base fin b,let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yac si(n2w 96)in reached db_bindings b p u/\mapped b/\YZ b/\Ya b(strlit "si")si/\Ya b(strlit "pl")pl/\ YaJ(w2n fin)(globals b) /\ FLOOKUP(globals b)(strlit "keccak_st")=Some(ValWord YcZ) /\ FLOOKUP(globals b)(strlit "keccak_pad")=Some(ValWord YcY) /\w2n YG<=w2n si<=w2n pl/\ Yl b pl 88=panSem.Word(n2w(declaredGasLimit input)) /\5000<=declaredGasLimit input/\ exists d c,reached QG.entry_call(set_clock k s0)Yf4 d/\evaluate(Yf4,d)=(None,c) /\Yn d base/\Yn c fin/\N.max(w2n si+96)(w2n pl+136)<=w2n fin/\ (forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory b a=memory c a).
Proof.
intros D Cap Path Mark Arr;destruct(YmyJ input ctxt s0 k p u array D Path Mark Arr)as(base&fin&h&Rest&M&Arena&Si&Pl&Obj&Raw&Floor&St&Pad&Order&d&c&Site&Dec&Hp&Hfin&Wide&Saved).
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yac si(n2w 96))in*.
destruct(header_gas_layout _ h u p(proj1 M)Rest Mark)as(v&R&View).
assert(L:forall l,strlit "nh"<>l ->strlit "parent"<>l ->FLOOKUP(locals v)l=FLOOKUP(locals h)l).
{ intros l N P;exact(f_equal(fun x=>fst(fst(fst x))) (View l(strlit "heap_ptr")N P ltac:(discriminate)ltac:(discriminate))). }
assert(G:forall g,strlit "block_hashes"<>g ->strlit "block_hashes_n"<>g ->FLOOKUP(globals v)g=FLOOKUP(globals h)g).
{ intros g B N;exact(f_equal(fun x=>snd(fst(fst x))) (View(strlit "si")g ltac:(discriminate)ltac:(discriminate)B N)). }
pose proof(View(strlit "si")(strlit "heap_ptr")ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate))as Fixed.
pose proof(f_equal(fun x=>snd(fst x))Fixed)as Mem;change(memory v=memory h)in Mem.
pose proof(f_equal snd Fixed)as Dom;change(memaddrs v=memaddrs h)in Dom.
assert(Cv:code v=Yi)by(rewrite<-(YlT _ _ _ _ R),(YlT _ _ _ _ Rest);apply M).
assert(Pv:Ya v(strlit "pl")pl)by(unfold Ya;rewrite L by discriminate;exact Pl).
pose proof(Ycld input ctxt s0 k d c base D Site Dec Hp)as Gas;cbn zeta in Gas;fold si pl in Gas.
assert(Limit:Yl v pl 88=panSem.Word(n2w(declaredGasLimit input))).
{ unfold Yl in*;rewrite Mem,Saved;[exact Gas| |];destruct Floor as(hp&_&Span&Hi);rewrite Yq by(change(w2n Yy)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(transaction_database_frame v u p pl _ Cv Pv Limit R Mark)as(b&Rb&Mb&Gb&Pb&Min&Db&Lb).
rewrite w2n_n2w,N.mod_small in Min by(change(declaredGasLimit input<18446744073709551616);lia).
exists base,fin,b;cbn zeta;fold si pl;split;[exact Rb|].
assert(Cb:code b=Yi)by(rewrite<-(YlT _ _ _ _ Rb),(YlT _ _ _ _ R);exact Cv).
split;[split;[exact Cb|rewrite Db,Dom;apply M]|].
split.
{ destruct Arena as(hp&fp&sp& (H&Fp&Sp) &A);exists hp,fp,sp;split;[unfold YaH;rewrite Gb;repeat rewrite G by discriminate;auto|exact A]. }
split;[unfold Ya;rewrite Lb,L by discriminate;exact Si|];split;[exact Pb|].
split;[destruct Floor as(hp&H&Span);exists hp;rewrite Gb,G by discriminate;auto|].
rewrite Gb;repeat rewrite G by discriminate;split;[exact St|];split;[exact Pad|];split;[exact Order|].
split;[unfold Yl in*;rewrite Mb;exact Limit|];split;[exact Min|].
exists d,c;repeat first[assumption|split];intros a Lo Hi;rewrite Mb,Mem;apply Saved;assumption.
Qed.
End Qexb.
Module Qexc.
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
Import QT QU QN Qa0B.
Import Parameters SourceSemantics.
Import QQ QaZ Qay Qaa QbT QZ QTP Qdd QJ Qa0B Qae QaNS Qad.
Import alignment.
Import QaNL QaNS QaNT QJ5 Qbs Qav Qduy Qduw QaWF Qhz QbN Qdv1 QN QT QU QJ QQ QaZ QaX QG QaM QgI Qad Qae Qdd QZ Qaf Qaa.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QxR Qbs QaZ QJ5 Qan QaNS Qhz QUd Qah Qaw QaNL QjN QaWF Qd4 QbY Qduc Qduy Qduw QJ Qdv1 QexV QexZ Qexb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Opaque guestAst evaluate_decls.
  Definition short_at {F}(s:state 64 F)(si:word 64)off high:Prop:=exists arr n,n<1073741824/\ Yl s si off=panSem.Word arr/\Yl s si(off+8)=panSem.Word(n2w n) /\short_rows s arr n/\ (0<n ->w2n si+96<=w2n arr) /\w2n arr+16*n<=high.
Lemma YmyL {F}(s t:state 64 F)(si:word 64)off high:off+16<=96 ->w2n si+96<=high ->high<dimword 64 -> (forall a,w2n si<=w2n a ->w2n a+8<=high ->memory t a=memory s a) ->short_at s si off high ->short_at t si off high.
Proof.
intros In Room Fit Keep(arr&n&Small&A&N&Rows&Above&Top);exists arr,n;split;[exact Small|].
unfold Yl in*;split;[rewrite Keep;[exact A| |];rewrite Yq by lia;lia|].
split;[rewrite Keep;[exact N| |];rewrite Yq by lia;lia|].
split;[|split;[exact Above|exact Top]].
destruct(N.eq_dec n 0)as[->|Pos];[intros i I;lia|specialize(Above ltac:(lia))].
apply(Ymxi s t arr high n Top Fit Rows);intros a Lo Hi;apply Keep;lia.
Qed.
Theorem short_site {F}(s:state 64 F)si off p ls rt high st pad out:Yqp s high st pad out ->mapped s ->Ya s(strlit "si")si ->short_at s si off high ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n out+32<=w2n si ->w2n si+96<=high ->QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)p ls rt ->QbT.Ybq(set_locals ls(dec_clock s))p short_price.
Proof.
intros((tab&fp&sp& (Hp&_) &Base&Limit&A0&B0&C0&Al&_) & (hp&Ptr&End&Cap) &St&Pad&Out)M Si(arr&n&Small&Cell0&Cell&Rows&Above&Top)As Ap S P O Room(vs&Args&Look&Fuel).
rewrite Hp in Ptr;injection Ptr as<-;apply aligned_iff in Al;cbn[witness_database_args extra.OPT_MMAP]in Args.
destruct(eval s(YjY(strlit "si")off))as[a|]eqn:A;[|discriminate Args].
destruct(eval s(YjY(strlit "si")(off+8)))as[b|]eqn:B;[|discriminate Args];injection Args as<-.
destruct(YgT _ _ _ A)as(origin& ->);destruct(YgT _ _ _ B)as(count& ->).
pose proof(YlY _ _ _ _(Ybj _ _ _(n2w off)Si)A)as Match0.
change(Yl s si off=panSem.Word origin)in Match0;rewrite Cell0 in Match0;injection Match0 as<-.
pose proof(YlY _ _ _ _(Ybj _ _ _(n2w(off+8))Si)B)as Match.
change(Yl s si(off+8)=panSem.Word count)in Match;rewrite Cell in Match;injection Match as<-.
unfold lookup_code in Look;rewrite(proj1 M),(proj2(proj2 database_declarations))in Look;destruct(_&&_)%bool in Look;[injection Look as P0 L0 T0;subst p ls rt|discriminate].
lazymatch goal with|- QbT.Ybq ?entry _ _=>set(en:=entry)in*end.
refine(Ymxn en tab n arr st pad out M Hp(conj Base Cap)Al _ Small _ St Pad Out As Ap _ _ _ Rows); [reflexivity|reflexivity|intros Pos;specialize(Above Pos);lia|lia|lia].
Qed.
Lemma YmyM {F}(s u:state 64 F)off key q si high st pad out:mapped s ->Yqp s high st pad out ->Ya s(strlit "si")si ->short_at s si off high ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n out+32<=w2n si ->w2n si+96<=high ->reached(DecCall key One(strlit "nodedb_build")(witness_database_args off)q)s YliU u ->Ybq u YliU short_price \/exists pc ls rt ret t,QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)pc ls rt/\ evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) /\ reached q(set_var key ret(set_locals(locals s)t))YliU u.
Proof.
intros M W Si Cell As Ap S P O Room At.
destruct(Ya3 _ _ _ _ At)as[(Bad&_)|(a&x&Edge&Tail)];[discriminate Bad|].
pose proof(YfE _ _ _ _(proj1 M)Edge)as Cx.
inversion Edge;subst.
- left;match goal with H:QJ.entry_call _ _ _ ?pc ?ls ?rt|-_=>pose proof(short_site s si off pc ls rt high st pad out W M Si Cell As Ap S P O Room H)as Cost;destruct H as(v&A&Look&_);unfold lookup_code in Look;rewrite(proj1 M),(proj2(proj2 database_declarations))in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate]end.
rewrite<-(YliZ _ _ Cx Tail);exact Cost.
- right;do 5 eexists;split;[eassumption|];split;eassumption.
Qed.
Theorem YmyN {F}(s u:state 64 F)si high st pad out:mapped s ->Yqp s high st pad out ->Ya s(strlit "si")si ->short_at s si 40 high ->short_at s si 56 high ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n out+32<=w2n si ->w2n si+96<=high ->high<dimword 64 ->reached(YcR8(strlit "nodedb"))s YliU u ->Ybq u YliU short_price.
Proof.
intros M W Si Nodes Codes As Ap S P O Size Fit Path;rewrite database_bindings_shape in Path.
destruct(YmyM s u 40(strlit "nodedb")_ si high st pad out M W Si Nodes As Ap S P O Size Path)as[Done|(pc&ls&rt&ret&t&Site&Run&Rest)];[exact Done|].
lazymatch type of Rest with reached _ ?x _ _=>set(b:=x)in*end.
pose proof Nodes as(arr0&n&N1&_&N0&_).
destruct(YcRL s t si 40 n(w2n si)high st pad out(strlit "nodedb")pc ls rt ret M W Si N0 N1 As Ap S P O Site Run)as(Mb&Wb&Keep&Loc).
assert(Sib:Ya b(strlit "si")si)by(unfold Ya;rewrite Loc by discriminate;exact Si).
pose proof(YmyL s b si 56 high ltac:(lia)Size Fit Keep Codes)as Codesb.
destruct(YmyM b u 56(strlit "codedb")_ si high st pad out Mb Wb Sib Codesb As Ap S P O Size Rest)as[Done|(q&ls2&rt2&rv&last&Call&End&Tail)];[exact Done|].
destruct YliY as(_&_&_&Closed&_&Off&Hit).
pose proof(YN _ _(proj1 Mb)_ _ Rest)as Cu.
pose proof(YI _ _ _ _ End Mb)as Ml.
lazymatch type of Tail with reached _ ?x _ _=>pose proof(YaR _ _ Closed _ x _ _(proj1 Ml)Off Tail);congruence end.
Qed.
Theorem YmyO input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->declaredGasLimit input<=200000000 ->YbZ QG.entry_call(set_clock k s0)YliU short_price.
Proof.
intros D Gas u r t w Visit Mu Run Good Work.
set(start:=set_clock k s0)in*.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
destruct(Ylia start u(proj1 Map)Visit)as(caller&Entry&Rest).
destruct(Qduc.transaction_array_heap start caller db_bindings Map(Yaa _ _ _ D)eq_refl Entry)as(array&Arr&_).
destruct(YmyK input ctxt s0 k db_bindings caller array D Gas Entry eq_refl Arr)as(base&fin&b&Self&Mb&Ab&Sb&Pb&Floor&St&Pad&Order&Limit&Min&d&c&Site&Dec&Hp&Hfin&Wide&Save).
pose proof(YliS b caller(proj1 Mb)Self)as<-;change(reached(YcR8(strlit "nodedb"))b YliU u)in Rest.
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*;set(pl:=Yac si(n2w 96))in*.
set(high:=w2n fin)in*.
assert(A:w2n si+96<=high)by lia.
assert(B:w2n pl+136<=high)by lia.
assert(Fit:high<dimword 64)by(destruct Floor as(h&_&U&L);change(w2n Yy)with 2952790016 in L;change(high<18446744073709551616);lia).
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
destruct(YcFo(set_clock k s0)d Yf4 M(Yaa _ _ _ D)eq_refl Site)as(out&Init&_&hp&H&Below&_).
unfold Yn in Hp;rewrite Hp in H;injection H as<-.
destruct(YcFo(set_clock k s0)b db_bindings M(Yaa _ _ _ D)eq_refl Entry)as(ptr&Same&Out&_).
rewrite Init in Same;injection Same as<-.
destruct(Yc22 input ctxt s0 k d c D Site Dec)as(h&sc&Ptr&en&last&ret&_&_&_&_&_&_&_&_&_&Span&_).
unfold Yn in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as<-;fold si in Span.
assert(Tables:forall name off,((name=strlit "st0" /\off=40) \/ (name=strlit "cd" /\off=56)) ->short_at b si off high).
{ intros name off Choice;assert(In:off+16<=96)by(destruct Choice as[(_& ->)|(_& ->)];lia).
apply(YmyL c b si off high In A Fit Save).
destruct(YmyG input ctxt s0 k d c base name off Choice D Site Dec Hp)as(arr&n&Small&A0&N0&Rows&Above& (top&Ht&Span0&_)).
unfold Yn in Hfin,Ht;rewrite Hfin in Ht;injection Ht as<-.
exists arr,n;split;[exact Small|split;[exact A0|split;[exact N0|split;[exact Rows|split;[exact Above|exact Span0]]]]]. }
pose proof(Tables(strlit "st0")40(or_introl(conj eq_refl eq_refl)))as Nodes.
pose proof(Tables(strlit "cd")56(or_intror(conj eq_refl eq_refl)))as Codes.
assert(W:Yqp b high YcZ YcY out)by(exact(conj Ab(conj Floor(conj St(conj Pad Out))))).
exact(YmyN b u si high YcZ YcY out Mb W Sb Nodes Codes eq_refl eq_refl ltac:(change(2701132360<=w2n si);change(w2n YG)with 2701132496 in Order;lia)ltac:(change(2701132496<=w2n si);apply Order)ltac:(lia)ltac:(lia)Fit Rest r t w Run Good Work).
Qed.
End Qexc.
Module Qexd.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG Qaj.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qa7 Qad Qaj Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QY Qbg QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 Qac QaQ QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp QaHr QaI6 Qdc QaI7 QaI9 QaIA QaIG QaHx QaHt QaHv QaI4 QaIK QaID QaIF QaI8 QaIJ QaIL QaIM QaIN QaIO QaIP QaIQ QaHy QaIS QaIT QaIV QaIU QaIW QaIZ Q1U QaGe QaGf QaGg.
Import QaIb QaIc QaGh QaIa QaId QaIe QaIf QaIg QaIh QaGw QaIi QaGs QaIj QaIk QaIU QaIm QaIn QaIo QaIp QaIq QaIr QaIV QaIs QaIL QaIt QaIu QaIv QaIR QaIQ QaIw QaIP Qhu QaIx QaIy QaIz Qdv4 Qdv5.
Lemma array_prefix {F} (origin start s:state 64 F)hp n txs:reached QG.entry_call origin payload_hash_body start ->mapped start ->reached payload_hash_body start Yc91 s ->Yn s hp ->2701131776<=w2n hp ->w2n hp<=w2n Yy ->Ya s(strlit "ntx")(n2w n) ->n<=2^32 ->Ya s(strlit "txs")txs ->w2n txs+16*n<=w2n hp ->towards Yc91 s->QexP.fits origin.
Proof. intros Whole M Site H Lo Hi Nw Cap Tx Fit E.
destruct(YLk payload_hash_body start s(strlit "m2")Yc90 hp(path_mapped _ _ _ _ M Site)H Site E)as(b&At&Mb&Lb&Db&Alloc).
assert(Hb:Yn b hp)by(unfold Yn;rewrite(f_equal snd Db:globals b=globals s);exact H).
assert(Nb:Ya b(strlit "ntx")(n2w n))by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;exact Nw).
destruct(Ylin payload_hash_body start b(strlit "roots")(Yc8w "ntx")Yc8z(n*32+32)hp Mb Hb Hi ltac:(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Cap;lia) (Yc92 b "ntx" n Nb)At Alloc)as(c&AtC&Mc&Lc&Mem&Next&Room&Limit&Index).
destruct(dec_to _ _ _ _ payload_hash_body start c AtC Index)as(v&Zero&Inside&Body);injection Zero as<-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))c)in*.
assert(Kept:forall k w,k<>strlit "roots" ->k<>strlit "m2" ->k<>strlit "i" ->Ya s k w ->Ya en k w).
{ intros k w Rk Mk Ik V;unfold en,Ya;cbn[set_var set_locals locals];rewrite Lc,Lb,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence||exact V. }
assert(Ne:Ya en(strlit "ntx")(n2w n))by(apply Kept;congruence||discriminate).
exists en,n,txs;split;[exact(QY.reached_trans _ _ _ _ _ _ Whole Inside)|split;[split;[exact Ne|exists 0;split;[lia|reflexivity]]|change(w2n Yy)with 2952790016 in Limit;split;[lia|split;[apply Kept;congruence||discriminate|lia]]]].
Qed.
Lemma tx_path_bound {F} root(start s:state 64 F)pl txs n:reached root start Y55 s ->Ya s(strlit "pl")pl ->memory s(pl+n2w 32)%w=panSem.Word txs ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->towards Y55 s ->exists b,reached root start Yc91 b/\towards Yc91 b/\ Yx b=Yx s/\Ya b(strlit "txs")txs/\Ya b(strlit "ntx")(n2w n) /\ (forall k w,k<>strlit "txs" ->k<>strlit "ntx" ->Ya s k w ->Ya b k w).
Proof.
intros Site P Tx N E;rewrite installed_tx_stage in Site,E;destruct(dec_to _ _ _ _ root start s Site E)as(v&Read&Here&Tail).
rewrite(Yc93 s pl 32 txs v P Tx Read)in*.
set(c:=set_var(strlit "txs")(ValWord txs)s)in*.
assert(Pc:Ya c(strlit "pl")pl)by(apply Yat;[discriminate|exact P]).
destruct(dec_to _ _ _ _ root start c Here Tail)as(v2&Read2&Inside&Body);rewrite(Yc93 c pl 40(n2w n)v2 Pc N Read2)in*.
eexists;split;[exact Inside|];split;[exact Body|];split;[reflexivity|].
split;[apply Yat;[discriminate|apply YaS]|];split;[apply YaS|].
intros k w A B H;apply Yat;[congruence|apply Yat;congruence].
Qed.
End Qexd.
Module Qexe.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav Qaq QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaS Qg2 QtU Qpy QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaS QaQ QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp Qqp Qfd QaHr QaI6 Qdc QaI7 QaI9 QaIA QaIG QaHx QaHt QaHv QaI4 QaIK QaID QaIF QaI8 QaIJ QaIL QaIM QaIN QaIO QaIP QaIQ QaHy QaIS QaIT QaIV QaIU QaIW QaIZ Q1U QaGe QaGf QaGg.
Import QaIb QaIc QaGh QaIa QaId QaIe QaIf QaIg QaIh QaGw QaIi QaGs QaIj QaIk QaIU QaIm QaIn QaIo QaIp QaIq QaIr QaIV QaIs QaIL QaIt QaIu QaIv QaIR QaIQ QaIw QaIP Qhu QaIx QaIy QaIz QaJ0 QaJ1.
Import QaJ3 QaJ4 QaJ5 QaJ6 Qdug QaJ7 QaJ2 Qdv4 Qexd Qdv8.
Lemma stage_path {F}(origin start s:state 64 F) (ch:word 64)pl txs n:reached QG.entry_call origin payload_hash_body start ->2701131776<=w2n ch ->mapped start ->YaJ(w2n ch)(globals start) ->reached payload_hash_body start Y55 s ->Ya s(strlit "pl")pl ->memory s(pl+n2w 32)%w=panSem.Word txs ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->n<=2^32 ->w2n txs+16*n<=w2n ch ->towards Y55 s ->QexP.fits origin.
Proof.
intros Whole Lo M Floor At P Tx Count Cap Fit E.
assert(Heap:YaJ(w2n ch)(globals s)).
{ refine(Yom payload_hash_body start _(proj1 M)_ Yc9B tx_binding_writers eq_refl eq_refl Floor _ _ At eq_refl).
intros q y args Visit Here;pose proof(YaR _ _(proj1 permanent_sponge_checks)payload_hash_body start q y(proj1 M)eq_refl Visit)as Q.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Q. }
destruct Heap as(hp&H&Gap&Hi).
destruct(tx_path_bound payload_hash_body start s pl txs n At P Tx Count E)as(b&Inside&Run&Data&Btx&Bn&Kb).
assert(Hb:Yn b hp)by(unfold Yn;rewrite(f_equal snd Data:globals b=globals s);exact H).
exact(array_prefix origin start b hp n txs Whole M Inside Hb ltac:(lia)Hi Bn Cap Btx ltac:(lia)Run).
Qed.
Theorem payload_path_funds {F}(origin s:state 64 F)hp pl out scratch:reached QG.entry_call origin payload_hash_body s ->2701131776<=w2n hp ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "pl")pl ->Ya s(strlit "out")out ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->Yc9W(memory s)pl hp scratch ->towards payload_hash_body s ->QexP.fits origin.
Proof.
intros Whole Lo M H Hi P O Sc Room(Low&Gap& (extra&ExtraBound&Extra) & (nwd&WCap&WCount) & (bal&BCap&BCount) &txs&ntx&Tx&TxCount&TCap&TLow&TFit&Sizes)E.
assert(Safe:w2n scratch+32<=dimword 64)by(pose proof(w2n_lt pl);lia).
assert(Floor:YaJ(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(Ylir s hp pl out scratch extra M H Hi P O Sc Safe Gap Extra ExtraBound E)as(b&At&Body&Pb&Ch&Ob&ChFit&W1).
pose proof(Yc9X s b hp scratch pl)as Cell1.
exact(stage_path origin s b hp pl txs ntx Whole Lo M Floor At Pb ltac:(rewrite(Cell1 32 Low Gap ltac:(lia)W1);exact Tx)ltac:(rewrite(Cell1 40 Low Gap ltac:(lia)W1);exact TxCount)TCap TFit Body).
Qed.
End Qexe.
Module Qexf.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QY QiP Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp QaHr QaI6 Qdc QaI7 QaI9 QaIA QaIG QaHx QaHs QaHt QaHv QaI4 QaIK QaID QaIF QaI8 QaIJ QaIL QaIM QaIN QaIO QaIP QaIQ QaHy QaIS QaIT QaIV QaIU QaIW QaIZ Q1U QaGe QaGf QaGg.
Import QaIb QaIc QaGh QaIa QaId QaIe QaIf QaIg QaIh QaGw QaIi QaGs QaIj QaIk QaIU QaIm QaIn QaIo QaIp QaIq QaIr QaIV QaIs QaIL QaIt QaIu QaIv QaIR QaIQ QaIw QaIP Qhu QaIx QaIy QaIz QaJ0 QaJ1 QaJ2 QaJ3 QaJ4 QaJ5 QaJ6 QaJ7 QaJ8 QaLX Qduh QaUw Qdv4 Qdv5 Qexe.
Lemma path_field {F}(origin s:state 64 F)hp si pl ch scratch:reached QG.entry_call origin Yc8N s ->2701131776<=w2n hp ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "si")si ->Ya s(strlit "ch")ch ->memory s(si+n2w 0)%w=panSem.Word pl ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n ch+32<=dimword 64 ->Yc9W(memory s)pl hp scratch ->towards Yc8N s ->QexP.fits origin.
Proof.
intros Whole Lo M H Hi Si Ch Ptr Sc Safe Inputs E;destruct(call_to _ _ _ _ _ Whole E)as(vs&pc&ls&sh&Args&L&Edge&Run).
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "ch")=Some(ValWord ch))in Ch;rewrite Ch in Args;destruct(eval s(Yc8H 0))as[v|]eqn:Read;[|discriminate Args].
rewrite(Yc8O s si 0 v pl Si Ptr Read)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htr_payload")=Some([(strlit "pl",One);(strlit "out",One)],(payload_hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with towards _ ?en=>refine(payload_path_funds origin en hp pl ch scratch Edge Lo M H Hi _ _ Sc Safe Inputs Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem path_request {F}(origin s:state 64 F)ch si out scratch:reached QG.entry_call origin YVM s ->2701131776<=w2n ch ->mapped s ->Yn s ch ->w2n ch<=w2n Yy ->Ya s(strlit "si")si ->Ya s(strlit "out")out ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->YcJt(memory s)si ch scratch ->towards YVM s ->QexP.fits origin.
Proof.
intros Whole Lo M H Hi Si O Sc Room(Ss&Gs&pl&rq&n&Ptr&Cnt&Cap&Rq&Sr&Gr&Table&Inputs)E.
rewrite full_request_hash_shape in E;set(seqbody:=Seq Yc8N Yc8M).
set(alloc:=DecCall(strlit "ch")One(strlit "alloc")[Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)]]seqbody).
destruct(YLk YVM s s(strlit "mark")alloc ch M H(reached_root _ _)E)as(b&Site&Mb&Lb&Db&Alloc).
assert(Hb:Yn b ch)by(unfold Yn;rewrite(f_equal snd Db:globals b=globals s);exact H).
destruct(Ylin YVM s b(strlit "ch") (Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)])seqbody 128 ch Mb Hb Hi ltac:(vm_compute;reflexivity)ltac:(change(eval b(Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)])=Some(ValWord(n2w 128)));reflexivity)Site Alloc)as(c&At&Mc&Lc&Mem&Next&Gap&High&Body).
set(next:=Yac ch(n2w 128))in*;assert(Fit:w2n ch+128<=dimword 64)by(pose proof(w2n_lt next);lia).
assert(Mc0:memory c=memory s)by(exact(eq_trans Mem(f_equal fst Db))).
assert(Sic:Ya c(strlit "si")si)by(unfold Ya;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact Si).
assert(Oc:Ya c(strlit "out")out)by(unfold Ya;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact O).
assert(Ch:Ya c(strlit "ch")ch)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
pose proof(Ylil Yc8N Yc8M c(proj1 Mc)eq_refl Body)as Hash.
destruct length_path_checks as(_&Keys&_);pose proof(proj2(Yaf _ _ Keys YVM s _ _(proj1 M)eq_refl At))as K.
assert(Field:reached QG.entry_call origin Yc8N c).
{ eapply reached_child;[exact(QY.reached_trans _ _ _ _ _ _ Whole At)|apply seq_left_run]. }
exact(path_field origin c next si pl ch scratch Field ltac:(lia)Mc Next High Sic Ch ltac:(rewrite Mc0;exact Ptr) (eq_trans K Sc)ltac:(lia)ltac:(rewrite Mc0;apply(YcJr _ _ ch);[lia|exact Inputs])Hash).
Qed.
Theorem main_path_funds {F}(origin s:state 64 F)si out hp scratch:reached QG.entry_call origin payload_hash_call s ->2701131776<=w2n hp ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "si")si ->Ya s(strlit "root")out ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->YcJt(memory s)si hp scratch ->towards payload_hash_call s ->QexP.fits origin.
Proof.
intros Whole Lo M H Hi Si O Sc Fit I E;destruct(call_to _ _ _ _ _ Whole E)as(vs&pc&ls&rt&Args&Look&Edge&Body).
change(extra.OPT_MMAP(eval s)[loc "si";loc "root"]=Some vs)in Args;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si,O in Args;injection Args as<-.
rewrite(proj1 M)in Look;destruct(YchH _ _ _ _ _ Look)as[-> ->].
lazymatch type of Body with towards _ ?en=>exact(path_request origin en hp si out scratch Edge Lo M H Hi eq_refl eq_refl Sc Fit I Body)end.
Qed.
End Qexf.
Module Qexg.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QY QiP Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import Qf0 Qac QaQ QaY QU.
Import asm.
Import QxR.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QjN QaHG QaHK QaHH Qah Qaw Qbs.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QY QiP Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import Qf0 Qac QaQ QaY QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QjN QaHG QaHK QaHH Qah Qaw Qbs QaHn QaHq Qdud QaHo QaHp.
Definition payload_hash_call:=discard "htr_new_payload_request" [local_arg "si";local_arg "root"].
Definition hash_then_verify:=Seq payload_hash_call Ya1m.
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
Import QN QT QU QaM QJ QQ Qad Q3a Q2t Q5i QaX Q13 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGm QaH7 QaH6 QaH8 QaM QgI QaGn QaGo Qac QLW Qad Qae QaGp QaGk QaGi QaGa Q1U Q13 QaLX.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaHC QaHB QLW QxR QaHF QaHE QjN QaHn QaHK QaHH Qah Qaw Qbs QaHs QaHr Qag QaUv QaUw Qdue QaLX QaJ7 QaIU Qduf.
Local Opaque guestAst evaluate_decls.
Import QaHq QaHp QaHo QaV0 QaUy Qdui Qduj Qaw QY.
Import Qdv4 Qdv5 Qexf QdvB Qdtz QaIw.
Theorem decoder_path_funds input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YNA u ->QexP.fits(set_clock k s0).
Proof.
intros D Path;pose proof tx_loop_body_marked as Mark;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(QdvB.main_crosses_decoder HostMemory _ start _ u YNA M Site Tail Mark)as(d&c&At&Dec&After&Suffix).
pose proof(YI _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(YchF input ctxt s0 k d c D At Dec)as(base&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*.
destruct(Ylin Ynw c c(strlit "root") (panLang.Const(n2w 32))hash_then_verify 32 fin Mc Hfin Cap ltac:(vm_compute;reflexivity)eq_refl(reached_root _ _) (ex_intro _ u Suffix))as(h&A&Mh&Lh&Mem&Heap&Room&Hi&Next).
assert(Rh:reached Ynw c payload_hash_call h)by(eapply reached_child;[exact A|apply seq_left_run]).
pose proof(Ylil payload_hash_call Ya1m h(proj1 Mh)eq_refl Next)as Hash.
assert(Sih:Ya h(strlit "si")si)by(unfold Ya;rewrite Lh,FLOOKUP_UPDATE;exact Si).
assert(Rth:Ya h(strlit "root")fin)by(unfold Ya;rewrite Lh,FLOOKUP_UPDATE;reflexivity).
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yaf _ _ Post Ynw c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
assert(Lo:2701131776<=w2n(Yac fin(n2w 32))).
{ pose proof(YchS start d M(Yaa _ _ _ D)At)as Ad.
pose proof(Qaw.YbLR d c(path_mapped _ _ _ _ M At)Ad Dec)as Ac.
destruct(YchV _ _ Mc Ac Rh)as(hp&fp&sp& (Hh&_) &Bound&_).
unfold Yn in Heap;rewrite Heap in Hh;injection Hh as<-;exact Bound. }
exact(main_path_funds start h si fin(Yac fin(n2w 32))scratch(reached_trans _ _ _ _ _ _ After Rh)Lo Mh Heap Hi Sih Rth(eq_trans Sh Sc)ltac:(pose proof(w2n_lt(Yac fin(n2w 32)));lia)ltac:(rewrite Mem;apply(YchG _ _ fin);[lia|exact Layout])Hash).
Qed.
End Qexg.
Module Qexh.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qay QbM Qao QT QN Qbn.
Open Scope N_scope.
Import QJ.
Import Ast.
Local Opaque Yi evaluate source_work.
Import QeC Qhc QduU.
Open Scope hol_string_scope.
Definition boxes:=take[] (fast_leaves,[]) (Row 21 "htr_pcontainer" [top;(0,19);top]).
Lemma YmyP F:good F boxes.
Proof. apply take_good;[constructor|split;[apply fast_sound|constructor]]. Qed.
Eval vm_compute in snd boxes.
Definition YmyQ(p:prog 64):option N:=match p with|panLang.Call _ f _=>if bool_decide(f=strlit "htr_pcontainer")then option_map rc(plan_price[]boxes 1 p[])else None|_=>None end.
Lemma YmyR {F} p n:YmyQ p=Some n->@Yb1 F YA p n.
Proof.
destruct p;try discriminate;unfold YmyQ.
destruct(bool_decide _);[|discriminate].
destruct(plan_price _ _ _ _ _)as[quote_result|]eqn:B;[|discriminate].
intros[= <-]s r t k M E Nt W.
destruct(YmyP F)as[Env All].
exact(proj1(price_sound _ _ 1 F(known_ok F(fst boxes) (snd boxes)Env All) (any_loop_ok F[] (List.Forall_nil _) (fst boxes)Env)_ s[]quote_result M(knows_none F s)B r t k E Nt W)).
Qed.
End Qexh.
Module Qexi.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qay QbM Qao QT QN Qbn.
Open Scope N_scope.
Import QJ.
Import Ast.
Import Qbx QduU Qyn.
Local Opaque Yi evaluate source_work.
Import QduX.
Import lemmas.
Import QduY Qexh.
Definition sites p:=match YmyQ p with Some n=>Some n|None=>YliN list_fee p end.
Lemma YmyS {F} p n:sites p=Some n->@Yb1 F YA p n.
Proof.
unfold sites;destruct(YmyQ p)eqn:B.
- intros[= <-];exact(YmyR _ _ B).
- exact(YliO list_fee(@list_work)p n).
Qed.
Definition total_requests:=Eval vm_compute in match call_site_quote sites(YaI fast_leaves)QdPi.requests with Some n=>n|None=>0 end.
Print total_requests.
Lemma requests_work {F}:@Yb1 F YA QdPi.requests total_requests.
Proof. refine(Yaak sites YmyS _ fast_sound _ _ _);vm_compute;reflexivity. Qed.
End Qexi.
Module Qexj.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QT QN QQ QdH QdKY QJ QaM QdPh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qa8 QQ QN Qbx QbM.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qgr QN QT QQ QJ Qah QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl QdPi.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaP QeQ QbM QT QN QQ Qds QrN QA0 QBr QCE QDr QdJK QdJJ.
Import QnR Q8A IRBackCapDecoderItems QdIy QdJX.
Import QdJY QJ Qcz Qcg QduB QduM Qdtz QduU QduZ Qfl Qaw Qah.
  Import Qdua Qdub Qexg QkT Qexh Qexi.
Definition thin_loop_fee(g:exp 64)(b:prog 64):option N:=if is_tx b then Some QexP.fee else leaf_loop_fee g b.
Definition thin_payload_fee:N:=Eval vm_compute in match region_quote YmyQ thin_loop_fee(YaI fast_leaves)payload with Some n=>n|None=>0 end.
Definition thin_prices:=fast_leaves|+ (strlit "htr_requests",Qexi.total_requests) |+ (strlit "htr_payload",thin_payload_fee).
Definition thin_merkle:N:=Eval vm_compute in match Yda(YaI thin_prices) (Yh guestFn_htr_new_payload_request)with Some n=>n|None=>0 end.
Print thin_merkle.
Section Phase.
Context {F:Type} (start:state 64 F).
Hypothesis Ms:mapped start.
Hypothesis Base:base_addr start=n2w 2701131776.
Hypothesis Fund:forall u,reached QG.entry_call start YliB u ->QexP.fits start.
Lemma tx_loop_reached:YbZ QG.entry_call start YliB QexP.fee.
Proof. intros u r t k At;exact(QexP.tx_priced start Ms Base(Fund u At)u r t k At). Qed.
Lemma payload_reached:YbZ QG.entry_call start payload thin_payload_fee.
Proof.
refine(Y2d YmyQ thin_loop_fee _(reached QG.entry_call start) (fun _=>true)_(leaves_reached _ start)_ _ _ _ _).
- intros;eapply reached_child;eassumption.
- generalize payload;fix IH 1;intro p;destruct p;cbn[region_checks];destruct(YmyQ _)eqn:E;try solve[apply Ydr;eapply YmyR;exact E|exact I|apply IH|split;apply IH].
destruct o as[[dst[[tag[var h]]|]]|];try exact I;apply IH.
- repeat split;intros price P.
+assert(E:price=QexP.fee)by(revert P;vm_compute;congruence);subst price.
intros s r t k R M Run Nt W;exact(N.le_trans _ _ _(tx_loop_reached s r t k R M Run Nt W) (N.le_add_l _ _)).
+apply Ydr;change(leaf_loop_fee(Yku3 YliC) (loop_part YliC)=Some price)in P.
exact(root_loop(Yku3(site Yku2 payload))_(Yku4(site Yku2 payload))_ price Yktr(proj2(proj2(proj2 Yku5)))P).
- vm_compute;reflexivity.
Qed.
Lemma thin_env:Yhi QG.entry_call start(YaI thin_prices).
Proof.
intros f ps p sh n D Q;unfold YaI,thin_prices in Q;rewrite FLOOKUP_UPDATE in Q.
destruct(decide _)as[E|Ne].
{ subst f;injection Q as<-;destruct YkuQ as(ps' &rt&D');rewrite D in D';injection D' as _ ->_;exact payload_reached. }
rewrite FLOOKUP_UPDATE in Q;destruct(decide _)as[E|N2].
{ subst f;injection Q as<-;destruct requests_decl as(ps' &rt&D');rewrite D in D';injection D' as _ ->_;apply Ydr,Qexi.requests_work. }
apply Ydr;exact(fast_sound _ _ _ _ _ D Q).
Qed.
End Phase.
Theorem path_merkle_phase:forall input ctxt s0 k,evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->YbZ QG.entry_call(set_clock k s0) (Yh guestFn_htr_new_payload_request)thin_merkle.
Proof.
intros input ctxt s0 k D.
assert(Ms:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(Qaw.Yaa _ _ _ D)as B.
refine(YMu _ _(fun _ _=>None)_(thin_env(set_clock k s0)Ms B(fun u=>decoder_path_funds input ctxt s0 k u D))_ _ _ _);[repeat split|vm_compute;reflexivity].
Qed.
End Qexj.
Module Qexk.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX QaN Qa2 Qax Qa7 Qad Qam Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaO QaK QaB QaS Qa1 Qg2 QtU Qpy Qbg QaA QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qd0 Qf0 QaS QhC QaQ QaZ Qaa QU QbC.
Import asm.
Import QaC QxR QaB.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import QhC Qaa Qdo Q4g Q3a Q2t Qd0 Q5i Qa1 QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp QaHr QaI6 Qdc QaI7 QaI9 QaIA QaIG QaHx QaHt QaHv QaI4 QaIK QaID QaIF QaI8 QaIJ QaIL QaIM QaIN QaIO QaIP QhC QaIQ QaHy Qdo QaIS QaIT QaIV QaIU QaIW QaIZ Q1U QaGe QaGf QaGg.
Import QaIb QaA QaIc QaGh QmU QaK QaIa QaId QaIe QaIf QaIg QaIh QaGw QaIi QaGs QaIj QaIk QaIU QaIm QaIn QaIo QaIp QaIq QaIr QaIV QaIs QaIL QaIt QaIu QaIv QaIR QaIQ QaIw QaIP Qhu QaIx QaIy QaIz QaJ0 QaJ1 QaJ2 QaJ3 QaJ4 QaJ5 QaJ6 QaJ7 QaJ8 QgI Q2t Q3a QaJ9 QaJA QaJB QaGX.
Import QaJC ProtectedGlobal.
Import QaJD.
Import ast.
Import QaGc QaJ9 QaJA QaJB QaJC QaJD QaJE QaJF QaJG QexQ.
    Definition cut(mem:word 64->word_lab 64)arr m e:=exists o:N ->N,(forall k,k<m ->o k<=o(k+1)) /\o m=e/\sliced mem arr o m.
Lemma YmyT mem arr n e:cut mem arr n e ->e<=2^32 ->YmxO mem arr n.
Proof. intros(o&Up& <- &Cells)Cap;exists o;split;[split;assumption|exact Cells]. Qed.
Lemma YmyU mem mem' arr m e:cut mem arr m e ->(forall k,k<m ->mem'(Ynm arr k)=mem(Ynm arr k)) ->cut mem' arr m e.
Proof. intros(o&Up&E&Cells)K;exists o;split;[exact Up|split;[exact E|intros k B;rewrite K by exact B;exact(Cells k B)]]. Qed.
Lemma YmyV mem arr e:cut mem arr 0 e.
Proof. exists(fun _=>e);split;[intros;lia|split;[reflexivity|intros k B;lia]]. Qed.
Lemma YmyW(arr:word 64)j k:w2n arr+16*(k+1)<=dimword 64 ->j<k ->Ynm arr j<>Ynm arr k.
Proof. intros Fit Lt Eq;apply(f_equal w2n)in Eq;unfold Ynm in Eq;rewrite !Yq in Eq by lia;lia. Qed.
Lemma YmyX mem mem' arr m a b:cut mem arr m a ->a<=b ->w2n arr+16*(m+1)<=dimword 64 ->mem'(Ynm arr m)=panSem.Word(n2w(b-a)) ->(forall x,x<>Ynm arr m ->mem' x=mem x) ->cut mem' arr(m+1)b.
Proof.
intros(o&Up&E&Cells)Ab Fit W Frame;exists(fun k=>if k<=?m then o k else b).
assert(In:forall k,k<=m ->(if k<=?m then o k else b)=o k)by(intros k B;destruct(N.leb_spec k m);[reflexivity|lia]).
assert(Out:(if m+1<=?m then o(m+1)else b)=b)by(destruct(N.leb_spec(m+1)m);[lia|reflexivity]).
split;[|split;[exact Out|]].
- intros k B;destruct(N.eq_dec k m)as[->|Ne];[rewrite Out,In by lia;lia|rewrite !In by lia;apply Up;lia].
- intros k B;destruct(N.eq_dec k m)as[->|Ne];[rewrite Out,In by lia;rewrite E;exact W|].
rewrite !In by lia;rewrite Frame by(apply YmyW;[exact Fit|lia]);apply Cells;lia.
Qed.
Lemma YmyY {F}(s t:state 64 F)arr j prev curr:Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "o")curr ->Ya s(strlit "prev")prev ->w2n prev<=w2n curr ->j<1073741824 ->w2n arr+16*j<=dimword 64 ->cut(memory s)arr(j-1)(w2n prev) ->evaluate(Ybyp,s)=(None,t) ->cut(memory t)arr j(w2n curr).
Proof.
intros A I O P Mono Small Fit Old E;destruct(N.eq_dec j 0)as[->|Pos];[apply YmyV|].
set(k:=j-1)in*;assert(J:j=k+1)by(unfold k;lia).
rewrite J in I;unfold Ybyp in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Yc9g s k ltac:(lia)I)in E.
change(evaluate(Ybyo,s)=(None,t))in E.
destruct(Yc9f s t(strlit "i") "o" "prev" arr k curr prev A I O P Mono E)as(W&Frame).
rewrite J;exact(YmyX _ _ _ _ _ _ Old Mono ltac:(lia)W Frame).
Qed.
Theorem YmyZ {F}(s t:state 64 F)arr p len first prev j:code s=Yi ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ya s(strlit "first")first ->Ya s(strlit "prev")prev ->Ya s(strlit "i")(n2w j) ->w2n len<=2^32 ->j<1073741824 ->w2n arr+16*(j+1)<=dimword 64 ->cut(memory s)arr(j-1)(w2n prev) ->evaluate(split_row,s)=(None,t) ->exists curr,Ya t(strlit "prev")curr/\w2n curr<=w2n len/\cut(memory t)arr j(w2n curr).
Proof.
intros C A P L Fst Pr I Cap Limit Room Old E;rewrite Ybyt in E.
destruct(Yd3 _ _ _ _ _ _ E)as(v&last&Read&Body& ->);destruct(Yyk _ _ _ _ Read)as(curr& ->).
set(b:=set_var(strlit "o")(ValWord curr)s)in*.
assert(O:Ya b(strlit "o")curr)by apply YaS.
assert(K:forall key w,key<>strlit "o" ->Ya s key w ->Ya b key w)by(intros;apply Yat;congruence).
destruct(Ya5 _ _ _ _ Body)as(u&Check&Next).
destruct(Yc9d b u curr first len prev C O(K(strlit "first")_ ltac:(discriminate)Fst) (K(strlit "len")_ ltac:(discriminate)L) (K(strlit "prev")_ ltac:(discriminate)Pr)Check)as(Range&Same);subst u.
destruct(Ya5 _ _ _ _ Next)as(z&Maybe&Rest).
pose proof(YmyY b z arr j prev curr(K(strlit "arr")_ ltac:(discriminate)A) (K(strlit "i")_ ltac:(discriminate)I)O(K(strlit "prev")_ ltac:(discriminate)Pr) (proj1 Range)Limit ltac:(lia)Old Maybe)as Sizes.
assert(Kept:forall key w,QaN.framed key Ybyp=true ->Ya b key w ->Ya z key w)by(intros key w Test V;unfold Ya;rewrite(QaN.Ybg _ _ Test _ _ _ Maybe Logic.I);exact V).
destruct(Ya5 _ _ _ _ Rest)as(y&Ptr&Bumps).
assert(Oz:Ya z(strlit "o")curr)by(exact(Kept _ _ eq_refl O)).
assert(Pz:Ya z(strlit "p")p)by(exact(Kept _ _ eq_refl(K(strlit "p")_ ltac:(discriminate)P))).
pose proof(Yvy z(strlit "arr")(strlit "i")arr(n2w j)16(Kept _ _ eq_refl(K(strlit "arr")_ ltac:(discriminate)A)) (Kept _ _ eq_refl(K(strlit "i")_ ltac:(discriminate)I)))as Addr.
destruct(YbT _ _ _ _ _ _ Addr(Y4R z "p" "o" p curr Pz Oz)Ptr)as(_&_&Frame).
destruct(Ya5 _ _ _ _ Bumps)as(f&Prev&Inc);destruct(Yc5 _ _ _ _ Prev)as(pv&V& ->).
change(eval y(loc "o")=Some pv)in V;assert(Oy:Ya y(strlit "o")curr)by(unfold Ya;rewrite(proj1(Ybr _ _ _ _ Ptr));exact Oz).
change(eval y(loc "o")=Some(ValWord curr))in Oy;rewrite Oy in V;injection V as<-.
destruct(Yc5 _ _ _ _ Inc)as(iv&_& ->).
exists curr;split;[apply YcJ;[discriminate|apply Yat;[discriminate|apply YaS]]|split;[lia|]].
refine(YmyU(memory z)_ _ _ _ Sizes _);intros k B;change(memory y(Ynm arr k)=memory z(Ynm arr k)).
rewrite Frame;[reflexivity|];intro Eq;apply(f_equal w2n)in Eq;unfold Ynm,Yg1 in Eq;rewrite word_mul_n2w,!Yq in Eq by lia;lia.
Qed.
Theorem Ymya {F} arr p len first n:forall(s t:state 64 F)j prev,code s=Yi ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ya s(strlit "first")first ->Ya s(strlit "count")(n2w n) ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "prev")prev ->j<=n ->n<1073741824 ->w2n len<=2^32 ->w2n arr+16*n<=dimword 64 ->(0<j ->w2n prev<=w2n len) ->cut(memory s)arr(j-1)(w2n prev) ->evaluate(While YPb split_row,s)=(None,t) ->exists last,Ya t(strlit "prev")last/\(0<n ->w2n last<=w2n len) /\cut(memory t)arr(n-1)(w2n last).
Proof.
intros s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t j prev C A P L Fst Count I Pr Le Small Cap Fit Bound Old E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Yc9j s j n I Count Le Small)in E.
destruct(N.ltb_spec j n)as[Next|Stop].
2:{ injection E as<-;replace n with j by lia;exists prev;auto. }
cbn[ValWord negb]in E;change(bool_decide((n2w 1:word 64)=n2w 0))with false in E;cbn[negb]in E.
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(split_row,dec_clock s))as[[r|]u]eqn:Row.
- pose proof(YfU split_row eq_refl _ _ _ Row)as Bad;destruct r;try discriminate E;contradiction.
- destruct(YmyZ(dec_clock s)u arr p len first prev j C A P L Fst Pr I Cap ltac:(lia)ltac:(lia)Old Row)as(last&Prev&Last&Sizes).
pose proof(evaluate_clock _ _ _ _ Row)as Time;change(clock u<=clock s-1)in Time.
assert(K:forall key w,QaN.framed key split_row=true ->Ya s key w ->Ya u key w)by(intros key w Good V;unfold Ya;rewrite(QaN.Ybg _ _ Good _ _ _ Row Logic.I);exact V).
pose proof(YhI(strlit "i")split_row 1 eq_refl(dec_clock s)(n2w j)I)as Inc;rewrite Row,word_add_n2w in Inc.
exact(IH(clock u)ltac:(lia)u eq_refl t(j+1)last(eq_trans(evaluate_code_invariant _ _ _ _ Row)C) (K(strlit "arr")_ eq_refl A)(K(strlit "p")_ eq_refl P)(K(strlit "len")_ eq_refl L)(K(strlit "first")_ eq_refl Fst)(K(strlit "count")_ eq_refl Count)Inc Prev ltac:(lia)Small Cap Fit(fun _=>Last)ltac:(replace(j+1-1)with j by lia;exact Sizes)E).
Qed.
Theorem Ymyb {F}(s t:state 64 F)arr p len first n ret:code s=Yi ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ya s(strlit "first")first ->Ya s(strlit "count")(n2w n) ->n<1073741824 ->w2n len<=2^32 ->w2n arr+16*n<=dimword 64 ->evaluate(Ybyn,s)=(Some(panSem.Return ret),t) ->ret=YSn arr n/\YmxO(memory t)arr n.
Proof.
intros C A P L Fst Count Small Cap Fit E;rewrite Ybz0 in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(i&z& [= <-] &Init& ->).
destruct(returned_decl _ _ _ _ _ _ _ Init)as(v&fin&Read&Body& ->).
assert(V:eval(set_var(strlit "i")(ValWord(n2w 0))s)(loc "first")=Some(ValWord first))by(apply Yat;[discriminate|exact Fst]).
rewrite V in Read;injection Read as<-;lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(K:forall key w,key<>strlit "i" ->key<>strlit "prev" ->Ya s key w ->Ya b key w)by(intros;unfold b;apply Yat;[congruence|apply Yat;congruence]).
destruct(QaA.YdO(While YPb split_row)_ _ _ _(fun st fin r X=>YfU(While YPb split_row)eq_refl st fin _ X)Body)as(u&Loop&Tail).
assert(Ib:Ya b(strlit "i")(n2w 0))by(apply Yat;[discriminate|apply YaS]).
assert(Ab:Ya b(strlit "arr")arr)by(apply K;congruence||discriminate).
assert(Lb:Ya b(strlit "len")len)by(apply K;congruence||discriminate).
assert(Nb:Ya b(strlit "count")(n2w n))by(apply K;congruence||discriminate).
destruct(Ymya arr p len first n b u 0 first C Ab(K(strlit "p")_ ltac:(discriminate)ltac:(discriminate)P)Lb(K(strlit "first")_ ltac:(discriminate)ltac:(discriminate)Fst)Nb Ib ltac:(apply YaS)ltac:(lia)Small Cap Fit ltac:(lia)ltac:(apply YmyV)Loop)as(last&Prev&Bound&Sizes).
assert(Ku:forall key w,QaN.framed key(While YPb split_row)=true ->Ya b key w ->Ya u key w)by(intros key w Good H;unfold Ya;rewrite(QaN.Ybg _ _ Good _ _ _ Loop Logic.I);exact H).
pose proof(Ku(strlit "arr")_ eq_refl Ab)as Au;pose proof(Ku(strlit "count")_ eq_refl Nb)as Nu;pose proof(Ku(strlit "len")_ eq_refl Lb)as Lu.
destruct(Yc4 _ _ _ _ _ _ Tail)as(y&Put&End).
pose proof(proj1(Ybr _ _ _ _ Put))as Ly.
assert(Ay:Ya y(strlit "arr")arr)by(unfold Ya;rewrite Ly;exact Au).
assert(Ny:Ya y(strlit "count")(n2w n))by(unfold Ya;rewrite Ly;exact Nu).
rewrite evaluate_eqn in End;cbn[Ybyz evaluate_body eval loc extra.OPT_MMAP]in End;rewrite Ay,Ny in End;cbn[option.OPTION_BIND option_map]in End;destruct(_<=?_)in End;[injection End as<- <-|discriminate End].
split;[reflexivity|];change(YmxO(memory y)arr n);destruct(N.eq_dec n 0)as[->|Pos];[exact(YmyT _ _ _ 0(YmyV _ _ _)ltac:(lia))|].
set(k:=n-1);assert(Eq:n=k+1)by(unfold k;lia);rewrite Eq in Nu;fold k in Sizes.
destruct(Yc9f u y(strlit "count") "len" "prev" arr k len last Au Nu Lu Prev(Bound ltac:(lia))Put)as(W&Frame).
rewrite Eq;exact(YmyT _ _ _ _(YmyX _ _ _ _ _ _ Sizes(Bound ltac:(lia))ltac:(lia)W Frame)Cap).
Qed.
Theorem Ymyc {F}(s t:state 64 F)hp p len first n ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ya s(strlit "first")first ->Ya s(strlit "count")(n2w n) ->n<1073741824 ->w2n len<=2^32 ->evaluate(Ybye,s)=(Some(panSem.Return ret),t) ->ret=YSn hp n/\YmxO(memory t)hp n/\YaJ(w2n hp+16*n)(globals t).
Proof.
intros M H Hi P L Fst Nw Small Cap E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&fin&Args&Look&Run&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nw in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(Yd8 en z _ val(proj1 M)eq_refl Run)as(arr&Ptr&Room&Limit& -> &_&Gl)end.
change(Yn s arr)in Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-;specialize(Room Hi).
change(w2n hp+w2n(n2w n*n2w 16:word 64)%w<=w2n(Yac hp(n2w n*n2w 16)%w))in Room;rewrite word_mul_n2w,w2n_n2w,N.mod_small in Room by(change(dimword 64)with 18446744073709551616;lia).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in*end;pose proof(YI _ _ _ _ Run M)as Mb.
assert(C:code b=Yi)by exact(proj1 Mb).
assert(K:forall k w,k<>strlit "arr" ->Ya s k w ->Ya b k w)by(intros k w Ne V;unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact V).
pose proof(w2n_lt(Yac hp(n2w n*n2w 16)%w))as Dim;rewrite word_mul_n2w in Dim,Limit.
destruct(Ymyb b fin hp p len first n ret C(YaS _ _ _) (K(strlit "p")_ ltac:(discriminate)P) (K(strlit "len")_ ltac:(discriminate)L)(K(strlit "first")_ ltac:(discriminate)Fst)(K(strlit "count")_ ltac:(discriminate)Nw)Small Cap ltac:(lia)Tail)as(Answer&Sizes).
split;[exact Answer|split;[exact Sizes|]].
exists(Yac hp(n2w n*n2w 16)%w);split;[|rewrite word_mul_n2w;lia].
change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord(Yac hp(n2w n*n2w 16)%w))).
rewrite(ProtectedGlobal.globals_check_sound(strlit "heap_ptr")_(@Yuj F(strlit "heap_ptr")4)Ybyn eq_refl b fin _ C Tail).
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yac hp(n2w n*n2w 16)%w)));rewrite Gl,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Ymyd {F}(s t:state 64 F)hp p len ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n len<=2^32 ->evaluate(YX2,s)=(Some(panSem.Return ret),t) ->exists n,n<1073741824/\ret=YSn hp n/\YmxO(memory t)hp n/\YaJ(w2n hp+16*n)(globals t).
Proof.
intros M H Hi P L Cap E.
destruct(YaG(Yc9n YX2)Ybya _ _ _ eq_refl E)as(u&Low&Decl).
destruct(YPV s u _(n2w 20)(proj1 M)Low)as(_& ->).
destruct(returned_decl(strlit "first")One Ybyb Ybyc _ _ _ Decl)as(v&z&R&Body& ->).
destruct(installed_split_first F s v R)as(first& -> &FirstFit);set(b:=set_var(strlit "first")(ValWord first)s)in*.
destruct(YaG(Yc9n Ybyc) (Dec(strlit "count")One Yc9o Ybyd)_ _ _ eq_refl Body)as(w&Checked&Counted).
destruct(YPV b w _(n2w 21)(proj1 M)Checked)as(_& ->).
destruct(returned_decl _ _ _ _ _ _ _ Counted)as(v&fin&Count&More& ->).
assert(Fb:Ya b(strlit "first")first)by apply YaS.
cbn[Yc9o loc eval]in Count;rewrite Fb in Count;injection Count as<-.
set(cnt:=word_lsr first 2);set(c:=set_var(strlit "count")(ValWord cnt)b)in*.
destruct(YaG(Yc9n Ybyd)Ybye _ _ _ eq_refl More)as(y&Lim&Alloc).
destruct(YPV c y _(n2w 22)(proj1 M)Lim)as(_& ->).
assert(Small:w2n cnt<1073741824)by(unfold cnt;rewrite w2n_lsr;change(w2n first/4<1073741824);change(w2n first<4294967296)in FirstFit;lia).
assert(K:forall k w,k<>strlit "count" ->k<>strlit "first" ->Ya s k w ->Ya c k w)by(intros;unfold c,b;apply Yat;[congruence|apply Yat;congruence]).
exists(w2n cnt);split;[exact Small|];exact(Ymyc c fin hp p len first(w2n cnt)ret M H Hi(K(strlit "p")_ ltac:(discriminate)ltac:(discriminate)P)(K(strlit "len")_ ltac:(discriminate)ltac:(discriminate)L)ltac:(apply Yat;[discriminate|exact Fb])ltac:(rewrite n2w_w2n;apply YaS)Small Cap Alloc).
Qed.
Theorem Ymye {F}(s t:state 64 F)hp p len ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n len<=2^32 ->evaluate(YbyZ,s)=(Some(panSem.Return ret),t) ->exists arr n,ret=YSn arr n/\n<1073741824/\YmxO(memory t)arr n/\(0<n ->arr=hp) /\YaJ(w2n arr+16*n)(globals t).
Proof.
intros M H Hi P L Cap E;change(evaluate(Seq Ybz3 YX2,s)=(Some(panSem.Return ret),t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(G:eval s(Cmp asm.Equal(loc "len")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(len=n2w 0)then n2w 1 else n2w 0)))by(cbn[loc eval];rewrite L;reflexivity).
rewrite(evaluate_eqn Ybz3 s)in E;change Ybz3 with(If(Cmp asm.Equal(loc "len")(panLang.Const(n2w 0))) (panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]))panLang.Skip)in E;cbn[evaluate_body]in E;rewrite G in E.
destruct(bool_decide(len=n2w 0)).
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]),s)with|(None,u)=>evaluate(YX2,u)|(Some _ as r,u)=>(r,u)end=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP option.OPTION_BIND option_map]in E;destruct(_<=?_)in E;[injection E as<- <-|discriminate].
exists(n2w 0),0;split;[reflexivity|];split;[lia|];split;[exact(YmyT _ _ _ 0(YmyV _ _ _)ltac:(lia))|];split;[lia|exists hp;split;[exact H|change(0<=w2n hp<=w2n Yy);lia]].
- change(match evaluate(panLang.Skip,s)with|(None,u)=>evaluate(YX2,u)|(Some _ as r,u)=>(r,u)end=(Some(panSem.Return ret),t))in E.
rewrite(evaluate_eqn panLang.Skip s)in E;destruct(Ymyd s t hp p len ret M H Hi P L Cap E)as(n&Small&Answer&Sizes&Heap).
exists hp,n;auto.
Qed.
Theorem Ymyf {F}(s t:state 64 F)hp p lo hi out:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")hi ->w2n lo<=w2n hi ->w2n hi<=2^32 ->evaluate(YbzM,s)=(Some(panSem.Return out),t) ->exists arr n(b last:state 64 F),n<1073741824/\YmxO(memory b)arr n/\(0<n ->arr=hp) /\ YaJ(w2n arr+16*n)(globals b) /\FLOOKUP(locals b)(strlit "txs")=Some(YSn arr n) /\ (forall k,k<>strlit "txs" ->FLOOKUP(locals b)k=FLOOKUP(locals s)k) /\mapped b/\ (forall start,mapped start ->reached QG.entry_call start YbzM s ->8<=w2n hp ->Ybyk s b hp) /\ evaluate(Yc9r,b)=(Some(panSem.Return out),last) /\memory last=memory t/\globals last=globals t.
Proof.
intros M H Fit P L U Ord Cap E;rewrite payload_split_instruction in E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&Args&Look&Call&Run& ->).
assert(Entry:QJ.entry_call s(strlit "ssz_split_var_list") [Yc9s;Yc9t;panLang.Const(n2w 9223372036854775807)]pc ls rt)by(exists vs;split;[exact Args|];split;[exact Look|];intro Zero;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look,Zero in E;discriminate E).
cbn[extra.OPT_MMAP Yc9s Yc9t loc eval]in Args;rewrite P,L,U in Args;injection Args as<-.
rewrite(proj1 M)in Look;destruct(Yc9u _ _ _ _ _ _ Look)as[-> ->].
assert(B:w2n(hi-lo)%w<=2^32)by(rewrite(word_sub_w2n hi lo ltac:(apply WORD_LS;exact Ord));lia).
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Ymye en z hp(p+(lo+n2w 0))%w(hi-lo)%w val M H Fit ltac:(unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)ltac:(unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)B Call)as(arr&n& -> &Small&Sizes&Where&Heap)end.
lazymatch type of Run with evaluate(_,?b)=_=>exists arr,n,b,last end.
split;[exact Small|];split;[exact Sizes|];split;[exact Where|];split;[exact Heap|].
split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|];split;[intros k Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
split;[exact(YI _ _ _ _ Call M)|].
split;[|auto].
intros start Ms At Low;rewrite payload_split_instruction in At.
lazymatch type of Call with evaluate(_,?st)=_=>assert(R:reached QG.entry_call start YbyZ st)by(eapply reached_child;[exact At|eapply bound_run;exact Entry]);exact(Ybz5 start st z _ hp Ms M R H ltac:(lia)Call)end.
Qed.
Theorem Ymyg {F}(s t:state 64 F)pl arr n out:Ya s(strlit "pl")pl ->FLOOKUP(locals s)(strlit "txs")=Some(YSn arr n) ->w2n pl+136<dimword 64 -> (0<n ->w2n pl+136<=w2n arr) ->w2n arr+16*n<=dimword 64 ->YmxO(memory s)arr n ->evaluate(Yc9r,s)=(Some(panSem.Return out),t) ->exists u,memory u(pl+n2w 32)%w=panSem.Word arr/\memory u(pl+n2w 40)%w=panSem.Word(n2w n) /\YmxO(memory u)arr n/\ (forall a,a<>(pl+n2w 32)%w ->a<>(pl+n2w 40)%w ->memory u a=memory s a) /\locals u=locals s/\globals u=globals s/\ evaluate(Yc9w,u)=(Some(panSem.Return out),t).
Proof.
intros P Tx Fit Apart Span Sizes E.
destruct(Yc4 _ _ _ _ _ _ E)as(b&Put&Rest).
destruct(Yc4 _ _ _ _ _ _ Rest)as(u&Save&End).
destruct(Ybr _ _ _ _ Put)as(Lb&Gb);destruct(Ybr _ _ _ _ Save)as(Lu&Gu).
assert(Pb:Ya b(strlit "pl")pl)by(unfold Ya;rewrite Lb;exact P).
assert(F0:eval s(panLang.RField 0(loc "txs"))=Some(ValWord arr))by(cbn[eval loc];rewrite Tx;reflexivity).
assert(F1:eval b(panLang.RField 1(loc "txs"))=Some(ValWord(n2w n)))by(cbn[eval loc];rewrite Lb,Tx;reflexivity).
destruct(YbT s b _ _ _ _(Ybj s(strlit "pl")pl(n2w 32)P)F0 Put)as(_&W0&R0).
destruct(YbT b u _ _ _ _(Ybj b(strlit "pl")pl(n2w 40)Pb)F1 Save)as(_&W1&R1).
assert(Frame:forall a,a<>(pl+n2w 32)%w ->a<>(pl+n2w 40)%w ->memory u a=memory s a)by(intros;rewrite R1,R0;auto).
exists u;split;[rewrite R1;[exact W0|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia]|];split;[exact W1|].
split;[|split;[exact Frame|split;[congruence|split;[congruence|exact End]]]].
refine(YmxR _ _ _ _ Sizes _);intros j J;rewrite Frame;[reflexivity| |];intro Eq;apply(f_equal w2n)in Eq;unfold Ynm in Eq;rewrite !Yq in Eq by lia;specialize(Apart ltac:(lia));lia.
Qed.
End Qexk.
Module Qexl.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX Qa2 Qax Qa7 Qad Qam Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaO QaK QaB Qa1 Qg2 QtU Qpy Qbg QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QaZ Qaa QU.
Import asm.
Import QxR QaB.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Qaa Q3a Q2t Q5i Qa1 QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QaHG QaHK QaHH QaHn QaHq QgN QaHo QaHp QaHr QaI6 Qdc QaI7 QaI9 QaIA QaIG QaHx QaHt QaHv QaI4 QaIK QaID QaIF QaI8 QaIJ QaIL QaIM QaIN QaIO QaIP QaIQ QaHy QaIS QaIT QaIV QaIU QaIW QaIZ Q1U QaGe QaGf QaGg.
Import QaIb QaIc QaGh QaK QaIa QaId QaIe QaIf QaIg QaIh QaGw QaIi QaGs QaIj QaIk QaIU QaIm QaIn QaIo QaIp QaIq QaIr QaIV QaIs QaIL QaIt QaIu QaIv QaIR QaIQ QaIw QaIP Qhu QaIx QaIy QaIz QaJ0 QaJ1 QaJ2 QaJ3 QaJ4 QaJ5 QaJ6.
Import QaJ7 QaLX QexQ Qexk.
  Definition Ymyh(mem:word 64->word_lab 64)(pl hp scratch:word 64):=w2n scratch+32<=w2n pl/\w2n pl+136<=w2n hp/\Yc9V mem pl 24/\Yc9V mem pl 56/\Yc9V mem pl 72/\ exists txs ntx,mem(pl+n2w 32)%w=panSem.Word txs/\mem(pl+n2w 40)%w=panSem.Word(n2w ntx) /\ntx<=2^32/\ (0<ntx ->w2n scratch+32<=w2n txs) /\w2n txs+16*ntx<=w2n hp/\YmxO mem txs ntx.
Definition Ymyi(mem:word 64->word_lab 64)(si ch scratch:word 64):=w2n scratch+32<=w2n si/\w2n si+40<=w2n ch/\exists pl rq n,mem(si+n2w 0)%w=panSem.Word pl/\ mem(si+n2w 16)%w=panSem.Word(n2w n) /\n<=2^32/\mem(si+n2w 32)%w=panSem.Word rq/\ w2n scratch+32<=w2n rq/\w2n rq+80<=w2n ch/\Yc7g mem rq/\Ymyh mem pl ch scratch.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU Qaa Qax QaM QgI QaO Qda QaK Qbg Qam QaGb QaGt.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIa Q1U QaJG QaJF QaLO QaJ7 Qhu.
Import lemmas.
Theorem Ymyj {F}(s t:state 64 F)pl hp scratch arr n len bal wd out:code s=Yi ->Ya s(strlit "pl")pl ->Ya s(strlit "len")len ->Ya s(strlit "o_bal")bal ->Ya s(strlit "o_wd")wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->w2n scratch+32<=w2n pl ->w2n pl+136<=w2n hp ->Yc9V(memory s)pl 24 ->memory s(pl+n2w 32)%w=panSem.Word arr ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->n<=2^32 ->(0<n ->w2n pl+136<=w2n arr) ->w2n arr+16*n<=w2n hp ->YmxO(memory s)arr n ->evaluate(Yc9w,s)=(Some(panSem.Return out),t) ->out=ValWord pl/\globals t=globals s/\Ymyh(memory t)pl hp scratch.
Proof.
intros Code P L B W Ord Cap Low Room(extra&Bound&Word)Ptr Count N Sep Span Sizes E.
assert(Fit:w2n pl+136<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(YcJR s t pl len bal wd out Code P L B W Fit E)as(Out&G&WCount&BCount&Keep).
split;[exact Out|];split;[exact G|];split;[exact Low|];split;[exact Room|].
assert(Early:forall off,off<48 ->memory t(pl+n2w off)%w=memory s(pl+n2w off)%w)by(intros off H;apply Keep;left;rewrite Yq by lia;lia).
split;[exists extra;rewrite Early by lia;auto|].
split;[exists(w2n(bal-wd)%w/44);split;[rewrite word_sub_w2n by(apply WORD_LS;lia);apply N.le_trans with(m:=w2n bal-w2n wd);[apply N.div_le_upper_bound;lia|lia]|exact WCount]|].
split;[exists(w2n(len-bal)%w);split;[rewrite word_sub_w2n by(apply WORD_LS;lia);lia|rewrite n2w_w2n;exact BCount]|].
exists arr,n;rewrite !Early by lia;split;[exact Ptr|];split;[exact Count|];split;[exact N|];split;[intros Pos;specialize(Sep Pos);lia|];split;[exact Span|].
refine(YmxR _ _ _ _ Sizes _);intros j J;rewrite Keep;[reflexivity|right].
unfold Ynm;rewrite Yq by(pose proof(w2n_lt hp);lia);specialize(Sep ltac:(lia));lia.
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU Qaa Qax QaM QgI QaO Qda QaK Qbg Qam QaGb QaGt.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIa Q1U QaJG QaJF QaLO QaJ7 Qhu.
Import lemmas.
Import QaGc QJ Qae QaGu Qad QQ QaGY.
Import QaLQ.
Theorem Ymyk {F}(start s t:state 64 F)pl hp scratch base lo wd bal len out:mapped start ->mapped s ->reached QG.entry_call start YbzM s ->Yn s hp ->w2n hp<=w2n Yy ->w2n scratch+32<=w2n pl ->w2n pl+136<=w2n hp ->Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")wd ->Ya s(strlit "o_bal")bal ->Ya s(strlit "len")len ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->Yc9V(memory s)pl 24 ->evaluate(YbzM,s)=(Some(panSem.Return out),t) ->exists fin,Yn t fin/\w2n fin<=w2n Yy/\out=ValWord pl/\Ymyh(memory t)pl fin scratch.
Proof.
intros Ms M Site H Hi Low Room P Base Lo W B L O1 O2 Cap(extra&Bound&Extra)E.
pose proof(YcJT(w2n hp)s t _ M ltac:(exists hp;split;[exact H|lia])E I)as(fin&Hp&Final).
destruct(Ymyf s t hp base lo wd out M H Hi Base Lo W O1 ltac:(lia)E)as(arr&n&b&last&Small&Sizes&Where& (top&Top&Space) &Tx&Local&Mb&Frame&Run&Mem&Gl).
assert(Fit:w2n pl+136<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Pl:Ya b(strlit "pl")pl)by(unfold Ya;rewrite Local by discriminate;exact P).
assert(Sep:0<n ->w2n pl+136<=w2n arr)by(intro Pos;rewrite Where by exact Pos;exact Room).
destruct(Ymyg b last pl arr n out Pl Tx Fit Sep ltac:(pose proof(w2n_lt top);lia)Sizes Run)as(u&Ptr&Count&Lens&Untouched&LocU&Gu&End).
assert(Inherit:forall k w,k<>strlit "txs" ->Ya s k w ->Ya u k w)by(intros k w Ne;unfold Ya;rewrite LocU,Local by exact Ne;auto).
assert(Early:memory u(pl+n2w 24)%w=panSem.Word(n2w extra)).
{ rewrite Untouched;[rewrite(Frame start Ms Site ltac:(lia));[exact Extra|rewrite Yq by lia;lia]| |];intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
pose proof(evaluate_code_invariant _ _ _ _ End)as C1;pose proof(evaluate_code_invariant _ _ _ _ Run)as C2.
assert(C:code u=Yi)by(rewrite<-C1,C2;exact(proj1 Mb)).
pose proof(Inherit(strlit "pl")pl ltac:(discriminate)P)as Pu.
pose proof(Inherit(strlit "len")len ltac:(discriminate)L)as Lu.
pose proof(Inherit(strlit "o_bal")bal ltac:(discriminate)B)as Bu.
pose proof(Inherit(strlit "o_wd")wd ltac:(discriminate)W)as Wu.
pose proof(proj1(proj2(YcJR u last pl len bal wd out C Pu Lu Bu Wu Fit End)))as G.
change(FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord fin))in Hp.
rewrite<-Gl,G,Gu,Top in Hp;injection Hp as<-.
destruct(Ymyj u last pl top scratch arr n len bal wd out C Pu Lu Bu Wu O2 Cap Low ltac:(lia)ltac:(exists extra;auto)Ptr Count ltac:(lia)Sep(proj1 Space)Lens End)as(Out&_&Hash).
exists top;split;[unfold Yn;rewrite<-Gl,G,Gu;exact Top|];split;[lia|];split;[exact Out|rewrite<-Mem;exact Hash].
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU Qaa Qax QaM QgI QaO Qda QaK Qbg Qam QaGb QaGt.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIa Q1U QaJG QaJF Qa1 QaIc QaGh QaGe QaGZ QaIg QJ QaJI QaB QQ QaLM QaLQ Qae Qad QaJ7 Q13 QaGc QG.
Import lemmas.
Import QaLR.
Definition Ymyl {F}(t:state 64 F)pl scratch out:=exists fin,Yn t fin/\w2n fin<=w2n Yy/\ out=ValWord pl/\Ymyh(memory t)pl fin scratch.
Theorem Ymym {F}(start s t:state 64 F)hp hash pl base extra lo wd bal len out:mapped start ->mapped s ->reached QG.entry_call start YcA5 s ->Yn s hp ->w2n hp<=w2n Yy ->w2n hash+32<=w2n pl ->w2n pl+136<=w2n hp ->Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->Ya s(strlit "o_extra")extra ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")wd ->Ya s(strlit "o_bal")bal ->Ya s(strlit "len")len ->w2n extra<=w2n lo ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->evaluate(YcA5,s)=(Some(panSem.Return out),t) ->Ymyl t pl hash out.
Proof.
intros Ms M Site H Hi Low Room P Base X Lo W B L A C D Cap E.
destruct(YaG YcJW _ _ _ _ eq_refl E)as(u&Check&Stores).
destruct(YPV s u _(n2w 51)(proj1 M)Check)as(_& ->).
destruct(Yc4 _ _ _ _ _ _ Stores)as(b&Ptr&Next).
destruct(Yc4 _ _ _ _ _ _ Next)as(z&Count&Run).
destruct(Ybr _ _ _ _ Ptr)as(Lb&Gb);destruct(Ybr _ _ _ _ Count)as(Lz&Gz).
assert(T:forall k w,Ya s k w ->Ya z k w)by(intros k w;unfold Ya;rewrite Lz,Lb;auto).
assert(Pb:Ya b(strlit "pl")pl)by(unfold Ya;rewrite Lb;exact P).
assert(V:eval b(Op Sub[loc "o_txs";loc "o_extra"])=Some(ValWord(lo-extra)%w))by(cbn[eval loc extra.OPT_MMAP];rewrite Lb,Lo,X;reflexivity).
destruct(YbT b z _ _ _ _(Ybj b _ _(n2w 24)Pb)V Count)as(_&Written&_).
assert(R:reached QG.entry_call start YbzM z).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Check)]|exact(seq_right_run _ _ _ _ Ptr)]|exact(seq_right_run _ _ _ _ Count)]. }
refine(Ymyk start z t pl hp hash base lo wd bal len out Ms(YI _ _ _ _ Count(YI _ _ _ _ Ptr M))R ltac:(unfold Yn;rewrite Gz,Gb;exact H)Hi Low Room(T _ _ P)(T _ _ Base)(T _ _ Lo)(T _ _ W)(T _ _ B)(T _ _ L)C D Cap _ Run).
exists(w2n(lo-extra)%w);split;[rewrite word_sub_w2n by(apply WORD_LS;lia);lia|rewrite n2w_w2n;exact Written].
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU Qaa Qax QaM QgI QaO Qda QaK Qbg Qam QaGb QaGt.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIa Q1U QaJG QaJF Qa1 QaIc QaGh QaGe QaGZ QaIg QJ QaJI QaB QQ QaLM QaLQ Qae Qad QaJ7 Q13 QaGc QG.
Import lemmas.
Import QaLR.
Import QaLS.
Definition Ymyn keys(p:prog 64):=forall F(start s t:state 64 F)hp hash scratch pl base len out,mapped start ->mapped s ->reached QG.entry_call start p s ->Yn s hp ->w2n hp<=w2n Yy ->w2n hash+32<=w2n pl ->w2n pl+136<=w2n hp ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<dimword 64 ->Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->Ya s(strlit "len")len ->w2n len<=2^32 ->YcJY s keys ->evaluate(p,s)=(Some(panSem.Return out),t) ->Ymyl t pl hash out.
Lemma Ymyo:Ymyn YcA3 YcA4.
Proof.
intros F start s t hp hash scratch pl base len out Ms M Site H Hi Low Room Sc Fit P Base L Cap Vars E.
set(v:=payload_word s);pose proof(YcJZ s YcA3 Vars)as Ready.
destruct(YcJM start s t _ scratch len v out M Site Sc L Ready Fit E)as(u&R&Mu&Loc&Gl&A&B&C&D&Run).
assert(T:forall k w,Ya s k w ->Ya u k w)by(intros k w;unfold Ya;rewrite Loc;auto).
refine(Ymym start u t hp hash pl base(v "o_extra")(v "o_txs")(v "o_wd")(v "o_bal")len out Ms Mu R ltac:(unfold Yn;rewrite Gl;exact H)Hi Low Room(T _ _ P)(T _ _ Base)_ _ _ _(T _ _ L)A B(conj C D)Cap Run);apply T,Ready;cbn;auto.
Qed.
Lemma Ymyp keys key op args p:strlit key<>strlit "pl" ->strlit key<>strlit "p" ->strlit key<>strlit "len" ->Ymyn(key::keys)p ->Ymyn keys(Dec(strlit key)One(Op op args)p).
Proof.
intros Npl Np Nlen Inner F start s t hp hash scratch pl base len out Ms M Site H Hi Low Room Sc Fit P Base L Cap Vars E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&last&V&Tail& ->);destruct(Yyk _ _ _ _ V)as(w& ->).
set(b:=set_var(strlit key)(ValWord w)s)in*.
assert(R:reached QG.entry_call start p b)by(eapply reached_child;[exact Site|eapply dec_run;[exact V|reflexivity]]).
assert(New:YcJY b(key::keys)).
{ intros nm[<-|K];[exists w;apply YaS|];destruct(decide(key=nm))as[->|Ne];[exists w;apply YaS|].
destruct(Vars nm K)as(old&W);exists old;apply Yat;[intro Eq;injection Eq;congruence|exact W]. }
exact(Inner F start b last hp hash scratch pl base len out Ms M R H Hi Low Room Sc Fit(Yat _ _ _ _ _ Npl P)(Yat _ _ _ _ _ Np Base)(Yat _ _ _ _ _ Nlen L)Cap New Tail).
Qed.
Theorem Ymyq:Ymyn[]YcJd.
Proof.
do 4(apply Ymyp;[discriminate|discriminate|discriminate|]).
intros F start s t hp hash scratch pl base len out Ms M Site H Hi Low Room Sc Fit P Base L Cap Vars E.
apply(Ymyo F start s t hp hash scratch pl base len out Ms M Site H Hi Low Room Sc Fit P Base L Cap);[|exact E].
intros k K;apply Vars;cbn[YcA3 List.In]in*;tauto.
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU Qaa Qax QaM QgI QaO Qda QaK Qbg Qam QaGb QaGt.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIa Q1U QaJG QaJF Qa1 QaIc QaGh QaGe QaGZ QaIg QJ QaJI QaB QQ QaLM QaLQ Qae Qad QaJ7 Q13 QaGc QG.
Import lemmas.
Import QaLR QaLS Qer.
Import QaLT.
Lemma Ymyr a e p:Ymyn[]p ->Ymyn[](Seq(panLang.Store a e)p).
Proof.
intros Inner F start s t hp hash scratch pl base len out Ms M Site H Hi Low Room Sc Fit P Base L Cap _ E.
destruct(Yc4 _ _ _ _ _ _ E)as(u&Put&Run);destruct(Ybr _ _ _ _ Put)as(Loc&Gl).
assert(R:reached QG.entry_call start p u)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Put)]).
assert(T:forall k w,Ya s k w ->Ya u k w)by(intros k w;unfold Ya;rewrite Loc;auto).
exact(Inner F start u t hp hash scratch pl base len out Ms(YI _ _ _ _ Put M)R ltac:(unfold Yn;rewrite Gl;exact H)Hi Low Room ltac:(rewrite Gl;exact Sc)Fit(T _ _ P)(T _ _ Base)(T _ _ L)Cap ltac:(intros k Bad;contradiction)Run).
Qed.
Lemma Ymys:Ymyn[]YcJj.
Proof. apply Ymyr,Ymyr,Ymyq. Qed.
Theorem Ymyt {F}(start s t:state 64 F)hp hash scratch base len out:mapped start ->mapped s ->reached QG.entry_call start YcJg s ->Yn s hp ->w2n hp<=w2n Yy ->w2n hash+32<=w2n hp ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<dimword 64 ->Ya s(strlit "p")base ->Ya s(strlit "len")len ->w2n len<=2^32 ->evaluate(YcJg,s)=(Some(panSem.Return out),t) ->Ymyl t hp hash out.
Proof.
intros Ms M Site H Hi Low Sc Fit P L Cap E.
destruct(YaG YcJh YcJi _ _ _ eq_refl E)as(u&Guard&Alloc).
destruct(YPV s u _(n2w 50)(proj1 M)Guard)as(_& ->).
assert(R:reached QG.entry_call start YcJi s)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Guard)]).
destruct(Ybd _ _ _ _ _ _ _ _ Alloc)as(vs&pc&ls&rt&val&z&last&Args&Look&Call&Run& ->).
assert(Entry:QJ.entry_call s(strlit "alloc")[panLang.Const(n2w 136)]pc ls rt).
{ exists vs;split;[exact Args|];split;[exact Look|];exact(YaoZ _ _ _ _ _ _ _ _ Alloc). }
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as Pc Ls Rt;subst pc ls rt|discriminate].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w 136)val(proj1 M)eq_refl Call)as(ptr&Hp&Room&Limit& -> &_&Gl)end.
change(Yn s ptr)in Hp;unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-.
set(top:=Yac hp(n2w 136));set(b:=set_var(strlit "pl")(ValWord hp)(set_locals(locals s)z)).
assert(Rb:reached QG.entry_call start YcJj b)by(eapply reached_child;[exact R|eapply continuation_run;[exact Entry|exact Call|reflexivity|reflexivity]]).
assert(G:globals b=globals s|+ (strlit "heap_ptr",ValWord top))by exact Gl.
apply(Ymys F start b last top hash scratch hp base len out Ms(YI _ _ _ _ Call M)Rb); [unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity|exact Limit|exact Low|exact(Room Hi)|rewrite G,FLOOKUP_UPDATE;exact Sc|exact Fit|apply YaS|apply Yat;[discriminate|exact P]|apply Yat;[discriminate|exact L]|exact Cap|intros k Bad;contradiction|exact Run].
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU Qaa Qax QaM QgI QaO Qda QaK Qbg Qam QaGb QaGt.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIa Q1U QaJG QaJF Qa1 QaIc QaGh QaGe QaGZ QaIg QJ QaJI QaB QQ QaLM QaLQ Qae Qad QaJ7 Q13 QaGc QG.
Import lemmas.
Import QaLR QaLS Qer QaLT Qhu.
Lemma Ymyu mem mem' pl hp hp' scratch scratch':Ymyh mem pl hp scratch ->w2n hp<=w2n hp' ->w2n scratch'<=w2n scratch -> (forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n hp ->mem' a=mem a) ->Ymyh mem' pl hp' scratch'.
Proof.
intros(Low&Room&X&W&B&arr&n&A&Nw&Small&Sep&Span&Sizes)H S Frame.
assert(Field:forall off,off+8<=136 ->mem'(pl+n2w off)%w=mem(pl+n2w off)%w).
{ intros off F;apply Frame;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Count:forall off,off+8<=136 ->Yc9V mem pl off ->Yc9V mem' pl off).
{ intros off Bound(x&Xb&Xv);exists x;rewrite Field by exact Bound;auto. }
split;[lia|];split;[lia|];split;[apply(Count 24);[lia|exact X]|];split;[apply(Count 56);[lia|exact W]|];split;[apply(Count 72);[lia|exact B]|].
exists arr,n;rewrite !Field by lia;split;[exact A|];split;[exact Nw|];split;[exact Small|];split;[intros P;specialize(Sep P);lia|];split;[lia|].
refine(YmxR _ _ _ _ Sizes _);intros j J;rewrite Frame;[reflexivity| |];unfold Ynm;rewrite Yq by(pose proof(w2n_lt hp);lia);specialize(Sep ltac:(lia));lia.
Qed.
End Qexl.
Module Qexm.
Import Qexl.
  Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QaM QgI QaO Qda QaK Qbg Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QaB QQ Qae Qad QG.
Import lemmas.
Import QaLT QaLU QaGj QLW QaH5 Qac Qa4 Qag ProtectedGlobal.
Import QaLV.
Theorem Ymyv {F}(start s t:state 64 F)si pl scratch raw n ret:mapped start ->reached QG.entry_call start YRK s ->Ya s(strlit "si")si ->Yn s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yy ->w2n n<=2^32 ->extra.OPT_MMAP(eval s)Ybzd=Some[ValWord raw;ValWord n] ->evaluate(YRK,s)=(Some(panSem.Return ret),t) ->exists u last hp,reached QG.entry_call start Ybzf u/\evaluate(Ybzf,u)=(Some(panSem.Return ret),last) /\ memory t=memory last/\globals t=globals last/\Yn u hp/\w2n hp<=w2n Yy/\Ya u(strlit "si")si/\ FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch) /\memory u si=panSem.Word pl/\Ymyh(memory u)pl hp(Y4X pl) /\ (forall k,k<>strlit "pl" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k).
Proof.
intros M Site Si H Sc Low Room Hi Cap A E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ Site E)as(vs&pc&ls&rt&val&z&last&Args&Look&Visit&Call&Sh&Cont&Body& ->).
rewrite A in Args;injection Args as<-.
rewrite(proj1 Ms)in Look;destruct(YcJo _ _ _ _ _ Look)as[-> ->].
assert(Before:w2n(Y4X pl)+32=w2n pl)by(apply YcJn;lia).
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(Ymyt start entry z pl(Y4X pl)scratch raw n val M Ms Visit H Hi ltac:(lia)Sc ltac:(pose proof(w2n_lt pl);lia)eq_refl eq_refl Cap Call)as(hp&Hz&Bound& -> &Layout).
destruct(Yc4 _ _ _ _ _ _ Body)as(u&Put&Tail).
lazymatch type of Put with evaluate(_,?b)=_=>set(inst:=b)in*end.
assert(Sib:Ya inst(strlit "si")si)by(apply Yat;[discriminate|exact Si]).
pose proof(Ybj inst(strlit "si")si(n2w 0)Sib)as Dest;rewrite(proj1 WORD_ADD_0)in Dest.
destruct(YbT inst u _(loc "pl")si pl Dest(YaS _ _ _)Put)as(_&W&Rest).
destruct(Ybr _ _ _ _ Put)as(Loc&G).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(YbU(strlit "ssz_offs")_(YbM(strlit "ssz_offs")6)YcJg eq_refl entry z _(proj1 Ms)Call);exact Sc. }
exists u,last,hp;split;[eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]|];split;[exact Tail|].
split;[reflexivity|];split;[reflexivity|];split;[unfold Yn;rewrite G;exact Hz|];split;[exact Bound|].
split;[unfold Ya;rewrite Loc;exact Sib|];split;[rewrite G;exact Sz|];split;[exact W|].
split;[apply(Ymyu(memory z)_ pl hp hp(Y4X pl) (Y4X pl)Layout ltac:(lia)ltac:(lia));intros a Above _;apply Rest;intro Eq;apply(f_equal w2n)in Eq;lia|].
intros k Diff;rewrite Loc;unfold inst;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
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
Import QN QT QU QaM Qda Qbg Qam QJ QQ QaZ QaX QG Qae Qad QaLU QaLV QaGj QaH5 QaH3 QaS QaGu Qc6 Qac.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Ymyw {F}(start s t:state 64 F)si pl scratch raw n ret:mapped start ->reached QG.entry_call start YRK s ->Ya s(strlit "si")si ->Yn s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yy ->w2n n<=2^32 ->extra.OPT_MMAP(eval s)Ybzd=Some[ValWord raw;ValWord n] ->evaluate(YRK,s)=(Some(panSem.Return ret),t) ->exists fin,Yn t fin/\w2n fin<=w2n Yy/\ret=ValWord si/\memory t si=panSem.Word pl/\Ymyh(memory t)pl fin(Y4X pl).
Proof.
intros M Site Si H Sc Low Room Hi Cap A E.
destruct(Ymyv start s t si pl scratch raw n ret M Site Si H Sc Low Room Hi Cap A E)as(u&last&hp&At&Run&Mem&Gl&Hu&Bound&Siu&Su&Word&Layout&_).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Floor:YaJ(w2n hp)(globals last)).
{ exact(Yqo _(Yts(w2n hp))_(decoder_heap_sound(w2n hp))Ybzf ltac:(vm_compute;reflexivity)u last _ Mu ltac:(exists hp;split;[exact Hu|lia])Run Logic.I). }
destruct Floor as(fin&Hfin&Order).
assert(Keep:forall a:word 64,w2n scratch+40<=w2n a ->w2n a+8<=w2n hp ->(a=si \/w2n si+96<=w2n a) ->memory last a=memory u a).
{ intros a Lo Fit Where;apply(Yc0q F start u last si a scratch ret M At);[|pose proof(w2n_lt pl);lia|exact Lo|destruct Where as[->|];[left;lia|right;assumption]|exact Run].
split;[exact Siu|];split;[intros k sh Bad;discriminate Bad|];split;[exact Su|exists hp;auto]. }
pose proof(proj1(proj2 Layout))as PlRoom.
exists fin;split;[unfold Yn;rewrite Gl;exact Hfin|];split;[lia|];split;[exact(Yc0v start u last si ret At Siu Run)|].
rewrite Mem;split;[rewrite Keep;[exact Word|exact Low|lia|left;reflexivity]|].
apply(Ymyu(memory u)_ pl hp fin(Y4X pl)(Y4X pl)Layout ltac:(lia)ltac:(lia)).
intros a Above Fit;rewrite YcJn in Above by lia;apply Keep;[lia|exact Fit|right;lia].
Qed.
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
Import QN QT QU QaM Qda Qbg Qam QJ QQ Qad QaZ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaH3 Qae QaGu Qc6 QaS Qac QLW QaGj QaO QaK Qa4 QaLJ QaLK QaLL QaIi QaIr QaLU QaLV.
Import lemmas.
Theorem Ymyx {F}(start s t:state 64 F)si pl scratch hash np lo vh rq len ret:mapped start ->reached QG.entry_call start YRK s ->Ya s(strlit "si")si ->Yn s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n hash+32<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yy ->Ya s(strlit "np")np ->Ya s(strlit "o_pl")lo ->Ya s(strlit "o_vh")vh ->Ya s(strlit "o_rq")rq ->Ya s(strlit "nlen")len ->w2n lo<=w2n vh ->w2n vh<=w2n rq ->w2n rq<=w2n len ->w2n len<=2^32 ->evaluate(YRK,s)=(Some(panSem.Return ret),t) ->exists fin,Yn t fin/\w2n fin<=w2n Yy/\ret=ValWord si/\Ymyi(memory t)si fin hash.
Proof.
intros M Site Si H Sc Gap Low Room Hi Np Lo Vh Rq Len A B C Cap E.
assert(Args:extra.OPT_MMAP(eval s)Ybzd=Some[ValWord(np+lo)%w;ValWord(vh-lo)%w]).
{ cbn[Ybzd extra.OPT_MMAP loc eval];rewrite Np,Lo,Vh;change(Some[ValWord(np+(lo+n2w 0))%w;ValWord(vh-lo)%w]=Some[ValWord(np+lo)%w;ValWord(vh-lo)%w]);rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(Bound:w2n(vh-lo)%w<=2^32)by(rewrite word_sub_w2n by(apply WORD_LS;lia);lia).
destruct(Ymyw start s t si pl scratch(np+lo)%w(vh-lo)%w ret M Site Si H Sc Gap Room Hi Bound Args E)as(fin&Hfin&High&Out&Obj&Layout).
destruct(Ymyv start s t si pl scratch(np+lo)%w(vh-lo)%w ret M Site Si H Sc Gap Room Hi Bound Args E)as(u&last&hp&At&Run&Mt&Gt&Hu&Hcap&Siu&Su&Ptr&Initial&Vars).
assert(K:forall k w,k<>strlit "pl" ->Ya s k w ->Ya u k w)by(intros k w Diff;unfold Ya;rewrite Vars by exact Diff;auto).
destruct(YcJK start u last si vh rq ret M At Siu(K(strlit "o_vh")_ ltac:(discriminate)Vh) (K(strlit "o_rq")_ ltac:(discriminate)Rq)B ltac:(lia)ltac:(pose proof(w2n_lt pl);lia)Run)as(n&c&z&Size&Max&Stage&Tail&Gz&Mz&Stored&Gc&Vc).
assert(Values:forall k w,k<>strlit "nvh" ->k<>strlit "pl" ->Ya s k w ->Ya c k w)by(intros k w N P Word;unfold Ya;rewrite Vc by exact N;apply K;assumption).
assert(ArgRq:extra.OPT_MMAP(eval c)YcJG=Some[ValWord(np+rq)%w;ValWord(len-rq)%w]).
{ cbn[YcJG extra.OPT_MMAP loc eval];rewrite(Values(strlit "np")_ ltac:(discriminate)ltac:(discriminate)Np), (Values(strlit "o_rq")_ ltac:(discriminate)ltac:(discriminate)Rq),(Values(strlit "nlen")_ ltac:(discriminate)ltac:(discriminate)Len);change(Some[ValWord(np+(rq+n2w 0))%w;ValWord(len-rq)%w]=Some[ValWord(np+rq)%w;ValWord(len-rq)%w]);rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(proj1(proj2 Initial))as PlRoom.
destruct(YcJI start c z si hp scratch(np+rq)%w(len-rq)%w n ret Yc7g ltac:(intros m m' ptr T Keep;apply(Yc8F _ _ _ T);intros off Row;apply Keep;destruct Row as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia)ltac:(intros en end0 rv Map Hp Sc0 P L Call;exact(YcJL en end0 scratch hp(np+rq)%w(len-rq)%w rv Map Hp Sc0 ltac:(lia)Hcap P L ltac:(rewrite word_sub_w2n by(apply WORD_LS;lia);lia)Call))M Stage(Values(strlit "si")_ ltac:(discriminate)ltac:(discriminate)Si)ltac:(unfold Yn;rewrite Gc;exact Hu)ltac:(rewrite Gc;exact Su)Gap ltac:(lia)Hcap Stored ArgRq Tail)as((top&Top&TopFit) &Nvh&Rp&Table).
unfold Yn in Hfin;rewrite Gt,<-Gz,Top in Hfin;injection Hfin as<-.
exists top;split;[unfold Yn;rewrite Gt,<-Gz;exact Top|];split;[exact High|];split;[exact Out|].
split;[exact Low|];split;[lia|];exists pl,hp,n;rewrite(proj1 WORD_ADD_0);split;[exact Obj|];rewrite Mt,<-Mz;split;[exact Nvh|];split;[lia|];split;[exact Rp|];split;[lia|];split;[lia|];split;[exact Table|].
rewrite Mz,<-Mt;refine(Ymyu _ _ pl top top(Y4X pl)hash Layout ltac:(lia)_ ltac:(intros;reflexivity));pose proof(YcJn pl ltac:(lia));lia.
Qed.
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
Import QN QT QU QaM Qda Qbg Qam QJ QQ Qad QaZ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM QgI Qac QaB QLW Qad QaO Qae QaHN QaLG QaHj QaHM QaJK.
Theorem Ymyy {F}(start s t:state 64 F)scratch hash si p len(limit:word 64)ret:mapped start ->reached QG.entry_call start Yc1t s ->Yn s si ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n hash+32<=w2n si ->w2n si<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n p+w2n len<=w2n limit ->w2n limit<=2^32 ->evaluate(Yc1t,s)=(Some(panSem.Return ret),t) ->exists fin,Yn t fin/\w2n fin<=w2n Yy/\ret=ValWord si/\Ymyi(memory t)si fin hash.
Proof.
intros M Site H Sc Gap Low Hi P L Fit Cap E.
destruct(Yc1u start s t scratch p len si limit ret M Site Sc H P L Fit E)as(u&R1&E1&G1&P1&L1&Fit1).
destruct(YcJB start u t scratch(p+n2w 2)%w(len-n2w 2)%w si limit ret M R1 ltac:(rewrite G1;exact Sc)ltac:(unfold Yn;rewrite G1;exact H)P1 L1 Gap Hi Fit1 E1)as(a&t2&wit&R2&E2&D2&G2&Pa&O&W&Fit2).
destruct(Yc3n start a t2 scratch(p+n2w 2)%w wit si ret M R2 ltac:(rewrite G2,G1;exact Sc)ltac:(unfold Yn;rewrite G2,G1;exact H)Pa O W Gap Hi E2)as(b&t3&R3&E3&D3&G3&Room&Top&Sib&Np&NL).
destruct(Yc1s start b t3 si((p+n2w 2)+n2w 16)%w(wit-n2w 16)%w ret R3 Sib Np NL E3)as(o&t4&lo&vh&rq&R4&E4&D4&G4&Sio&Npo&NLo&Lo&Vh&Rq).
assert(So:FLOOKUP(globals o)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G4,G3,FLOOKUP_UPDATE,G2,G1;exact Sc).
destruct(YcAA start o t4 scratch lo vh rq(wit-n2w 16)%w ret M R4 So ltac:(pose proof(w2n_lt si);lia)Lo Vh Rq NLo E4)as(c&R5&E5&L5&G5&A&B&C).
assert(K:forall k w,Ya o k w ->Ya c k w)by(intros k w;unfold Ya;rewrite L5;auto).
set(pl:=Yac si(n2w 96))in*.
destruct(Ymyx start c t4 si pl scratch hash((p+n2w 2)+n2w 16)%w lo vh rq(wit-n2w 16)%w ret M R5(K _ _ Sio)ltac:(unfold Yn;rewrite G5,G4,G3,FLOOKUP_UPDATE;reflexivity)ltac:(rewrite G5;exact So)Gap Low Room Top(K _ _ Npo)(K _ _ Lo)(K _ _ Vh)(K _ _ Rq)(K _ _ NLo)A B C ltac:(lia)E5)as(fin&Hp&CapF&Out&Hash).
pose proof(eq_trans D2(eq_trans D3 D4))as Final;exists fin;split;[unfold Yn;rewrite(f_equal snd Final:globals t=globals t4);exact Hp|].
split;[exact CapF|];split;[exact Out|rewrite(f_equal fst Final:memory t=memory t4);exact Hash].
Qed.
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
Import QN QT QU QaM Qda Qbg Qam QJ QQ Qad QaZ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM QgI Qac QaB QLW Qad QaO Qae QaHN QaLG QaHj QaHM QaJK.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QaGq QfC Qa01 QaHB QLW QxR.
Import QaLa.
Theorem Ymyz input(start s t:state 64 HostMemory)base scratch hash ret:mapped start ->reached QG.entry_call start YRI s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n hash+32<=w2n base ->w2n base<=w2n Yy ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(YRI,s)=(Some(panSem.Return ret),t) ->let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in exists fin,Yn t fin/\w2n fin<=w2n Yy/\ret=ValWord si/\Ymyi(memory t)si fin hash.
Proof.
intros M R Hp Sc Low Hash Fit Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(Ysj _ _ _ _ _ _ _ _ _ _ R E)as(vs&pc&ls&sh&val&z&last&Args&Look&Visit&Call&_&Cont&Body& ->).
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "input_blob")=Some([],(blob,Comb[One;One])))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(QxR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Ybzx input base en z val C Hp Fit Al Oracle Host Dom Call)as(-> &Size&Hnew&Space&Limit&Snew)end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Cb:code b=Yi)by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(YcJx _ _ _ _ _ Body)as(args&pc2&ls2&sh2&end_&Args2&Look2&Run&Mem).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))])by(exact(f_equal(fun a=>match a with Some v=>v|None=>[]end)(eq_sym Args2))).
subst args.
assert(Enter:QJ.entry_call b(strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")]pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached QG.entry_call start pc2(set_locals ls2(dec_clock b)))by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP Yi(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_stateless_input,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*.
lazymatch type of Run with evaluate(_,?en)=_=>destruct(Ymyy start en end_ scratch hash si base(n2w(LENGTH input))si ret M EndR Hnew(eq_trans Snew Sc)ltac:(lia)ltac:(lia)Limit eq_refl eq_refl ltac:(unfold Yy6 in Space;lia)ltac:(change(w2n Yy)with 2952790016 in Limit;lia)Run)as(fin&HpFin&Bound&Out&Layout)end.
exists fin;split;[change(Yn last fin);unfold Yn;rewrite(f_equal snd Mem:globals last=globals end_);exact HpFin|].
split;[exact Bound|];split;[exact Out|change(Ymyi(memory last)si fin hash);rewrite(f_equal fst Mem:memory last=memory end_);exact Layout].
Qed.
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
Import QN QT QU QaM Qda Qbg Qam QJ QQ Qad QaZ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM QgI Qac QaB QLW Qad QaO Qae QaHN QaLG QaHj QaHM QaJK.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QaGq QfC Qa01 QaHB QLW QxR QaLa QaHE Qa38 QaF7 QjN QkL Qsg.
Theorem Ymz0 input(start s t:state 64 HostMemory)base scratch hash ret:mapped start ->reached QG.entry_call start(Yh guestFn_decode_host_input)s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n hash+32<=w2n base ->w2n base<=w2n Yy ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate((Yh guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in exists fin,Yn t fin/\w2n fin<=w2n Yy/\ret=ValWord si/\Ymyi(memory t)si fin hash.
Proof.
intros M R Hp Sc Gap Low Fit Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct(YaG Y8r YRI s t ret eq_refl E)as(a&Pre&Tail).
assert(Ra:reached QG.entry_call start YRI a)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(Yc1P(guestHostMemory input)s a Ms(conj Oracle Host)Pre)as(Oa&Ha).
destruct(evaluate_invariants _ _ _ _ Pre)as(_&Shared&_).
exact(Ymyz input start a t base scratch hash ret M Ra ltac:(unfold Yn;rewrite(Yc1O s a _(proj1 Ms)Pre);exact Hp)ltac:(rewrite(Yc1O s a _(proj1 Ms)Pre);exact Sc)Gap Low Fit Align Oa Ha(eq_trans Shared Dom)Tail).
Qed.
Theorem Ymz1 input(start s t:state 64 HostMemory)base scratch hash:mapped start ->reached QG.entry_call start Yf4 s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n hash+32<=w2n base ->w2n base<=w2n Yy ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(Yf4,s)=(None,t) ->let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in exists fin,Yn t fin/\w2n fin<=w2n Yy/\Ya t(strlit "si")si/\Ymyi(memory t)si fin hash.
Proof.
intros M Site Hp Sc Gap Low Fit Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site))as C.
unfold Yf4 in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:Run;[destruct exit|];try lazymatch type of E with(Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:QJ.entry_call s(strlit "decode_host_input") []pc ls sh)by(exists[];repeat split;assumption||reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached QG.entry_call start pc en)by(eapply reached_child;[exact Site|eapply called_run;exact Entry])end.
rewrite C in L;pose proof(QxR.lookup_body _ _ _ _ _ _ _ _ Ybrl L)as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>destruct(Ymz0 input start en u base scratch hash rv M At Hp Sc Gap Low Fit Al O H Dom Run)as(fin&Hz&Bound&Eq&Layout);subst rv end.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
exists fin;split;[exact Hz|];split;[exact Bound|];split;[apply YaS|exact Layout].
- destruct(bool_decide _)in E;[|discriminate E];destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_&&_)%bool in E;[|discriminate E].
exfalso;eapply(Y7w Ya1b);[reflexivity|exact E].
Qed.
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
Import QN QT QU QaM Qda Qbg Qam QJ QQ Qad QaZ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM QgI Qac QaB QLW Qad QaO Qae QaHN QaLG QaHj QaHM QaJK.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaGq QfC Qa01 QaHB QLW QxR QaLa QaHE Qa38 QaF7 QjN QkL Qsg QaHK QaHL QaHJ QaHI Qah Qaw QtQ Qog Qty Qbs QaHs QaHr Qag Qa4 QaZ.
Local Opaque guestAst evaluate_decls.
Theorem Ymz2 input ctxt s0 k s t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Yf4 s ->evaluate(Yf4,s)=(None,t) ->exists base scratch fin,Yn s base/\w2n scratch+32<=w2n base/\FLOOKUP(globals t)(strlit "ssz_len_chunk")=Some(ValWord scratch) /\Yn t fin/\w2n fin<=w2n Yy/\ let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in Ya t(strlit "si")si/\Ymyi(memory t)si fin scratch.
Proof.
intros D At Run;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yaa _ _ _ D).
destruct(Yc1g start s Yf4 M Base(Yc1Z _ _ D)eq_refl At)as(scratch&Sc&base&Hp&Low&Fit).
destruct(Yc1q start s Yf4 M Base eq_refl At)as(hp&Ptr&_&_&Align).
unfold Yn in Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(Ya3 _ _ _ _ At)as[(Bad&_)|(p&a&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?en _ _=>exact(Yc1p HostMemory en s M Tail)end. }
assert(O:panSem.ffi s=sourceFfi input)by(exact(eq_trans Ffi(Ybs6 _ _ _ D))).
destruct(Yc4K start s Yf4 M Base(Yc4I _ _ D)eq_refl At)as(hash&Sh&h&Hh&Floor&_).
rewrite Hp in Hh;injection Hh as<-.
destruct(Ymz1 input start s t base scratch hash M At Hp Sc Low Floor Fit Align ltac:(rewrite O;reflexivity)ltac:(rewrite O;reflexivity) (eq_trans(Yajf _ _ _ _ At)(YamC guestAst _ s0 D))Run)as(fin&Ht&Bound&Si&Hash).
destruct length_path_checks as(_&Post&_).
assert(Keep:FLOOKUP(globals t)(strlit "ssz_len_chunk")=FLOOKUP(globals s)(strlit "ssz_len_chunk"))by(exact(Yao _ _ Post(Yf4,s) (proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Run)).
exists base,hash,fin;split;[exact Hp|];split;[exact Floor|];split;[exact(eq_trans Keep Sh)|];auto.
Qed.
End Qexm.
Module Qexn.
Import QexQ Qexl Qexm QexU.
  Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav Qaq QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX Qa2 Qa7 Qad Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaS Qg2 QtU Qpy QY QiP Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaS Qac QaQ Qaa QU.
Import asm.
Import QxR.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGV Qa6l.
Import Qaa Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QjN QaHG QaHK QaHH Qah Qaw Qbs QaHn QaHq QgN QaHo QaHp Qqp Qfd QaHr QaI6 Qdc QaI7 QaI9 QaIA QaIG QaHx QaHs QaHt QaHv QaI4 QaIK QaID QaIF QaI8 QaIJ QaIL QaIM QaIN QaIO QaIP QaIQ QaHy QaIS QaIT QaIV QaIU QaIW QaIZ Q1U QaGe QaGf QaGg.
Import QaIb QaIc QaGh QaIa QaId QaIe QaIf QaIg QaIh QaGw QaIi QaGs QaIj QaIk QaIU QaIm QaIn QaIo QaIp QaIq QaIr QaIV QaIs QaIL QaIt QaIu QaIv QaIR QaIQ QaIw QaIP Qhu QaIx QaIy QaIz QaJ0 QaJ1 QaJ2 QaJ3 QaJ4 QaJ5 QaJ6 QaJ7 QaJ8.
Import QaLX.
Lemma Ymz3 mem pl lo hi scratch:w2n lo<=w2n hi ->Ymyh mem pl lo scratch ->Ymyh mem pl hi scratch.
Proof.
intros Le(Sc&Gap&A&B&C&txs&n&P&Nw&Cap&Low&Room&Sizes);split;[exact Sc|];split;[lia|];split;[exact A|];split;[exact B|];split;[exact C|].
exists txs,n;repeat split;try assumption;lia.
Qed.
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
Import QN QT QU Qaa QaM Qda QJ QQ Qad Q3a Q2t Q5i QaX Q13 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGm QaH7 QaH6 QaH8 QaM QgI QaGn QaGo Qac QLW Qad Qae QaGp QaGk QaGi Qaa QaGa Q1U Q13 QaLX.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QaHC QaHB QLW QaHF QaHE QjN QaHn QaHK QaHH Qah Qaw Qbs QaHs QaHr QaI9 QaLX QaIs QaIU QxR QaJ7.
Import QaUw.
Lemma Ymz4 mem si lo hi scratch:w2n lo<=w2n hi ->Ymyi mem si lo scratch ->Ymyi mem si hi scratch.
Proof. intros Gap(S&H&pl&rq&n&Ptr&V&N&R&Sr&Gr&Counts&P);split;[exact S|];split;[lia|].
exists pl,rq,n;split;[exact Ptr|];split;[exact V|];split;[exact N|];split;[exact R|];split;[exact Sr|];split;[lia|];split;[exact Counts|];exact(Ymz3 _ _ _ _ _ Gap P).
Qed.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav Qaq QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX Qa2 Qa7 Qad Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaS Qg2 QtU Qpy QY QiP Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaS Qac QaQ Qaa QU.
Import asm.
Import QxR QaGV Qa6l.
Import Qaa Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QjN QaHG QaHK QaHH Qah Qaw Qbs QaHn QaHq QgN QaHo QaHp Qqp Qfd QaHr QaI6 Qdc QaI7 QaI9 QaIA QaIG QaHx QaHs QaHt QaHv QaI4 QaIK QaID QaIF QaI8 QaIJ QaIL QaIM QaIN QaIO QaIP QaIQ QaHy QaIS QaIT QaIV QaIU QaIW QaIZ Q1U QaGe QaGf QaGg.
Import QaIb QaIc QaGh QaIa QaId QaIe QaIf QaIg QaIh QaGw QaIi QaGs QaIj QaIk QaIU QaIm QaIn QaIo QaIp QaIq QaIr QaIV QaIs QaIL QaIt QaIu QaIv QaIR QaIQ QaIw QaIP Qhu QaIx QaIy QaIz Qdv4 Qdv5.
Import Qexd.
Lemma Ymz5 {F} (origin start s:state 64 F)hp n txs scratch:FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->(0<n ->w2n scratch+32<=w2n txs) ->YmxO(memory s)txs n ->reached QG.entry_call origin payload_hash_body start ->mapped start ->reached payload_hash_body start Yc91 s ->Yn s hp ->2701131776<=w2n hp ->w2n hp<=w2n Yy ->Ya s(strlit "ntx")(n2w n) ->n<=2^32 ->Ya s(strlit "txs")txs ->w2n txs+16*n<=w2n hp ->towards Yc91 s->QexU.spanned origin.
Proof. intros Sc Safe Low Spans Whole M Site H Lo Hi Nw Cap Tx Fit E.
destruct(YLk payload_hash_body start s(strlit "m2")Yc90 hp(path_mapped _ _ _ _ M Site)H Site E)as(b&At&Mb&Lb&Db&Alloc).
assert(Hb:Yn b hp)by(unfold Yn;rewrite(f_equal snd Db:globals b=globals s);exact H).
assert(Nb:Ya b(strlit "ntx")(n2w n))by(unfold Ya;rewrite Lb,FLOOKUP_UPDATE;exact Nw).
destruct(Ylin payload_hash_body start b(strlit "roots")(Yc8w "ntx")Yc8z(n*32+32)hp Mb Hb Hi ltac:(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Cap;lia) (Yc92 b "ntx" n Nb)At Alloc)as(c&AtC&Mc&Lc&Mem&Next&Room&Limit&Index).
destruct(dec_to _ _ _ _ payload_hash_body start c AtC Index)as(v&Zero&Inside&Body);injection Zero as<-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))c)in*.
assert(Kept:forall k w,k<>strlit "roots" ->k<>strlit "m2" ->k<>strlit "i" ->Ya s k w ->Ya en k w).
{ intros k w Rk Mk Ik V;unfold en,Ya;cbn[set_var set_locals locals];rewrite Lc,Lb,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence||exact V. }
assert(Ne:Ya en(strlit "ntx")(n2w n))by(apply Kept;congruence||discriminate).
assert(Site2:reached payload_hash_body start Yc8y en)by exact Inside.
destruct length_path_checks as(_&Keys&_);pose proof(proj2(Yaf _ _ Keys payload_hash_body start _ _(proj1 M)eq_refl Inside))as Key.
assert(Me:memory en=memory s)by(exact(eq_trans Mem(f_equal fst Db))).
assert(R:Ya en(strlit "roots")hp)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite Lc,!FLOOKUP_UPDATE;reflexivity).
change(w2n Yy)with 2952790016 in Limit.
exists en,n,txs,hp,scratch;split;[exact(QY.reached_trans _ _ _ _ _ _ Whole Inside)|].
split;[split;[exact Ne|exists 0;split;[lia|reflexivity]]|].
split;[lia|]. split;[apply Kept;congruence||discriminate|]. split;[exact R|].
split;[exists(Yac hp(n2w(n*32+32)));split;[exact Next|change(w2n Yy)with 2952790016;lia]|].
split;[exact(eq_trans Key Sc)|]. split;[exact Safe|]. split;[exact Low|]. split;[exact Fit|]. split;[lia|rewrite Me;exact Spans].
Qed.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav Qaq QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX Qa2 Qa7 Qad Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaS Qg2 QtU Qpy QY QiP Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaS Qac QaQ Qaa QU.
Import asm.
Import QxR QaGV Qa6l.
Import Qaa Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QjN QaHG QaHK QaHH Qah Qaw Qbs QaHn QaHq QgN QaHo QaHp Qqp Qfd QaHr QaI6 Qdc QaI7 QaI9 QaIA QaIG QaHx QaHs QaHt QaHv QaI4 QaIK QaID QaIF QaI8 QaIJ QaIL QaIM QaIN QaIO QaIP QaIQ QaHy QaIS QaIT QaIV QaIU QaIW QaIZ Q1U QaGe QaGf QaGg.
Import QaIb QaIc QaGh QaIa QaId QaIe QaIf QaIg QaIh QaGw QaIi QaGs QaIj QaIk QaIU QaIm QaIn QaIo QaIp QaIq QaIr QaIV QaIs QaIL QaIt QaIu QaIv QaIR QaIQ QaIw QaIP Qhu QaIx QaIy QaIz QaJ0 QaJ1.
Import QaJ3 QaJ4 QaJ5 QaJ6 Qdug QaJ7 QaJ2 Qdv4 Qexd Qdv8.
Import Qexe.
Lemma Ymz6 {F}(origin start s:state 64 F) (ch:word 64)pl txs n scratch:FLOOKUP(globals start)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n scratch+32<=dimword 64 ->(0<n ->w2n scratch+32<=w2n txs) ->YmxO(memory s)txs n ->reached QG.entry_call origin payload_hash_body start ->2701131776<=w2n ch ->mapped start ->YaJ(w2n ch)(globals start) ->reached payload_hash_body start Y55 s ->Ya s(strlit "pl")pl ->memory s(pl+n2w 32)%w=panSem.Word txs ->memory s(pl+n2w 40)%w=panSem.Word(n2w n) ->n<=2^32 ->w2n txs+16*n<=w2n ch ->towards Y55 s ->QexU.spanned origin.
Proof.
intros Sc Safe Low Spans Whole Lo M Floor At P Tx Count Cap Fit E.
assert(Heap:YaJ(w2n ch)(globals s)).
{ refine(Yom payload_hash_body start _(proj1 M)_ Yc9B tx_binding_writers eq_refl eq_refl Floor _ _ At eq_refl).
intros q y args Visit Here;pose proof(YaR _ _(proj1 permanent_sponge_checks)payload_hash_body start q y(proj1 M)eq_refl Visit)as Q.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Q. }
destruct Heap as(hp&H&Gap&Hi).
destruct(tx_path_bound payload_hash_body start s pl txs n At P Tx Count E)as(b&Inside&Run&Data&Btx&Bn&Kb).
assert(Hb:Yn b hp)by(unfold Yn;rewrite(f_equal snd Data:globals b=globals s);exact H).
exact(Ymz5 origin start b hp n txs scratch Sc Safe Low ltac:(rewrite(f_equal fst Data:memory b=memory s);exact Spans)Whole M Inside Hb ltac:(lia)Hi Bn Cap Btx ltac:(lia)Run).
Qed.
Theorem Ymz7 {F}(origin s:state 64 F)hp pl out scratch:reached QG.entry_call origin payload_hash_body s ->2701131776<=w2n hp ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "pl")pl ->Ya s(strlit "out")out ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->Ymyh(memory s)pl hp scratch ->towards payload_hash_body s ->QexU.spanned origin.
Proof.
intros Whole Lo M H Hi P O Sc Room(Low&Gap& (extra&ExtraBound&Extra) & (nwd&WCap&WCount) & (bal&BCap&BCount) &txs&ntx&Tx&TxCount&TCap&TLow&TFit&Sizes)E.
assert(Safe:w2n scratch+32<=dimword 64)by(pose proof(w2n_lt pl);lia).
assert(Floor:YaJ(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(Ylir s hp pl out scratch extra M H Hi P O Sc Safe Gap Extra ExtraBound E)as(b&At&Body&Pb&Ch&Ob&ChFit&W1).
pose proof(Yc9X s b hp scratch pl)as Cell1.
exact(Ymz6 origin s b hp pl txs ntx scratch Sc Safe TLow ltac:(refine(YmxR _ _ _ _ Sizes _);intros j J;specialize(TLow ltac:(lia));apply W1;unfold Ynm;rewrite Yq by(pose proof(w2n_lt hp);lia);[lia|right;lia])Whole Lo M Floor At Pb ltac:(rewrite(Cell1 32 Low Gap ltac:(lia)W1);exact Tx)ltac:(rewrite(Cell1 40 Low Gap ltac:(lia)W1);exact TxCount)TCap TFit Body).
Qed.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav Qaq QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX Qa2 Qa7 Qad Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaS Qg2 QtU Qpy QY QiP Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaS Qac QaQ Qaa QU.
Import asm.
Import QxR QaGV Qa6l.
Import Qaa Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QjN QaHG QaHK QaHH Qah Qaw Qbs QaHn QaHq QgN QaHo QaHp Qqp Qfd QaHr QaI6 Qdc QaI7 QaI9 QaIA QaIG QaHx QaHs QaHt QaHv QaI4 QaIK QaID QaIF QaI8 QaIJ QaIL QaIM QaIN QaIO QaIP QaIQ QaHy QaIS QaIT QaIV QaIU QaIW QaIZ Q1U QaGe QaGf QaGg.
Import QaIb QaIc QaGh QaIa QaId QaIe QaIf QaIg QaIh QaGw QaIi QaGs QaIj QaIk QaIU QaIm QaIn QaIo QaIp QaIq QaIr QaIV QaIs QaIL QaIt QaIu QaIv QaIR QaIQ QaIw QaIP Qhu QaIx QaIy QaIz QaJ0 QaJ1 QaJ2 QaJ3 QaJ4 QaJ5 QaJ6 QaJ7 QaJ8 QaLX Qduh QaUw Qdv4 Qdv5 Qexe.
Import Qexf.
Lemma Ymz8 {F}(origin s:state 64 F)hp si pl ch scratch:reached QG.entry_call origin Yc8N s ->2701131776<=w2n hp ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "si")si ->Ya s(strlit "ch")ch ->memory s(si+n2w 0)%w=panSem.Word pl ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n ch+32<=dimword 64 ->Ymyh(memory s)pl hp scratch ->towards Yc8N s ->QexU.spanned origin.
Proof.
intros Whole Lo M H Hi Si Ch Ptr Sc Safe Inputs E;destruct(call_to _ _ _ _ _ Whole E)as(vs&pc&ls&sh&Args&L&Edge&Run).
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "ch")=Some(ValWord ch))in Ch;rewrite Ch in Args;destruct(eval s(Yc8H 0))as[v|]eqn:Read;[|discriminate Args].
rewrite(Yc8O s si 0 v pl Si Ptr Read)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htr_payload")=Some([(strlit "pl",One);(strlit "out",One)],(payload_hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with towards _ ?en=>refine(Ymz7 origin en hp pl ch scratch Edge Lo M H Hi _ _ Sc Safe Inputs Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem Ymz9 {F}(origin s:state 64 F)ch si out scratch:reached QG.entry_call origin YVM s ->2701131776<=w2n ch ->mapped s ->Yn s ch ->w2n ch<=w2n Yy ->Ya s(strlit "si")si ->Ya s(strlit "out")out ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->Ymyi(memory s)si ch scratch ->towards YVM s ->QexU.spanned origin.
Proof.
intros Whole Lo M H Hi Si O Sc Room(Ss&Gs&pl&rq&n&Ptr&Cnt&Cap&Rq&Sr&Gr&Table&Inputs)E.
rewrite full_request_hash_shape in E;set(seqbody:=Seq Yc8N Yc8M).
set(alloc:=DecCall(strlit "ch")One(strlit "alloc")[Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)]]seqbody).
destruct(YLk YVM s s(strlit "mark")alloc ch M H(reached_root _ _)E)as(b&Site&Mb&Lb&Db&Alloc).
assert(Hb:Yn b ch)by(unfold Yn;rewrite(f_equal snd Db:globals b=globals s);exact H).
destruct(Ylin YVM s b(strlit "ch") (Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)])seqbody 128 ch Mb Hb Hi ltac:(vm_compute;reflexivity)ltac:(change(eval b(Panop Mul[panLang.Const(n2w 4);panLang.Const(n2w 32)])=Some(ValWord(n2w 128)));reflexivity)Site Alloc)as(c&At&Mc&Lc&Mem&Next&Gap&High&Body).
set(next:=Yac ch(n2w 128))in*;assert(Fit:w2n ch+128<=dimword 64)by(pose proof(w2n_lt next);lia).
assert(Mc0:memory c=memory s)by(exact(eq_trans Mem(f_equal fst Db))).
assert(Sic:Ya c(strlit "si")si)by(unfold Ya;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact Si).
assert(Oc:Ya c(strlit "out")out)by(unfold Ya;rewrite Lc,Lb,!FLOOKUP_UPDATE;exact O).
assert(Ch:Ya c(strlit "ch")ch)by(unfold Ya;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
pose proof(Ylil Yc8N Yc8M c(proj1 Mc)eq_refl Body)as Hash.
destruct length_path_checks as(_&Keys&_);pose proof(proj2(Yaf _ _ Keys YVM s _ _(proj1 M)eq_refl At))as K.
assert(Field:reached QG.entry_call origin Yc8N c).
{ eapply reached_child;[exact(QY.reached_trans _ _ _ _ _ _ Whole At)|apply seq_left_run]. }
exact(Ymz8 origin c next si pl ch scratch Field ltac:(lia)Mc Next High Sic Ch ltac:(rewrite Mc0;exact Ptr) (eq_trans K Sc)ltac:(lia)ltac:(rewrite Mc0;apply(Ymz3 _ _ ch);[lia|exact Inputs])Hash).
Qed.
Theorem YmzA {F}(origin s:state 64 F)si out hp scratch:reached QG.entry_call origin payload_hash_call s ->2701131776<=w2n hp ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "si")si ->Ya s(strlit "root")out ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->w2n out+32<=dimword 64 ->Ymyi(memory s)si hp scratch ->towards payload_hash_call s ->QexU.spanned origin.
Proof.
intros Whole Lo M H Hi Si O Sc Fit I E;destruct(call_to _ _ _ _ _ Whole E)as(vs&pc&ls&rt&Args&Look&Edge&Body).
change(extra.OPT_MMAP(eval s)[loc "si";loc "root"]=Some vs)in Args;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si,O in Args;injection Args as<-.
rewrite(proj1 M)in Look;destruct(YchH _ _ _ _ _ Look)as[-> ->].
lazymatch type of Body with towards _ ?en=>exact(Ymz9 origin en hp si out scratch Edge Lo M H Hi eq_refl eq_refl Sc Fit I Body)end.
Qed.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav Qaq QaH QG.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX Qa2 Qa7 Qad Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaS Qg2 QtU Qpy QY QiP Qae.
Import alignment.
Import Qag Qf0 QaS Qac QaQ Qaa QU.
Import asm.
Import QxR QaGV Qa6l.
Import Qaa Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QjN QaHG QaHK QaHH Qah Qaw Qbs.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav Qaq QaH QG.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX Qa2 Qa7 Qad Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaS Qg2 QtU Qpy QY QiP Qae.
Import alignment.
Import Qag Qf0 QaS Qac QaQ Qaa QU.
Import asm.
Import QxR QaGV Qa6l.
Import Qaa Q3a Q2t Q5i QaGZ Q1U QgI QaGa QaGb QaGY QaGd QaGi QaGj QaGk QaGl QaGn QaGm QaGo QaGp QaGe.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q13 QaHA QaH6 QaHB QLW QaHC QaHE QaHF QjN QaHG QaHK QaHH Qah Qaw Qbs QaHn QaHq Qdud QaHo QaHp Qqp Qfd.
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
Import QN QT QU Qda QJ QQ Q3a Q2t Q5i QaX QG QaGm QaH7 QaH6 QaH8 QaM QgI QaGn QaGo Qac QLW Qad Qae QaGp QaGk QaGi Qaa QaGa Q1U Q13 QaLX.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import QaHC QaHB QLW QxR QaHF QaHE QjN QaHn QaHK QaHH Qah Qbs QaHs QaHr Qag QaUw Qdue QaLX QaJ7 QaIU Qduf QaS QaHq QaHp QaHo QaV0 QaUy Qdui Qduj Qaw QY Qdv4 Qdv5 Qexf QdvB Qdtz QaIw.
Local Opaque evaluate Yi guestAst evaluate_decls.
Import Qexg.
Theorem YmzB input ctxt s0 k u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YNA u ->QexU.spanned(set_clock k s0).
Proof.
intros D Path;pose proof tx_loop_body_marked as Mark;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&en&Edge&Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(QdvB.main_crosses_decoder HostMemory _ start _ u YNA M Site Tail Mark)as(d&c&At&Dec&After&Suffix).
pose proof(YI _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(Ymz2 input ctxt s0 k d c D At Dec)as(base&scratch&fin&Hb&Low&Sc&Hfin&Cap&Si&Layout).
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*.
destruct(Ylin Ynw c c(strlit "root") (panLang.Const(n2w 32))hash_then_verify 32 fin Mc Hfin Cap ltac:(vm_compute;reflexivity)eq_refl(reached_root _ _) (ex_intro _ u Suffix))as(h&A&Mh&Lh&Mem&Heap&Room&Hi&Next).
assert(Rh:reached Ynw c payload_hash_call h)by(eapply reached_child;[exact A|apply seq_left_run]).
pose proof(Ylil payload_hash_call Ya1m h(proj1 Mh)eq_refl Next)as Hash.
assert(Sih:Ya h(strlit "si")si)by(unfold Ya;rewrite Lh,FLOOKUP_UPDATE;exact Si).
assert(Rth:Ya h(strlit "root")fin)by(unfold Ya;rewrite Lh,FLOOKUP_UPDATE;reflexivity).
destruct length_path_checks as(_&Post&_);pose proof(proj2(Yaf _ _ Post Ynw c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
assert(Lo:2701131776<=w2n(Yac fin(n2w 32))).
{ pose proof(YchS start d M(Yaa _ _ _ D)At)as Ad.
pose proof(Qaw.YbLR d c(path_mapped _ _ _ _ M At)Ad Dec)as Ac.
destruct(YchV _ _ Mc Ac Rh)as(hp&fp&sp& (Hh&_) &Bound&_).
unfold Yn in Heap;rewrite Heap in Hh;injection Hh as<-;exact Bound. }
exact(YmzA start h si fin(Yac fin(n2w 32))scratch(reached_trans _ _ _ _ _ _ After Rh)Lo Mh Heap Hi Sih Rth(eq_trans Sh Sc)ltac:(pose proof(w2n_lt(Yac fin(n2w 32)));lia)ltac:(rewrite Mem;apply(Ymz4 _ _ fin);[lia|exact Layout])Hash).
Qed.
End Qexn.
Module Qexo.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QeQ QT QN QQ QdH QdKY QJ QaM QdPh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT Qa8 QQ QN Qbx QbM.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qgr QN QT QQ QJ Qah QbY QwD QpE Qhj Qa3 QaH.
Import FrameIterationWork Qbx Qsy Qa2 Qem.
Import Qfl QdPi.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaP QeQ QbM QT QN QQ Qds QrN QA0 QBr QCE QDr QdJK QdJJ.
Import QnR Q8A IRBackCapDecoderItems QdIy QdJX.
Import QdJY QJ Qcg QduB QduM Qdtz QduU QduZ Qfl Qaw Qah Qexj QexU Qexn.
  Import Qdua Qdub QkT Qexh Qexi.
Definition thin_loop_fee(g:exp 64)(b:prog 64):option N:=if is_tx b then Some QexU.fee else leaf_loop_fee g b.
Definition thin_payload_fee:N:=Eval vm_compute in match region_quote YmyQ thin_loop_fee(YaI fast_leaves)payload with Some n=>n|None=>0 end.
Definition thin_prices:=fast_leaves|+ (strlit "htr_requests",Qexi.total_requests) |+ (strlit "htr_payload",thin_payload_fee).
Definition thin_merkle:N:=Eval vm_compute in match Yda(YaI thin_prices) (Yh guestFn_htr_new_payload_request)with Some n=>n|None=>0 end.
Print thin_merkle.
Section Phase.
Context {F:Type} (start:state 64 F).
Hypothesis Ms:mapped start.
Hypothesis Base:base_addr start=n2w 2701131776.
Hypothesis Fund:forall u,reached QG.entry_call start YliB u ->QexU.spanned start.
Lemma tx_loop_reached:YbZ QG.entry_call start YliB QexU.fee.
Proof. intros u r t k At;exact(QexU.tx_priced start Ms Base(Fund u At)u r t k At). Qed.
Lemma payload_reached:YbZ QG.entry_call start payload thin_payload_fee.
Proof.
refine(Y2d YmyQ thin_loop_fee _(reached QG.entry_call start) (fun _=>true)_(leaves_reached _ start)_ _ _ _ _).
- intros;eapply reached_child;eassumption.
- generalize payload;fix IH 1;intro p;destruct p;cbn[region_checks];destruct(YmyQ _)eqn:E;try solve[apply Ydr;eapply YmyR;exact E|exact I|apply IH|split;apply IH].
destruct o as[[dst[[tag[var h]]|]]|];try exact I;apply IH.
- repeat split;intros price P.
+assert(E:price=QexU.fee)by(revert P;vm_compute;congruence);subst price.
intros s r t k R M Run Nt W;exact(N.le_trans _ _ _(tx_loop_reached s r t k R M Run Nt W) (N.le_add_l _ _)).
+apply Ydr;change(leaf_loop_fee(Yku3 YliC) (loop_part YliC)=Some price)in P.
exact(root_loop(Yku3(site Yku2 payload))_(Yku4(site Yku2 payload))_ price Yktr(proj2(proj2(proj2 Yku5)))P).
- vm_compute;reflexivity.
Qed.
Lemma thin_env:Yhi QG.entry_call start(YaI thin_prices).
Proof.
intros f ps p sh n D Q;unfold YaI,thin_prices in Q;rewrite FLOOKUP_UPDATE in Q.
destruct(decide _)as[E|Ne].
{ subst f;injection Q as<-;destruct YkuQ as(ps' &rt&D');rewrite D in D';injection D' as _ ->_;exact payload_reached. }
rewrite FLOOKUP_UPDATE in Q;destruct(decide _)as[E|N2].
{ subst f;injection Q as<-;destruct requests_decl as(ps' &rt&D');rewrite D in D';injection D' as _ ->_;apply Ydr,Qexi.requests_work. }
apply Ydr;exact(fast_sound _ _ _ _ _ D Q).
Qed.
End Phase.
Theorem path_merkle_phase:forall input ctxt s0 k,evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->YbZ QG.entry_call(set_clock k s0) (Yh guestFn_htr_new_payload_request)thin_merkle.
Proof.
intros input ctxt s0 k D.
assert(Ms:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(Qaw.Yaa _ _ _ D)as B.
refine(YMu _ _(fun _ _=>None)_(thin_env(set_clock k s0)Ms B(fun u=>YmzB input ctxt s0 k u D))_ _ _ _);[repeat split|vm_compute;reflexivity].
Qed.
End Qexo.
Module Qexp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgP QaXK Qa6 QJ Qg1 QaN Qdb Qaj QT QN QU Qdd QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX QaZI.
Lemma route_after_seq {F} p q ds(s h:state 64 F)target:follows_route(seq_second::ds)(Seq p q)s target h ->p<>q ->exists u,evaluate(p,s)=(None,u) /\follows_route ds q u target h.
Proof.
intros(b&u&D&E&Rest)Diff;injection D as<-;inversion E;subst;try congruence;eauto.
Qed.
Lemma route_after_decl {F} k sh e p ds(s h:state 64 F)target:follows_route(declaration_tail::ds)(Dec k sh e p)s target h ->exists v,eval s e=Some v/\follows_route ds p(set_var k v s)target h.
Proof. intros(b&u&D&E&Rest);injection D as<-;inversion E;subst;eauto. Qed.
Theorem header_binding_scan_data {F}(s h:state 64 F)pl arr n:code s=Yi ->Ya s(strlit "pl")pl ->memory s(pl+n2w 32)%w=Word arr ->memory s(pl+n2w 40)%w=Word(n2w n) ->n<9223372036854775808 ->follows_route Ycx5 Yev s Yy7 h ->Ycoi h arr n/\memory h=memory s/\globals h=globals s/\memaddrs h=memaddrs s/\be h=be s/\FLOOKUP(locals h)(strlit "si")=FLOOKUP(locals s)(strlit "si").
Proof.
intros C Pl Arr Count Cap Path;rewrite checked_header_scan_shape in Path;unfold Ycon,Ycx5 in Path.
destruct(route_after_seq panLang.Skip _ _ _ _ _ Path ltac:(discriminate))as(s1&Skip&P1);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(route_after_decl _ _ _ _ _ _ _ _ P1)as(v&Read&P2).
destruct(YgT _ _ _ Read)as(w& ->);pose proof(YlY _ _ _ _(Ybj _ _ _ _ Pl)Read)as A;rewrite Arr in A;injection A as<-.
set(s2:=set_var(strlit "txs")(ValWord arr)s)in*.
assert(Pl2:Ya s2(strlit "pl")pl)by(unfold s2,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pl).
destruct(route_after_decl _ _ _ _ _ _ _ _ P2)as(v&ReadN&P3).
destruct(YgT _ _ _ ReadN)as(w& ->);pose proof(YlY _ _ _ _(Ybj _ _ _ _ Pl2)ReadN)as A;change(memory s(pl+n2w 40)%w=Word w)in A;rewrite Count in A;injection A as<-.
destruct(route_after_decl _ _ _ _ _ _ _ _ P3)as(v& [= <-] &P4).
lazymatch type of P4 with follows_route _ _ ?en _ _=>set(entry:=en)in*end.
destruct(route_after_seq _ _ _ _ _ _ P4 ltac:(discriminate))as(mid&Scan&Suffix).
assert(Args:Ya entry(strlit "txs")arr/\Ya entry(strlit "ntx")(n2w n) /\Ya entry(strlit "i")(n2w 0)).
{ unfold entry,s2,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as(T&Nn&I);destruct(Ycol entry mid arr n Cap T Nn I Scan)as(Pos&Same).
destruct(route_after_seq _ _ _ _ _ _ Suffix ltac:(discriminate))as(last&End& [_ Eq]);rewrite evaluate_eqn in End;injection End as<-;subst h.
pose proof(YgH _(@Yh3 F)Y8a eq_refl entry _ _ C Scan)as Data.
destruct(evaluate_invariants _ _ _ _ Scan)as(Dom&_&Byte&_).
split;[exact Pos|split;[exact Same|split;[exact(f_equal snd Data)|split;[exact Dom|split;[exact Byte|]]]]].
transitivity(FLOOKUP(locals entry)(strlit "si"));[exact(Ybg(strlit "si")Y8a eq_refl _ _ _ Scan Logic.I)|].
unfold entry,s2;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
Import SourceSemantics.
Import GasLimit.
End Qexp.
Module Qexq.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgP QaXK Qa6 QJ QaW QG Qg1 QT QN QU Qdd QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX.
Import SourceSemantics.
Import asm.
Import QaXJ Qexp QcT QaIw Qdo.
Import extra.
Definition YmzC:=Seq Y8a(Seq panLang.Skip Yy7).
Definition YmzD:=[seq_second;declaration_tail;declaration_tail;declaration_tail].
Definition YmzE(p:prog 64):bool:=match p with|While(Cmp Less _(Var Local k)) (Seq(If _(Raise _ _)_)_) =>bool_decide(k=strlit "ntx") |_=>false end.
Definition YmzF(p:prog 64):=match p with Seq a _=>YmzE a|_=>false end.
Lemma parents:unique_route YmzD YmzF Yev YmzC/\ Ye1(YjT YmzE)QG.entry_call=[YmzC;Y8a] /\ forallb(Yrq YmzE(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition count {F} n(s:state 64 F):=Ya s(strlit "ntx")(n2w n) /\exists j,j<=n/\Ya s(strlit "i")(n2w j).
Lemma next_count {F} (s t:state 64 F)n j w r:n<=2^32 ->j<=n ->Ya s(strlit "ntx")(n2w n)->Ya s(strlit "i")(n2w j)->eval s Ycof=Some(ValWord w)->w<>n2w 0 ->evaluate(Ycoh,dec_clock s)=(r,t)->(r=None \/r=Some panSem.Continue)->j<n/\Ya t(strlit "ntx")(n2w n) /\Ya t(strlit "i")(n2w(j+1)).
Proof.
intros Cap Le Ns Is G V E Active.
split;[exact(Yc8l s "ntx" j n w Le Cap Is Ns G V)|].
pose proof(YhI(strlit "i")Ycoh 1 eq_refl(dec_clock s)(n2w j)Is)as Inc.
pose proof(YhI(strlit "ntx")Ycoh 0 eq_refl(dec_clock s)(n2w n)Ns)as Save.
rewrite E in Inc,Save;destruct Active as[->| ->];try contradiction;rewrite(proj1 WORD_ADD_0)in Save;rewrite word_add_n2w in Inc;split;assumption.
Qed.
Lemma seed input ctxt s0 k h:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YmzC h ->exists n,n<=2^32/\count n h.
Proof.
intros D start Root;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YeX _ _ _ _ _ _(proj1 parents)C Root)as(st&Reach&Route).
destruct(Ycoe input ctxt s0 k st D Reach)as(si&pl&fin&key&Si&Pl&Obj&Gap&Key&Front&Room&Alloc&Size&arr&n&Arr&Num&Bound&Order&Fits&Raw).
rename st into s. rename Route into Path. rename Num into Count.
rewrite checked_header_scan_shape in Path;unfold Ycon,YmzD in Path.
destruct(route_after_seq panLang.Skip _ _ _ _ _ Path ltac:(discriminate))as(s1&Skip&P1);rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(route_after_decl _ _ _ _ _ _ _ _ P1)as(v&Read&P2).
destruct(YgT _ _ _ Read)as(w& ->);pose proof(YlY _ _ _ _(Ybj _ _ _ _ Pl)Read)as A;rewrite Arr in A;injection A as<-.
set(s2:=set_var(strlit "txs")(ValWord arr)s)in*.
assert(Pl2:Ya s2(strlit "pl")pl)by(unfold s2,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Pl).
destruct(route_after_decl _ _ _ _ _ _ _ _ P2)as(v&ReadN&P3).
destruct(YgT _ _ _ ReadN)as(w& ->);pose proof(YlY _ _ _ _(Ybj _ _ _ _ Pl2)ReadN)as A;change(memory s(pl+n2w 40)%w=Word w)in A;rewrite Count in A;injection A as<-.
destruct(route_after_decl _ _ _ _ _ _ _ _ P3)as(v& [= <-] &P4).
destruct P4 as[_<-].
exists n;split;[change(n<=4294967296);lia|]. unfold count;split;[|exists 0;split;[lia|]].
all:unfold s2,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qexq.
Module Qexr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaXK QJ Qaf QaW QG Qg1 QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX.
Import SourceSemantics.
Import asm.
Import QcT QaIw.
Import extra.
Import Qexq.
Lemma YmzG {F} p q(s t:state 64 F):code s=Yi ->child_run p s q t ->YmzE q=true ->YjT YmzE p=true.
Proof.
intros C Edge M;destruct Edge;try solve[exact M].
- cbn[YjT];rewrite M;reflexivity.
- cbn[YjT];rewrite M;apply orb_true_r.
- cbn[YjT];destruct(negb _)in M;rewrite M;[reflexivity|apply orb_true_r].
- exfalso;assert(false=true)by(eapply(Yb33 YmzE(fun _=>false) (proj2(proj2 parents)));eassumption);discriminate.
- exfalso;assert(false=true)by(eapply(Yb33 YmzE(fun _=>false) (proj2(proj2 parents)));eassumption);discriminate.
- cbn[YjT];rewrite M;reflexivity.
- cbn[YjT];rewrite M;apply orb_true_r.
Qed.
Theorem YmzH input ctxt s0 k h:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Y8a h ->exists n,n<=2^32/\count n h.
Proof.
intros D start Root;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(I:forall q v,reached QG.entry_call start q v ->q=Y8a ->exists n,n<=2^32/\count n v).
2:{ exact(I _ _ Root eq_refl). }
clear Root h. intros q v P.
induction P as[|p s q t At IH Edge];intro Eq.
- discriminate Eq.
- subst q.
pose proof(YmzG _ _ _ _(YN _ _ C _ _ At)Edge eq_refl)as M.
pose proof(Yc7(YjT YmzE)_ _ _ _ C At M)as Z.
rewrite(proj1(proj2 parents))in Z;destruct Z as[<-|[<-|[]]].
+change(child_run(Seq Y8a(Seq panLang.Skip Yy7))s Y8a t)in Edge. inversion Edge;subst;exact(seed input ctxt s0 k _ D At).
+destruct(IH eq_refl)as(n&Cap&Ns&j&Le&Is).
change(child_run(While Ycof Ycoh)s(While Ycof Ycoh)t)in Edge.
inversion Edge;subst.
match goal with E:evaluate(Ycoh,_)=(?r,_),K:?r=None \/_,G:eval _ Ycof=Some(ValWord ?w),V:?w<>_|- _=>destruct(next_count _ _ _ _ _ _ Cap Le Ns Is G V E K)as(L&H&J);exists n;split;[exact Cap|split;[exact H|exists(j+1);split;[lia|exact J]]]end.
Qed.
End Qexr.
Module Qexs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaXK QJ QG QT QN QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX.
Import SourceSemantics.
Import asm.
Import QaIw QQ.
Import extra.
Import Qexq Qexr Qbn Qao QaP Qa8 Qah Qac.
Definition round_fee:=Eval vm_compute in match Yda(fun _=>None)Ycoh with Some n=>n|None=>0 end.
Lemma row_bound F:@Yb1 F YA Ycoh round_fee.
Proof.
refine(YdY(fun _=>None)_ _ _ _).
- intros f args p sh n D Bad;discriminate.
- vm_compute;reflexivity.
Qed.
Definition YmzI:=(YA Y8a+round_fee)*4294967296.
Theorem length_price input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YbZ QG.entry_call start Y8a(YA Y8a+YmzI).
Proof.
intros D start s r t cost At Map Run Good W.
destruct(YmzH input ctxt s0 k s D At)as(n&Cap&Ns&j&Le&I).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ guestAst _ s0 D)]).
set(g:=Ycof). set(b:=Ycoh).
unfold YmzI;eapply N.le_trans.
- refine(Yos YA g b(fun x l=>reached QG.entry_call start Y8a x/\ Ya x(strlit "ntx")(n2w n) /\exists i,i<=n/\l=n-i/\Ya x(strlit "i")(n2w i))round_fee _(n-j)s r t(conj At(conj Ns(ex_intro _ j(conj Le(conj eq_refl I)))))Run Good cost W).
intros x l w z y(Here&Nw&i&Lt& -> &Ix)G V L Step NT;split.
+intros h H;exact(row_bound _(dec_clock x)z y h(path_mapped _ _ _ _ M Here)Step NT H).
+assert(Again:z=None \/z=Some panSem.Continue ->exists m,m<n-i/\reached QG.entry_call start Y8a y/\ Ya y(strlit "ntx")(n2w n) /\exists j,j<=n/\m=n-j/\Ya y(strlit "i")(n2w j)).
{ intro Active;destruct(next_count x y n i w z Cap Lt Nw Ix G V Step Active)as(Decr&N1&I1).
exists(n-(i+1));split;[lia|split].
- change Y8a with(While g b)in*;eapply reached_child;[exact Here|eapply while_next_run with(w:=w)(r:=z);eauto;lia].
- split;[exact N1|exists(i+1);split;[lia|auto]]. }
destruct z as[o|];[destruct o|];try solve[apply Again;auto].
all:pose proof(Yc8l x "ntx" i n w Lt Cap Ix Nw G V);lia.
- apply N.add_le_mono_l,N.mul_le_mono_l;change(n<=4294967296)in Cap;lia.
Qed.
End Qexs.
Module Qext.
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
Import QaP QeQ Qay QbM Qao QT QN Qds QrN QA0 QBr QCE QDr QdJK Q7t Qbx Qa4x Qk5 Qa0B QrR QJ Qhj Qqj QaHS Qa8 QdJJ QdJp QdJY Qfl QdQn.
Import Qdsa QrR Qexs QaXK QexV.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
  Definition fast_static f:=if bool_decide(f=strlit "validate_headers")then Some QdsV.headers_price else if(bool_decide(f=strlit "header_hash") ||bool_decide(f=strlit "validate_header"))%bool then YaI enc_table f else if bool_decide(f=strlit "nodedb_build")then Some short_price else Yky4 f.
Definition fast_phase_prices vh si ph eb f:=if bool_decide(f=strlit "is_valid_versioned_hashes")then Some vh else if bool_decide(f=strlit "execute_block")then Some eb else if bool_decide(f=strlit "payload_header")then Some ph else if bool_decide(f=strlit "state_init")then Some si else fast_static f.
Definition fast_phase_open f:=if bool_decide(f=strlit "is_valid_versioned_hashes") || (bool_decide(f=strlit "execute_block") ||bool_decide(f=strlit "payload_header") ||bool_decide(f=strlit "state_init"))then Some(0,[f])else option_map Y4y(fast_static f).
Definition fast_pending vh si ph eb(f:funname):N:=if bool_decide(f=strlit "is_valid_versioned_hashes")then vh else Yamw si ph eb f.
Local Opaque fast_static.
Lemma fast_phase_agree vh si ph eb f:YWb(fast_pending vh si ph eb) (fast_phase_open f) (fast_phase_prices vh si ph eb f).
Proof.
unfold fast_phase_open,fast_phase_prices;destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:V,(bool_decide(f=strlit "execute_block"))eqn:E, (bool_decide(f=strlit "payload_header"))eqn:P,(bool_decide(f=strlit "state_init"))eqn:S;try apply Yamh;intros t[= <-];unfold open_value,fast_pending,Yamw;cbn[fst snd map fold_right];rewrite ?V,?E,?P,!N.add_0_r;reflexivity.
Qed.
Local Transparent fast_static.
Lemma fast_static_sound F root start: @YbZ F root start(Yh guestFn_nodedb_build)short_price -> @Yhi F root start fast_static.
Proof.
intros Db f args p sh n D;unfold fast_static;destruct(bool_decide(f=strlit "validate_headers"))eqn:C.
{ apply bool_decide_spec in C;subst f;intros[= <-].
apply Ydr;assert(L:FLOOKUP Yi(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One])))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _;pose proof(QdsV.headers_work F)as H;rewrite QdsV.headers_checked in H;exact H. }
destruct((bool_decide(f=strlit "header_hash") ||bool_decide(f=strlit "validate_header"))%bool).
- intro H;apply Ydr;exact(YleI F _ _ _ _ _ D H).
- destruct(bool_decide(f=strlit "nodedb_build"))eqn:G.
{ apply bool_decide_spec in G;subst f;intros[= <-];rewrite(proj2(proj2 database_declarations))in D;injection D as _<- _;exact Db. }
intro H;apply Ydr;exact(YkyB F _ _ _ _ _ D H).
Qed.
Local Opaque fast_static.
Definition scan_loop(_:exp 64)(_:prog 64):=Some YmzI.
Fixpoint scan_quote(env:mlstring->option open_cost) (p:prog 64):option open_cost:=Yamg(YA p) (match p with|Dec _ _ _ q=>scan_quote env q|Seq a b=>Yamf(scan_quote env a)(scan_quote env b) |If _ a b=>Yame Yamd(scan_quote env a)(scan_quote env b) |DecCall _ _ f _ q|panLang.Call(Some(_,Some(_,(_,q))))f _=>Yamf(env f)(scan_quote env q) |panLang.Call _ f _=>env f|While g b=>option_map Y4y(scan_loop g b) |_=>Some(Y4y 0)end).
Theorem YmzJ prices env callee:(forall f,YWb prices(env f)(callee f)) ->forall p,YWb prices(scan_quote env p)(normal_quote_using scan_loop callee p).
Proof.
intros Calls;fix IH 1;intro p;destruct p;apply Yami;try solve[exact(Yamh prices(Some 0))|apply Yamh|apply IH|apply Yamk;apply IH|apply Yaml;apply IH|apply Yamk;[apply Calls|apply IH]].
destruct o as[[dst[[tag[key h]]|]]|];try apply Calls;apply Yamk;[apply Calls|apply IH].
Qed.
Definition scan_rest:N:=1216778196200276403.
Local Transparent fast_static.
Example scan_structure:scan_quote fast_phase_open(Yh guestFn_run_attempt)=Some(scan_rest,List.map strlit["state_init";"payload_header";"is_valid_versioned_hashes";"execute_block"]).
Proof. vm_cast_no_check(eq_refl(Some(scan_rest,List.map strlit["state_init";"payload_header";"is_valid_versioned_hashes";"execute_block"]))). Qed.
Theorem scan_affine vh si ph eb:normal_quote_using scan_loop(fast_phase_prices vh si ph eb) (Yh guestFn_run_attempt)=Some(scan_rest+vh+si+ph+eb).
Proof.
pose proof(YmzJ _ _ _(fast_phase_agree vh si ph eb)_ _ scan_structure)as Eq.
rewrite Eq;change(Some(scan_rest+(si+(ph+(vh+(eb+0)))))=Some(scan_rest+vh+si+ph+eb));f_equal;lia.
Qed.
Local Opaque fast_static.
Theorem YmzK {F} root(start:state 64 F)vh si ph eb:YbZ root start Y8a(YA Y8a+YmzI) ->YbZ root start(Yh guestFn_nodedb_build)short_price ->YbZ root start YAb vh ->YbZ root start(Yh guestFn_state_init)si ->YbZ root start(Yh guestFn_payload_header)ph ->YbZ root start(Yh guestFn_execute_block)eb ->YbZ root start(Yh guestFn_run_attempt) (scan_rest+vh+si+ph+eb).
Proof.
intros Loop Db Vh Si Ph Eb;refine(YUL root start scan_loop(fast_phase_prices vh si ph eb)_ _ _ _(scan_affine vh si ph eb)).
2:{ unfold guestFn_run_attempt;cbv beta iota zeta delta[reached_loops Yh body];repeat split;intros j[= <-];exact Loop. }
intros f ps p sh n D;unfold fast_phase_prices;destruct attempt_decls as(S&P&E&V).
destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:B9.
{ apply bool_decide_spec in B9;subst f;intros[= <-];rewrite V in D;injection D as _<- _;exact Vh. }
destruct(bool_decide(f=strlit "execute_block"))eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros[= <-];rewrite E in D;injection D as _<- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header"))eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros[= <-];rewrite P in D;injection D as _<- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init"))eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros[= <-];rewrite S in D;injection D as _<- _;exact Si. }
exact(fast_static_sound _ _ _ Db _ _ _ _ _ D).
Qed.
End Qext.
Module Qexu.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qgr QfC Qxt QN QT QQ QJ Qah Qa3e QbY Qq4 Qd6 Qcl.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import Qfl.
Import Classical_Prop.
Import QdoB Qdub.
Import Qdtw Qa4x QbY QdvE.
Import Qewc.
  Definition full(p:prices)early block:=Qext.scan_rest+early+p Header+block.
Definition cost(p:prices)hashes block:=1+(p Main+Qexo.thin_merkle+(full p hashes block+119)).
  Fixpoint intervals(p:prices) (cuts:list(N*N))hashes block:=match cuts with|nil=>cost p hashes block| (cap,small)::rest=>N.max(cost p hashes small) (intervals p rest(early_price cap)block)end.
Definition YmzL p cuts block:=N.max(p Oversized) (intervals p cuts(p Init+QewK.length_price)block).
Definition early_ok(start:state 64 HostMemory)n:=exists si vh,si+vh<=n/\ YbZ QG.entry_call start(Yh guestFn_state_init)si/\ YbZ QG.entry_call start YAb vh.
Theorem YmzM p cuts n:YMp p ->List.Forall(fun row=>Ylis p(fst row)(snd row))cuts ->YlYR p n ->YhyJ(YmzL p cuts n).
Proof.
unfold YmzL;intros H Low BlockReady input Gas out events E O.
destruct(N.ltb_spec 1073741808(Yy6 input))as[Big|Fits].
{ apply(YhyK input out(p Oversized));[apply N.le_max_l|exact(H Oversized input out Big)]. }
eapply YhyK;[apply N.le_max_r|].
intros ctxt s0 k res t j C D Run Outcome Work.
assert(Map:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Use:YcAL input=true ->forall Q,covered_starts Q ->Q input ctxt s0 k).
{ intros Allowed.
unfold YcAL in Allowed;apply andb_true_iff in Allowed as(Hdr&S);apply andb_true_iff in Hdr as(A&P);apply N.eqb_eq in A,P;apply N.leb_le in S.
assert(Budget:le64 input 474<=200000000)by(change(le64 input(YUG input+412)<=200000000)in Gas;rewrite P in Gas;exact Gas).
intros Q HQ;exact(HQ input Gas out events E O A P Budget S ctxt s0 k res t C D Run Outcome). }
assert(Both:forall hashes block, (YcAL input=true ->early_ok(set_clock k s0)hashes) -> (YcAL input=true ->Yanx QG.entry_call(set_clock k s0)(Y4Y p) ->YbZ QG.entry_call(set_clock k s0)Yjs block) ->j<=cost p hashes block).
{ intros hashes block Hash Bk.
assert(Try:YbZ QG.entry_call(set_clock k s0) (Yh guestFn_run_attempt) (full p hashes block)).
{ destruct(YcAL input)eqn:Allowed.
2:{ intros u r v w Path;pose proof(YcAM input ctxt s0 k u D Path);congruence. }
specialize(Use eq_refl).
intros a x z l Reach M Ev Ok W.
destruct(Hash eq_refl)as(si&vh&Sum&Si&Vh).
refine(N.le_trans _(Qext.scan_rest+vh+si+p Header+block)_ _ _);[|unfold full;lia].
refine(Qext.YmzK _ _ _ _ _ _(Qexs.length_price input ctxt s0 k D) (Qexc.YmyO input ctxt s0 k D Gas)Vh Si(Use _(H Header))_ a x z l Reach M Ev Ok W).
apply(Bk eq_refl).
- exact(YhyS(set_clock k s0)p(Use _(H PayloadTrie)) (Use _(H SystemCall)) (Use _(H Withdrawals)) (Use _(H Requests)) (Use _(H AccessList)) (Use _(H AccessCheck)) (Use _(H StateRoot))).
}
pose proof(H Main input Gas out events E O ctxt s0 k res t C D Run Outcome _ _(Qexo.path_merkle_phase input ctxt s0 k D) (Yaje _ _ _ Try))as Whole.
exact(YhyT(set_clock k s0)_ Map Whole res t j Run ltac:(intros ->;exact Outcome)Work). }
assert(First:YcAL input=true ->early_ok(set_clock k s0) (p Init+QewK.length_price)).
{ intros A;exists(p Init),QewK.length_price;split;[apply N.le_refl|split;[exact(Use A _(H Init))|exact(Use A _ QewK.Ymuz)]]. }
revert First;generalize(p Init+QewK.length_price).
induction Low as[|[cap small]rest Low More IH];intros hashes Hash.
- apply Both;[exact Hash|intros A;exact(Use A _ BlockReady)].
- cbn[intervals]. destruct(classic(limited(set_clock k s0)cap))as[L|L].
+eapply N.le_trans;[|apply N.le_max_l]. apply Both;[exact Hash|intros A;exact(Use A _ Low L)].
+eapply N.le_trans;[|apply N.le_max_r]. apply IH;intros A;exact(Use A _(spare_early cap)L).
Qed.
End Qexu.
Module Qexv.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import QeQ QaP.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Definition levy(f:funname):nat:=if bool_decide(f=strlit "bswap64")then 1%nat else if bool_decide(f=strlit "st_le32")then 1%nat else if bool_decide(f=strlit "st_be32")then 1%nat else if bool_decide(f=strlit "u256_from_word")then 1%nat else if bool_decide(f=strlit "u256_is_zero")then 1%nat else if bool_decide(f=strlit "u256_bit")then 0%nat else if bool_decide(f=strlit "u256_add_carry")then 1%nat else if bool_decide(f=strlit "u256_add")then 1%nat else if bool_decide(f=strlit "u256_sub")then 2%nat else if bool_decide(f=strlit "mul64x64")then 1%nat else if bool_decide(f=strlit "u256_mul")then 2%nat else if bool_decide(f=strlit "u256_mul_full")then 4%nat else if bool_decide(f=strlit "u256_divmod")then 1%nat else if bool_decide(f=strlit "u256_div")then 1%nat else if bool_decide(f=strlit "u256_to_be32")then 1%nat else if bool_decide(f=strlit "sha256_block")then 66%nat else if bool_decide(f=strlit "sha256_pair")then 107%nat else if bool_decide(f=strlit "keccak_f1600")then 220%nat else if bool_decide(f=strlit "htab_item")then 1%nat else if bool_decide(f=strlit "fp_mul")then 20%nat else if bool_decide(f=strlit "fp_sqr")then 13%nat else if bool_decide(f=strlit "mod_half")then 1%nat else if bool_decide(f=strlit "ec_double")then 1%nat else if bool_decide(f=strlit "ec_add_affine")then 1%nat else if bool_decide(f=strlit "lst_push")then 1%nat else if bool_decide(f=strlit "stack_pop")then 1%nat else if bool_decide(f=strlit "rmd_f")then 2%nat else if bool_decide(f=strlit "blake2_g")then 1%nat else if bool_decide(f=strlit "p256_fp_mul")then 19%nat else if bool_decide(f=strlit "p256_fp_sqr")then 11%nat else if bool_decide(f=strlit "p256_ec_double")then 1%nat else if bool_decide(f=strlit "p256_ec_add_affine")then 1%nat else if bool_decide(f=strlit "fq_mul")then 35%nat else if bool_decide(f=strlit "bls_fp_add_raw")then 1%nat else if bool_decide(f=strlit "bls_fp_sub_raw")then 1%nat else if bool_decide(f=strlit "bls_fp_add")then 1%nat else if bool_decide(f=strlit "bls_fp_sub")then 1%nat else if bool_decide(f=strlit "bls_fp_mul")then 22%nat else if bool_decide(f=strlit "bls_fp_shr1")then 1%nat else if bool_decide(f=strlit "bls_fp_half_can")then 1%nat else if bool_decide(f=strlit "bls_fp_from_be48")then 2%nat else if bool_decide(f=strlit "fp2_set_one")then 1%nat else if bool_decide(f=strlit "fp2_add")then 2%nat else if bool_decide(f=strlit "fp2_mul")then 1%nat else if bool_decide(f=strlit "fp2_mul_xi")then 1%nat else if bool_decide(f=strlit "fp2_scale")then 1%nat else if bool_decide(f=strlit "fp6_sub")then 1%nat else if bool_decide(f=strlit "g1_add")then 1%nat else if bool_decide(f=strlit "withdrawal_rlp_len")then 2%nat else if bool_decide(f=strlit "fn_mul")then 1%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["extract_deposit_data";"bal_sort_gt";"keccak256";"_collapse_branch";"bal_sort_gt";"bn_divmnu";"_node_rlp_begin";"ssz_check_offsets";"ssz_fixed_list_count"]then 1%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["ssz_split_var_list"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["nlz32";"rlp_read_length"]then 3%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["tx_scalar_word";"hdr_word_field";"tx_scalar_u256";"hdr_u256_field"]then 1%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["bal_sort_gt";"tx_scalar_item";"hdr_uint_field"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["_decode_step";"_resolve_step";"finish_child"]then 1%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["is_valid_delegation";"finish_child"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["bswap64";"u256_from_word";"u256_add_carry";"u256_divmod";"ec_set_infinity";"ec_set_affine";"p256_set_infinity";"bls_fp_add_raw";"bls_fp_sub_raw";"bls_fp_shr1"]then 1%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["rmd_f"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["bls_fp_mul"]then 6%nat else if bool_decide(f=strlit "u256_sub")then 1%nat else if bool_decide(f=strlit "mul64x64")then 1%nat else if bool_decide(f=strlit "sha256_block")then 49%nat else if bool_decide(f=strlit "sha256_pair")then 79%nat else if bool_decide(f=strlit "keccak_f1600")then 137%nat else if bool_decide(f=strlit "fp_mul")then 15%nat else if bool_decide(f=strlit "fp_sqr")then 11%nat else if bool_decide(f=strlit "blake2_g")then 1%nat else if bool_decide(f=strlit "p256_fp_mul")then 13%nat else if bool_decide(f=strlit "p256_fp_sqr")then 7%nat else if bool_decide(f=strlit "fq_mul")then 27%nat else if bool_decide(f=strlit "op_dispatch")then 5%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["memcpy";"memzero";"memeq";"rlp_item";"htab_find_leaf";"u256_lt"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["sha256_pair";"sha256_block";"memcpy";"memzero";"u256_is_zero";"u256_lt";"nlz32";"bit_length64";"rlp_read_length";"rlp_item_header";"htab_find_leaf";"_collapse_branch";"_node_rlp_finish";"rmd_f";"bls_fp_lt_raw"]then 1%nat else O.
Definition reserve(f:funname) :nat:=if List.existsb(fun n=>bool_decide(f=strlit n))["modexp"]then 5%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["sort_elems";"is_valid_versioned_hashes";"_rlp_validate_items_body";"_node_rlp_fill";"run_frames";"execute_block";"u256_exp";"htab_first_diff";"htab_truncate";"fp_pow";"fn_pow";"_node_rlp_finish";"state_restore";"set_delegation";"ripemd160_block";"fq12_sqr";"ecp_mul"]then 1%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["_decode_witness_node_body";"htr_request_list";"encode_execution_requests"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["bn254_pairing_check";"bn254_pairing_check";"bls_fp_inv_raw";"run_frames"]then 3%nat else if bool_decide(f=strlit "merkleize")then 4%nat else if bool_decide(f=strlit "compute_jumpdests")then 3%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["divmnu";"bn_divmnu";"modinv_bin";"trie_walk";"bls_fp_inv_raw";"modexp";"merkleize_progressive";"_decode_witness_node_body"]then 2%nat else if List.existsb(fun n=>bool_decide(f=strlit n))["_mpt_insert_node";"bn254_pairing_check";"block_rlp_length";"is_valid_versioned_hashes";"u256_from_be";"ssz_check_offsets";"ssz_split_var_list";"fq12_mul";"memeq";"divmnu";"run_frames";"_rlp_validate_items_body";"modinv_bin";"htr_request_list";"trie_walk";"_node_rlp_fill";"sort_elems";"bn_divmnu";"bls_fp_inv_raw";"encode_execution_requests"]then 1%nat else O.
Fixpoint prefix(n:nat)(p:prog 64):=match n with O=>p|Datatypes.S i=>Seq Tick(prefix i p)end.
Fixpoint calls_pair(p:prog 64):bool:=match p with|Dec _ _ _ q=>calls_pair q|Seq a b|If _ a b=>calls_pair a||calls_pair b|Call _ f _=>bool_decide(f=strlit "sha256_pair") |DecCall _ _ f _ q=>bool_decide(f=strlit "sha256_pair") ||calls_pair q|_=>false end.
Definition cheap(q:prog 64):bool:=match q with|Seq(Assign _ x _)_=>bool_decide(x=strlit "again") |Seq(Store(Op _(Var _ x::_))_)_=>bool_decide(x=strlit "q") |Dec x _ _ _=>bool_decide(x=strlit "left") |_=>false end.
Fixpoint short_go(q:prog 64):bool:=match q with|If _ p r=>short_go p||short_go r|Assign _ x _=>bool_decide(x=strlit "go") |_=>false end.
Fixpoint delay(q:prog 64):prog 64:=match q with|If e p r=>If e(delay p)(delay r) |Assign _ _ _=>q|_=>Seq Tick q end.
Definition later_tick(q:prog 64):prog 64:=match q with|Seq(If e(panLang.Return v)panLang.Skip)t=>Seq(If e(panLang.Return v)panLang.Skip)(Seq Tick t) |_=>Seq Tick q end.
Fixpoint late_many(i:nat) (q:prog 64):=match i with O=>q|Datatypes.S j=>later_tick(late_many j q)end.
Definition sparse(l:nat)(q:prog 64):prog 64:=match l with O=>q|Datatypes.S i=>if short_go q then prefix i(delay q)else late_many l q end.
Definition extra_loop(p:prog 64):bool:=match p with|Dec x _ _ _=>bool_decide(x=strlit "mid") |Seq(If _(panLang.Return _)panLang.Skip) (Seq(If _(panLang.Return _)panLang.Skip)_)=>true|_=>false end.
Definition toll n q:=if cheap q then O else if match q with Dec x _ _ _=>bool_decide(x=strlit "nd")|_=>false end then 2%nat else if Nat.eqb n 2&&extra_loop q then 3%nat else if Nat.eqb n 1&&extra_loop q then 3%nat else if Nat.eqb n 5 then 4%nat else if Nat.eqb n 4 then(if calls_pair q then 2%nat else O)else n.
Definition settle(p:prog 64):nat:=match p with|If(Cmp asm.NotEqual(Var Local x)_)_ _=>if bool_decide(x=strlit "result")then 2%nat else O|If(Cmp asm.Lower(Var Local x) (panLang.Const v))_ _=>if bool_decide(x=strlit "op") &&N.leb(w2n v)96 then 1%nat else O|Assign Local x(panLang.Const v)=>if bool_decide(x=strlit "adv") &&N.eqb(w2n v)2 then 1%nat else O|If(Cmp asm.NotEqual(panLang.Load _(Var Local x)) (panLang.Load _(Var Local y))) (panLang.Return _)panLang.Skip=>if bool_decide(x=strlit "a") &&bool_decide(y=strlit "b")then 2%nat else O|If(Cmp asm.Equal(Op asm.And(Op asm.Or _::_))_)_ _=>O|If(Cmp asm.Equal(Var Local x) (panLang.Const v))_ _=>if bool_decide(x=strlit "child")then 1%nat else if bool_decide(x=strlit "result")then 2%nat else if(bool_decide(x=strlit "k") &&N.eqb(w2n v)0)then 2%nat else if(bool_decide(x=strlit "op") &&List.existsb(fun k=>N.eqb(w2n v)k) [2;5;8;10;16;21;26;49;52;55;57;65;69;74;80;82;87;92;241;245]) || (bool_decide(x=strlit "n") && (N.eqb(w2n v)20||N.eqb(w2n v)32))then 1%nat else O|If _(Seq(Assign _ x _)_)_=>if bool_decide(x=strlit "adv")then 1%nat else O|_=>O end.
Fixpoint mark(n:nat)(p:prog 64):prog 64:=match p with|Dec v sh e q=>Dec v sh e(mark n q) |Seq a b=>Seq(mark n a)(prefix(settle a) (mark n b)) |If e a b=>If e(mark n a)(mark n b) |While e q=>While e(sparse(toll n q)(mark n q)) |Call(Some(o,Some(k,(v,q))))f es=>Call(Some(o,Some(k,(v,mark n q))))f es|DecCall v sh f es q=>DecCall v sh f es(mark n q) |_=>p end.
Definition stamp(d:decl 64):=match d with|Function f=>Function {|name:=name f;inline:=inline f;export:=export f;params:=params f;body:=prefix(levy(name f))(mark(reserve(name f))(body f));fun_decl_return:=fun_decl_return f|}
|_=>d end.
Definition shadow:=List.map stamp sourceDeclarations.
Definition early:=pan_simp.compile_prog shadow.
Definition later:=pan_globals.compile_top early(strlit "main").
Definition down:=pan_to_crep.compile_prog later.
End Qexv.
Module Qexw.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qao QeQ QaP.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
  Import Qexv QdOm.
Local Open Scope Z_scope.
Definition bare p:=match p with panLang.Tick|panLang.Seq panLang.Tick _=>0%N|_=>YA p end.
Fixpoint straight(p:prog 64):bool:=match p with|panLang.Break=>false|Seq x y|If _ x y=>straight x&&straight y|Dec _ _ _ q|DecCall _ _ _ _ q=>straight q|Call(Some(_,Some(_,(_,h))))_ _=>straight h|_=>true end.
Definition is_t(x:prog 64):=match x with panLang.Tick|Assign _ _ _|Store _ _=>true|_=>false end.
Fixpoint plain(p:prog 64):bool:=match p with|Assign _ _ _=>true|Seq x y=>plain x&&plain y|Dec _ _ _ q=>plain q|_=>false end.
Fixpoint base(p:prog 64):Z:=Z.of_N(bare p)+match p with|Seq x y=>base x+base y|Dec _ _ _ q=>base q|_=>0 end.
Definition award b p:=if plain p then Z.max 0(base p-b)else 0.
Definition guard(x:varname):exp 64:=Cmp asm.Less(Var Local x)(panLang.Const(n2w 24)).
Definition hits(x:varname)(e g:exp 64):bool:=match e,g with|panLang.Const w,Cmp asm.Less(Var Local y)(panLang.Const v)=>bool_decide(x=y) &&bool_decide(w=n2w 0) &&bool_decide(v=n2w 24) |_,_=>false end.
Import Qewx.
Local Open Scope Z_scope.
Definition doubles(x:varname)q:=match walk x q false with Some true=>true|_=>false end.
Definition credit b(x:varname)(e:exp 64)(p:prog 64):Z:=match p with|Seq(While g q)_=>if hits x e g then award b q+(if doubles x q then 3*award b q else 0)else 0|_=>0 end.
Definition credits:Type:=(Z*Z)%type.
Fixpoint flows(b:Z)(allow:funname->credits)(p:prog 64):Z*Z*Z:=let own:=Z.of_N(bare p)in match p with|Seq x y=>let l:=flows b allow x in let r:=flows b allow y in(own+Z.min(if is_t x then 10000+fst(fst l)else fst(fst l)) (snd(fst l)+fst(fst r)),own+snd(fst l)+snd(fst r),own+Z.min(snd l) (snd(fst l)+snd r)) |If _ x y=>let l:=flows b allow x in let r:=flows b allow y in(own+Z.min 0(Z.min(fst(fst l))(fst(fst r))),own+Z.min(snd(fst l))(snd(fst r)),own+Z.min(snd l)(snd r)) |Dec x _ e q=>let z:=flows b allow q in let h:=own+credit b x e q in(h+fst(fst z),h+snd(fst z),h+snd z) |While _ q=>let z:=flows b allow q in let g:=own+Z.min 0(fst(fst z)-b)in(g,if straight q then own else g,own+snd z-b) |Call k f _=>let v:=fst(allow f)-b in let d:=own+snd(allow f)-b in let g:=own+Z.min 0 v in match k with|Some(_,Some(_,(_,h)))=>let a:=own+Z.min 0(v+Z.min 0(fst(fst(flows b allow h))))in(a,own+Z.min(snd(allow f)-b)(v+snd(fst(flows b allow h))),own+v+snd(flows b allow h)) |Some(_,None)=>(g,d,10000) |None=>(g,10000,d)end|DecCall _ _ f _ q=>let z:=flows b allow q in let d:=snd(allow f)-b in(own+Z.min 0(Z.min(fst(allow f)-b)(d+fst(fst z))),own+d+snd(fst z),own+d+snd z) |Tick=>(own-b,own-b,10000) |panLang.Return _=>(own,10000,own) |panLang.Raise _ _=>(own,10000,10000) |_=>(own,own,10000)end.
Definition surplus b allow p:=let z:=flows b allow p in(fst(fst z),snd z).
Definition reserve_get(table:fmap funname credits)f:=match FLOOKUP table f with Some n=>n|None=>(0,0)end.
Fixpoint safe b allow(p:prog 64):bool:=match p with|panLang.Continue=>false|Seq x y|If _ x y=>safe b allow x&&safe b allow y|Dec _ _ _ q=>safe b allow q|While _ q=>(b<=?Z.of_N(bare p)+snd(fst(flows b allow q)))&&safe b allow q|Call(Some(_,Some(_,(_,h))))_ _=>safe b allow h|DecCall _ _ _ _ q=>safe b allow q|_=>true end.
Definition ok b allow(fn:funname*(list(varname*shape)*(prog 64*shape))):=let '(f,(_, (p,_))):=fn in safe b allow p&& ((fst(allow f)<=?fst(surplus b allow p)) && (snd(allow f)<=?snd(surplus b allow p))).
Import SourceDeclarations.
Local Open Scope Z_scope.
Definition improve b(a:funname->credits):=reserve_get(FUPDATE_LIST FEMPTY(List.map(fun x=>(fst x,surplus b a(fst(snd(snd x)))))(functions sourceDeclarations))).
Fixpoint updated b(n:nat):funname->credits:=match n with O=>(fun f=>(QdOm.guest_allow f,QdOm.guest_allow f))|Datatypes.S i=>improve b(updated b i)end.
Definition a5:=updated 10 14.
Definition shadow_table:=FUPDATE_LIST FEMPTY(functions shadow).
Definition valid:=safe 10 a5.
Local Opaque a5.
Lemma checked_lookup(fs:list(funname*(list(varname*shape)*(prog 64*shape))))b allow name args p rt:List.forallb(ok b allow)fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)name=Some(args,(p,rt)) ->safe b allow p=true/\ fst(allow name)<=fst(surplus b allow p) /\ snd(allow name)<=snd(surplus b allow p).
Proof.
intros H;rewrite FLOOKUP_FUPDATE_LIST.
destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L.
rewrite List.forallb_forall in H;specialize(H _ L).
apply Bool.andb_true_iff in H as[A B];rewrite Bool.andb_true_iff,!Z.leb_le in B;auto.
Qed.
Section Tables.
Variable fs:list(funname*(list(varname*shape)*(prog 64*shape))).
Hypothesis OK:List.forallb(ok 10 a5)fs=true.
Definition env:=FUPDATE_LIST FEMPTY fs.
Lemma rate_lookup name args p rt:FLOOKUP env name=Some(args,(p,rt)) ->valid p=true/\ fst(a5 name)<=fst(surplus 10 a5 p) /\ snd(a5 name)<=snd(surplus 10 a5 p).
Proof. exact(checked_lookup fs 10 a5 name args p rt OK). Qed.
Lemma rate_callee {F} (s:state 64 F)name(vs:list(v 64))p ls rt:code s=env ->lookup_code(code s)name vs=Some(p,(ls,rt)) ->valid p=true/\ fst(a5 name)<=fst(surplus 10 a5 p) /\ snd(a5 name)<=snd(surplus 10 a5 p).
Proof.
intros C;unfold lookup_code;rewrite C;destruct(FLOOKUP env name)as[[args[q sh]]|]eqn:L;[|discriminate].
destruct(andb _ _);[|discriminate];intros[= <- <- <-];exact(rate_lookup _ _ _ _ L).
Qed.
End Tables.
Local Opaque shadow_table a5 bare evaluate.
End Qexw.
Module Qexx.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qao QeQ QaP.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
  Import Qexv QdOm.
Local Open Scope Z_scope.
Definition bare p:=match p with panLang.Tick|panLang.Seq panLang.Tick _=>0%N|_=>YA p end.
Fixpoint straight(p:prog 64):bool:=match p with|panLang.Break=>false|Seq x y|If _ x y=>straight x&&straight y|Dec _ _ _ q|DecCall _ _ _ _ q=>straight q|Call(Some(_,Some(_,(_,h))))_ _=>straight h|_=>true end.
Definition is_t(x:prog 64):=match x with panLang.Tick|Assign _ _ _|Store _ _=>true|_=>false end.
Fixpoint plain(p:prog 64):bool:=match p with|Assign _ _ _=>true|Seq x y=>plain x&&plain y|Dec _ _ _ q=>plain q|_=>false end.
Fixpoint base(p:prog 64):Z:=Z.of_N(bare p)+match p with|Seq x y=>base x+base y|Dec _ _ _ q=>base q|_=>0 end.
Definition award b p:=if plain p then Z.max 0(base p-b)else 0.
Definition guard(x:varname):exp 64:=Cmp asm.Less(Var Local x)(panLang.Const(n2w 24)).
Definition hits(x:varname)(e g:exp 64):bool:=match e,g with|panLang.Const w,Cmp asm.Less(Var Local y)(panLang.Const v)=>bool_decide(x=y) &&bool_decide(w=n2w 0) &&bool_decide(v=n2w 24) |_,_=>false end.
Import Qewx.
Local Open Scope Z_scope.
Definition doubles(x:varname)q:=match walk x q false with Some true=>true|_=>false end.
Definition credit b(x:varname)(e:exp 64)(p:prog 64):Z:=match p with|Seq(While g q)_=>if hits x e g then award b q+(if doubles x q then 3*award b q else 0)else 0|_=>0 end.
Definition credits:Type:=(Z*Z)%type.
Fixpoint flows(b:Z)(allow:funname->credits)(p:prog 64):Z*Z*Z:=let own:=Z.of_N(bare p)in match p with|Seq x y=>let l:=flows b allow x in let r:=flows b allow y in(own+Z.min(if is_t x then 10000+fst(fst l)else fst(fst l)) (snd(fst l)+fst(fst r)),own+snd(fst l)+snd(fst r),own+Z.min(snd l) (snd(fst l)+snd r)) |If _ x y=>let l:=flows b allow x in let r:=flows b allow y in(own+Z.min 0(Z.min(fst(fst l))(fst(fst r))),own+Z.min(snd(fst l))(snd(fst r)),own+Z.min(snd l)(snd r)) |Dec x _ e q=>let z:=flows b allow q in let h:=own+credit b x e q in(h+fst(fst z),h+snd(fst z),h+snd z) |While _ q=>let z:=flows b allow q in let g:=own+Z.min 0(fst(fst z)-b)in(g,if straight q then own else g,own+snd z-b) |Call k f _=>let v:=fst(allow f)-b in let d:=own+snd(allow f)-b in let g:=own+Z.min 0 v in match k with|Some(_,Some(_,(_,h)))=>let a:=own+Z.min 0(v+Z.min 0(fst(fst(flows b allow h))))in(a,own+Z.min(snd(allow f)-b)(v+snd(fst(flows b allow h))),own+v+snd(flows b allow h)) |Some(_,None)=>(g,d,10000) |None=>(g,10000,d)end|DecCall _ _ f _ q=>let z:=flows b allow q in let d:=snd(allow f)-b in(own+Z.min 0(Z.min(fst(allow f)-b)(d+fst(fst z))),own+d+snd(fst z),own+d+snd z) |Tick=>(own-b,own-b,10000) |panLang.Return _=>(own,10000,own) |panLang.Raise _ _=>(own,10000,10000) |_=>(own,own,10000)end.
Definition surplus b allow p:=let z:=flows b allow p in(fst(fst z),snd z).
Definition reserve_get(table:fmap funname credits)f:=match FLOOKUP table f with Some n=>n|None=>(0,0)end.
Fixpoint safe b allow(p:prog 64):bool:=match p with|panLang.Continue=>false|Seq x y|If _ x y=>safe b allow x&&safe b allow y|Dec _ _ _ q=>safe b allow q|While _ q=>(b<=?Z.of_N(bare p)+snd(fst(flows b allow q)))&&safe b allow q|Call(Some(_,Some(_,(_,h))))_ _=>safe b allow h|DecCall _ _ _ _ q=>safe b allow q|_=>true end.
Definition ok b allow(fn:funname*(list(varname*shape)*(prog 64*shape))):=let '(f,(_, (p,_))):=fn in safe b allow p&& ((fst(allow f)<=?fst(surplus b allow p)) && (snd(allow f)<=?snd(surplus b allow p))).
Definition improve b(a:funname->credits):=reserve_get(FUPDATE_LIST FEMPTY(List.map(fun x=>(fst x,surplus b a(fst(snd(snd x)))))(functions shadow))).
Fixpoint updated b(n:nat):funname->credits:=match n with O=>(fun f=>(QdOm.guest_allow f,QdOm.guest_allow f))|Datatypes.S i=>improve b(updated b i)end.
Definition a5:=updated 9 14.
Definition shadow_table:=FUPDATE_LIST FEMPTY(functions shadow).
Definition valid:=safe 9 a5.
Local Opaque a5.
Lemma checked_lookup(fs:list(funname*(list(varname*shape)*(prog 64*shape))))b allow name args p rt:List.forallb(ok b allow)fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)name=Some(args,(p,rt)) ->safe b allow p=true/\ fst(allow name)<=fst(surplus b allow p) /\ snd(allow name)<=snd(surplus b allow p).
Proof.
intros H;rewrite FLOOKUP_FUPDATE_LIST.
destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L.
rewrite List.forallb_forall in H;specialize(H _ L).
apply Bool.andb_true_iff in H as[A B];rewrite Bool.andb_true_iff,!Z.leb_le in B;auto.
Qed.
Section Tables.
Variable fs:list(funname*(list(varname*shape)*(prog 64*shape))).
Hypothesis OK:List.forallb(ok 9 a5)fs=true.
Definition env:=FUPDATE_LIST FEMPTY fs.
Lemma rate_lookup name args p rt:FLOOKUP env name=Some(args,(p,rt)) ->valid p=true/\ fst(a5 name)<=fst(surplus 9 a5 p) /\ snd(a5 name)<=snd(surplus 9 a5 p).
Proof. exact(checked_lookup fs 9 a5 name args p rt OK). Qed.
Lemma rate_callee {F} (s:state 64 F)name(vs:list(v 64))p ls rt:code s=env ->lookup_code(code s)name vs=Some(p,(ls,rt)) ->valid p=true/\ fst(a5 name)<=fst(surplus 9 a5 p) /\ snd(a5 name)<=snd(surplus 9 a5 p).
Proof.
intros C;unfold lookup_code;rewrite C;destruct(FLOOKUP env name)as[[args[q sh]]|]eqn:L;[|discriminate].
destruct(andb _ _);[|discriminate];intros[= <- <- <-];exact(rate_lookup _ _ _ _ L).
Qed.
End Tables.
Local Opaque shadow_table a5 bare evaluate.
End Qexx.
Module Qexy.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import QeQ QaP.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qexv Qexx QbM.
Local Open Scope fmap_scope.
Definition orig_table:=FUPDATE_LIST FEMPTY(functions sourceDeclarations).
Definition altered(x:funname*(list(varname*shape)*(prog 64*shape))):=let '(f,(args,(p,sh))):=x in(args,(prefix(levy f)(mark(reserve f)p),sh)).
Lemma altered_code:FMAP_MAP2 altered orig_table=shadow_table.
Proof.
unfold orig_table,shadow_table;rewrite FMAP_MAP2_FUPDATE_LIST,FMAP_MAP2_FEMPTY.
f_equal.
Qed.
Fixpoint front(p:prog 64):N:=match p with|Seq x y=>front x+N.of_nat(settle x)+front y|If _ x y=>N.max(front x)(front y) |Dec _ _ _ q|DecCall _ _ _ _ q|Call(Some(_,Some(_,(_,q))))_ _=>front q|_=>0 end.
Fixpoint plain(p:prog 64):bool:=match p with|Tick=>false|Seq x y|If _ x y=>plain x&&plain y|Dec _ _ _ q|DecCall _ _ _ _ q|Call(Some(_,Some(_,(_,q))))_ _=>plain q|While _ q=>plain q&& (front q<=?128) |_=>true end.
Lemma table_plain:List.forallb(fun f=>plain(fst(snd(snd f))) && (front(fst(snd(snd f)))<=?128))(functions sourceDeclarations)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque sourceDeclarations shadow_table.
Lemma lookup_marked name(vs:list(v 64))p ls sh:lookup_code orig_table name vs=Some(p,(ls,sh)) -> (plain p=true/\ front p<=128) /\ lookup_code shadow_table name vs=Some(prefix(levy name)(mark(reserve name)p),(ls,sh)).
Proof.
unfold lookup_code;rewrite<-altered_code,FLOOKUP_FMAP_MAP2.
destruct(FLOOKUP orig_table name)as[[args[q r]]|]eqn:L;[|discriminate].
cbn[altered OPTION_MAP];destruct(andb _ _)eqn:D;[|discriminate].
intros[= <- <- <-];split;[|reflexivity].
unfold orig_table in L;rewrite FLOOKUP_FUPDATE_LIST in L.
destruct(ALOOKUP _ _)as[v0|]eqn:A;[|discriminate].
injection L as ->;apply ALOOKUP_In in A;apply List.in_rev in A.
pose proof table_plain as H;rewrite List.forallb_forall in H;specialize(H _ A);rewrite Bool.andb_true_iff,N.leb_le in H;exact H.
Qed.
Local Opaque orig_table shadow_table.
Section Map.
Context {F:Type}.
Lemma stamp_decls ds(s t:state 64 F)c:evaluate_decls s ds=Some t ->evaluate_decls(set_code c s)(List.map stamp ds)=Some(set_code(FUPDATE_LIST c(functions(List.map stamp ds)))t).
Proof.
revert s c;induction ds as[|d ds IH];intros s c E.
- injection E as<-;reflexivity.
- destruct d;cbn[stamp List.map evaluate_decls functions]in E|-*;try rewrite eval_set_code;try exact(IH s c E).
all:try change(set_locals FEMPTY(set_code c s))with(set_code c(set_locals FEMPTY s));rewrite ?eval_set_code.
all:cbn[structs eshapes globals set_code]in*;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:? end;try discriminate E.
all:try solve[match type of E with evaluate_decls ?u _=_=>exact(IH u c E)end].
cbn[name params body fun_decl_return];rewrite Heqb.
match type of E with evaluate_decls ?u _=_=>exact(IH u(c|+ (name f,(params f,(prefix(levy(name f))(mark(reserve(name f))(body f)),fun_decl_return f))))E)end.
Qed.
End Map.
End Qexy.
Module Qexz.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qao QeQ QaP Qay.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qexv Qexx QbM.
Local Open Scope fmap_scope.
Import Qexy.
Local Opaque orig_table shadow_table evaluate source_work.
Section Marked.
Context {F:Type}.
Definition painted(s:state 64 F)k:=set_clock k(set_code shadow_table s).
Definition advances n p(s:state 64 F):=forall r t k pad,plain p=true ->code s=orig_table ->evaluate(p,s)=(r,t) ->r<>Some panSem.Error ->r<>Some panSem.TimeOut ->400*clock s+pad+front p<=k ->exists l,400*clock t+pad<=l/\ evaluate(mark n p,painted s k)=(r,painted t l) /\ source_work bare(mark n p)(painted s k)=source_work YA p s.
Lemma painted_eval(s:state 64 F)k:eval(painted s k)=eval s.
Proof. unfold painted;rewrite eval_set_clock,eval_set_code;reflexivity. Qed.
Lemma bare_same n p:plain p=true ->bare(mark n p)=YA p.
Proof.
intros P;unfold bare;destruct p;try reflexivity;try discriminate P.
- destruct p1;try reflexivity;try discriminate P;destruct o as[[dst[[tag[v h]]|]]|];reflexivity.
- destruct o as[[dst[[tag[v h]]|]]|];reflexivity.
Qed.
Lemma paid_prefix n p(s:state 64 F)k:N.of_nat n<=k ->evaluate(prefix n p,painted s k)=evaluate(p,painted s(k-N.of_nat n)) /\ source_work bare(prefix n p)(painted s k)=source_work bare p(painted s(k-N.of_nat n)).
Proof.
revert k;induction n;intros k L;[rewrite N.sub_0_r;split;reflexivity|].
cbn[prefix].
assert(T:evaluate(Tick,painted s k)=(None,painted s(k-1))).
{ rewrite evaluate_eqn;cbn[evaluate_body];change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia));reflexivity. }
destruct(IHn(k-1)ltac:(lia))as[A B];replace(k-N.of_nat(Datatypes.S n))with(k-1-N.of_nat n)by lia.
split.
- rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,T;exact A.
- rewrite YaO;cbn[work_layer];rewrite T,<-YaO,B.
change(Yix 0(Yn4(Some 0)(source_work bare p(painted s(k-1-N.of_nat n))))=source_work bare p(painted s(k-1-N.of_nat n))).
destruct(source_work bare p _);reflexivity.
Qed.
End Marked.
End Qexz.
Module Qeya.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import QeQ QaP Qay.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qexv Qexx QbM.
Local Open Scope fmap_scope.
Import Qexy Qexz.
Local Opaque orig_table shadow_table evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma delay_run p(s:state 64 F)k a m j:evaluate(p,painted s k)=(a,painted m j) ->a<>Some panSem.Error ->a<>Some panSem.TimeOut ->exists h,j<=h/\ evaluate(delay p,painted s(k+1))=(a,painted m h) /\ source_work bare(delay p)(painted s(k+1))=source_work bare p(painted s k).
Proof.
intros E G N;induction p;try solve[match type of E with evaluate(?q,_)=_=>destruct(paid_prefix 1%nat q s(k+1)ltac:(cbn;lia))as[A W]end;change(N.of_nat 1)with 1 in A,W;replace(k+1-1)with k in A,W by lia;exists j;split;[lia|rewrite E in A;exact(conj A W)]].
- exists(j+1);split;[lia|split].
+exact(evaluate_add_clock_eq _ _ _ _ 1(conj E N)).
+rewrite !YaO;reflexivity.
- cbn[delay];rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*.
rewrite !YaO;cbn[work_layer];rewrite(painted_eval s k)in E;rewrite(painted_eval s(k+1)),(painted_eval s k).
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[exfalso;apply G;exact(eq_sym(f_equal(@fst _ _)E))].
destruct(negb _).
+destruct(IHp1 E)as(h&J&R&W);exists h;split;[exact J|split;[exact R|rewrite<-!YaO,W;reflexivity]].
+destruct(IHp2 E)as(h&J&R&W);exists h;split;[exact J|split;[exact R|rewrite<-!YaO,W;reflexivity]].
Qed.
Lemma late_run p(s:state 64 F)k a m j:evaluate(p,painted s k)=(a,painted m j) ->a<>Some panSem.Error ->a<>Some panSem.TimeOut ->exists h,j<=h/\ evaluate(later_tick p,painted s(k+1))=(a,painted m h) /\ source_work bare(later_tick p)(painted s(k+1))=source_work bare p(painted s k).
Proof.
intros E G N.
assert(D:evaluate(Seq Tick p,painted s(k+1))=(a,painted m j) /\ source_work bare(Seq Tick p)(painted s(k+1))=source_work bare p(painted s k)).
{ destruct(paid_prefix 1%nat p s(k+1)ltac:(cbn;lia))as[A W].
change(N.of_nat 1)with 1 in A,W;replace(k+1-1)with k in A,W by lia;rewrite E in A;exact(conj A W). }
destruct p;try solve[exists j;split;[lia|exact D]].
destruct p1;try solve[exists j;split;[lia|exact D]].
destruct p1_1;try solve[exists j;split;[lia|exact D]].
destruct p1_2;try solve[exists j;split;[lia|exact D]].
clear D;cbn[later_tick].
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite fix_clock_evaluate in E|-*.
rewrite !YaO;cbn[work_layer].
rewrite(evaluate_eqn(If e(Return e0)Skip) (painted s k))in E;cbn[evaluate_body]in E.
rewrite(evaluate_eqn(If e(Return e0)Skip) (painted s(k+1))),(evaluate_eqn(If e(Return e0)Skip) (painted s k));cbn[evaluate_body].
rewrite(painted_eval s k)in E;rewrite(painted_eval s(k+1)),(painted_eval s k).
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[exfalso;apply G;exact(eq_sym(f_equal(@fst _ _)E))].
destruct(negb _).
- destruct(evaluate(Return e0,painted s k))as[[v|]u]eqn:R.
+injection E as<- ->.
exists(j+1);split;[lia|].
change(evaluate(Return e0,painted s(k+1)))with(evaluate(Return e0,set_clock(clock(painted s k)+1)(painted s k))).
rewrite(evaluate_add_clock_eq _ _ _ _ 1(conj R N));split;reflexivity.
+rewrite evaluate_eqn in R;cbn[evaluate_body]in R;destruct(eval _ _);try discriminate;destruct(_<=?_);discriminate.
- rewrite(evaluate_eqn Skip(painted s k))in E|-*;rewrite(evaluate_eqn Skip(painted s(k+1)));cbn[evaluate_body]in E|-*.
assert(T:evaluate(Tick,painted s(k+1))=(None,painted s k)).
{ rewrite evaluate_eqn;cbn[evaluate_body];change(clock(painted s(k+1)))with(k+1);rewrite(proj2(N.eqb_neq(k+1)0)ltac:(lia));change((@None(result 64),painted s(k+1-1))=(None,painted s k));replace(k+1-1)with k by lia;reflexivity. }
exists j;split;[lia|split].
+rewrite evaluate_eqn;cbn[evaluate_body];now rewrite fix_clock_evaluate,T.
+rewrite T;destruct(work_layer bare(source_work bare)p2(painted s k));reflexivity.
Qed.
Lemma many_run n p(s:state 64 F)k a m j:evaluate(p,painted s k)=(a,painted m j) ->a<>Some panSem.Error ->a<>Some panSem.TimeOut ->exists h,j<=h/\ evaluate(late_many n p,painted s(k+N.of_nat n))=(a,painted m h) /\ source_work bare(late_many n p)(painted s(k+N.of_nat n))=source_work bare p(painted s k).
Proof.
intros E G N;induction n.
- change(N.of_nat O)with 0;rewrite N.add_0_r;exists j;split;[lia|exact(conj E eq_refl)].
- destruct IHn as[h[J[A W]]].
destruct(late_run _ _ _ _ _ _ A G N)as[u[U[B V]]].
replace(k+N.of_nat(Datatypes.S n))with(k+N.of_nat n+1)by lia.
exists u;split;[lia|split;[exact B|exact(eq_trans V W)]].
Qed.
Lemma sparse_run n p(s:state 64 F)k a m j:N.of_nat n<=k ->evaluate(p,painted s(k-N.of_nat n))=(a,painted m j) ->a<>Some panSem.Error ->a<>Some panSem.TimeOut ->exists h,j<=h/\ evaluate(sparse n p,painted s k)=(a,painted m h) /\ source_work bare(sparse n p)(painted s k)=source_work bare p(painted s(k-N.of_nat n)).
Proof.
intros K E G N;destruct n as[|n].
- change(N.of_nat O)with 0 in*;rewrite N.sub_0_r in*;exists j;split;[lia|exact(conj E eq_refl)].
- unfold sparse;destruct(short_go p).
+destruct(paid_prefix n(delay p)s k ltac:(lia))as[A W];rewrite A,W.
replace(k-N.of_nat n)with(k-N.of_nat(Datatypes.S n)+1)by lia;exact(delay_run _ _ _ _ _ _ E G N).
+pose proof(many_run(Datatypes.S n)_ _ _ _ _ _ E G N)as X.
replace(k-N.of_nat(Datatypes.S n)+N.of_nat(Datatypes.S n))with k in X by lia;exact X.
Qed.
End Marked.
End Qeya.
Module Qeyb.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qao QeQ QaP Qay.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qexv Qexx QbM.
Local Open Scope fmap_scope.
Import Qeya Qexy Qexz.
Local Opaque orig_table shadow_table bare YA evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma reserve_limit f:(reserve f<=5)%nat.
Proof. unfold reserve;repeat match goal with|-context[if ?b then _ else _]=>destruct b;[lia|]end;lia. Qed.
Lemma while_run n e p(s:state 64 F): (n<=5)%nat ->advances n p(dec_clock s) -> (forall m:state 64 F,clock m<clock s ->advances n(While e p)m) ->advances n(While e p)s.
Proof.
intros N P Q r t k pad Plain C E Good Nt L;pose proof Plain as Orig;cbn[plain]in Plain;apply Bool.andb_true_iff in Plain as[Plain Front];apply N.leb_le in Front;cbn[front]in L;pose proof(bare_same n(While e p)Orig)as H;cbn[mark]in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite fix_clock_evaluate in E|-*.
rewrite !YaO;cbn[work_layer];unfold Yam;rewrite H,painted_eval.
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[injection E as<- _;contradiction].
destruct(negb _);[|injection E as<- <-;exists k;split;[lia|split;reflexivity]].
destruct(clock s=?0)eqn:Z;[injection E as<- _;contradiction|apply N.eqb_neq in Z].
change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia));cbn[negb andb].
change(dec_clock(painted s k))with(painted(dec_clock s)(k-1)).
assert(I:N.of_nat(toll n p)<=5)by(unfold toll;repeat match goal with|-context[if ?b then _ else _]=>destruct b end;lia).
rewrite<-!YaO.
destruct(evaluate(p,dec_clock s))as[a m]eqn:B.
assert(D:clock(dec_clock s)=clock s-1)by reflexivity.
destruct(P a m(k-1-N.of_nat(toll n p))pad Plain C B ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction)ltac:(lia))as(j&J&R&T).
destruct(sparse_run(toll n p)(mark n p)(dec_clock s)(k-1)a m j ltac:(lia)R ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction))as(u&U&Ru&Wu).
rewrite Ru,Wu,T;clear R T;assert(Ju:400*clock m+pad<=u)by lia;clear J U;rename Ju into J;clear j;rename u into j;pose proof(evaluate_clock _ _ _ _ B).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ B)C)as CM.
destruct a as[[]|];cbn[Ykh];try solve[injection E as<- <-;exists j;split;[exact J|split;reflexivity]].
all:destruct(Q m ltac:(lia)r t j pad Orig CM E Good Nt ltac:(cbn[front];lia))as(l&V&Y&U);cbn[mark]in Y,U;exists l;split;[exact V|split;[exact Y|now rewrite U]].
Qed.
End Marked.
End Qeyb.
Module Qeyc.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qao QeQ QaP Qay.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qexv Qexx QbM.
Local Open Scope fmap_scope.
Import Qexy Qexz.
Local Opaque orig_table shadow_table bare YA evaluate source_work.
Section Marked.
Context {F:Type}.
Definition simple(p:prog 64):Prop:=match p with|Dec _ _ _ _|Seq _ _|If _ _ _|While _ _|Call _ _ _|DecCall _ _ _ _ _=>False|_=>True end.
Lemma simple_run n p(s:state 64 F):simple p ->advances n p s.
Proof.
intros A r t k pad P C E Good Nt L;exists k;assert(Mon:=evaluate_clock _ _ _ _ E);pose proof(bare_same n p P)as H.
destruct p;try contradiction;try discriminate P;cbn[mark]in H|-*;rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite ?painted_eval;try unfold sh_mem_load,sh_mem_store in E|-*;unfold painted;rewrite ?is_valid_value_set_clock,?is_valid_value_set_code,?lookup_kvar_set_clock,?lookup_kvar_set_code;cbn[painted set_clock set_code locals memory memaddrs sh_memaddrs be ffi clock globals eshapes structs];repeat match type of E with context[match ?v with _=>_ end]=>destruct v eqn:? end;injection E as<- <-.
all:try match goal with v:varkind|-_=>destruct v end.
all:split;[cbn[clock]in Mon|-*;lia|split;[reflexivity|rewrite !YaO;cbn[work_layer];rewrite H;reflexivity]].
Qed.
End Marked.
End Qeyc.
Module Qeyd.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qao QeQ QaP Qay.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qexv Qexx QbM.
Local Open Scope fmap_scope.
Import Qexy Qexz.
Local Opaque orig_table shadow_table bare YA evaluate source_work.
Section Marked.
Context {F:Type}.
Lemma seq_run n p q(s:state 64 F):advances n p s ->(forall m,evaluate(p,s)=(None,m)->advances n q m) ->advances n(Seq p q)s.
Proof.
intros P Q r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.
apply Bool.andb_true_iff in Plain as[U V].
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite fix_clock_evaluate in E|-*.
rewrite !YaO;cbn[work_layer];rewrite H.
destruct(evaluate(p,s))as[a m]eqn:A.
destruct(P a m k(pad+N.of_nat(settle p)+front q)U C A ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction)ltac:(lia))as(j&J&B&D).
rewrite B;destruct a as[r0|].
- injection E as<- <-;exists j;split;[lia|split;[reflexivity|now rewrite<-!YaO,D]].
- destruct(paid_prefix(settle p) (mark n q)m j ltac:(lia))as[PE PW].
destruct(Q m eq_refl r t(j-N.of_nat(settle p))pad V(eq_trans(evaluate_code_invariant _ _ _ _ A)C)E Good Nt ltac:(lia))as(l&T&R&W).
rewrite PE;exists l;split;[exact T|split;[exact R|now rewrite<-!YaO,PW,D,W]].
Qed.
Lemma if_run n e p q(s:state 64 F):advances n p s ->advances n q s ->advances n(If e p q)s.
Proof.
intros P Q r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.
apply Bool.andb_true_iff in Plain as[U V].
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !YaO;cbn[work_layer];rewrite H,painted_eval.
destruct(eval s e)as[[[w]|fs|x fs]|];try solve[injection E as<- _;contradiction].
destruct(negb _).
- destruct(P r t k pad U C E Good Nt ltac:(lia))as(l&T&R&W);exists l;split;[exact T|split;[exact R|now rewrite<-!YaO,W]].
- destruct(Q r t k pad V C E Good Nt ltac:(lia))as(l&T&R&W);exists l;split;[exact T|split;[exact R|now rewrite<-!YaO,W]].
Qed.
Lemma dec_run n x sh e p(s:state 64 F): (forall v,advances n p(set_locals(locals s|+ (x,v))s)) ->advances n(Dec x sh e p)s.
Proof.
intros P r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !YaO;cbn[work_layer];rewrite H,painted_eval.
destruct(eval s e)as[v|];[|injection E as<- _;contradiction].
destruct(bool_decide _);[|injection E as<- _;contradiction].
set(z:=set_locals(locals s|+ (x,v))s)in*.
destruct(evaluate(p,z))as[a m]eqn:A;injection E as<- <-.
destruct(P v a m k pad Plain C A Good Nt L)as(l&T&R&W);fold z in R,W.
change(set_locals(locals(painted s k) |+ (x,v))(painted s k))with(painted z k).
rewrite R;exists l;split;[exact T|split;[reflexivity|now rewrite<-!YaO,W]].
Qed.
End Marked.
End Qeyd.
Module Qeye.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qao QeQ QaP Qay.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qexv Qexx QbM.
Local Open Scope fmap_scope.
Import Qexy Qexz Qeyb.
Local Opaque orig_table shadow_table bare YA evaluate source_work.
Section Marked.
Context {F:Type}.
Definition prior(s:state 64 F):=forall n p(m:state 64 F),(n<=5)%nat->clock m<clock s->advances n p m.
Lemma deccall_run n x shape0 f es q(s:state 64 F):prior s->(n<=5)%nat->advances n(DecCall x shape0 f es q)s.
Proof.
intros IH N r t k pad Plain C E Good Nt L;cbn[front]in L;pose proof(bare_same n _ Plain)as H;cbn[mark]in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !YaO;cbn[work_layer];unfold YgK;rewrite H,painted_eval.
rewrite C in E|-*;change(code(painted s k))with shadow_table.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- _;contradiction].
destruct(lookup_code orig_table f vs)as[[b[ls sh]]|]eqn:B;[|injection E as<- _;contradiction].
destruct(lookup_marked _ _ _ _ _ B)as[[Pl Bound]Look];rewrite Look.
destruct(clock s=?0)eqn:Z;[injection E as<- _;contradiction|apply N.eqb_neq in Z].
change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia)).
rewrite fix_clock_evaluate in E|-*.
set(z:=set_locals ls(dec_clock s))in*.
change(set_locals ls(dec_clock(painted s k)))with(painted z(k-1)).
destruct(evaluate(b,z))as[a m]eqn:Body.
assert(X:clock z=clock s-1)by reflexivity.
assert(Toll:N.of_nat(levy f)<=240)by(unfold levy;repeat match goal with|-context[if ?b then _ else _]=>destruct b;[lia|]end;lia).
destruct(paid_prefix(levy f)(mark(reserve f)b)z(k-1)ltac:(lia))as[PE PW].
rewrite PE,PW.
destruct(IH(reserve f)b z(reserve_limit f)ltac:(lia)a m(k-1-N.of_nat(levy f)) (pad+front q)Pl C Body ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction)ltac:(lia))as(j&J&R&T).
assert(J0:400*clock m+pad<=j)by lia.
rewrite R,T;pose proof(evaluate_clock _ _ _ _ Body)as M.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)as CM.
destruct a as[[]|];try solve[injection E as<- _;contradiction|injection E as<- <-;exists j;split;[exact J0|split;reflexivity]].
destruct(andb _ _)eqn:D;[|injection E as<- _;contradiction].
set(y:=set_var x v(set_locals(locals s)m))in*.
destruct(evaluate(q,y))as[a u]eqn:Y;injection E as<- <-.
destruct(IH n q y N ltac:(change(clock y)with(clock m);lia)a u j pad Plain CM Y Good Nt ltac:(change(clock y)with(clock m);lia))as(l&V&U&G).
change(set_var x v(set_locals(locals(painted s k))(painted m j)))with(painted y j).
rewrite U,G;exists l;split;[exact V|split;reflexivity].
Qed.
Definition mkind n(o:option(option(varkind*varname)*option(panLang.eid*(varname*prog 64)))):=match o with Some(dst,Some(tag,(x,h)))=>Some(dst,Some(tag,(x,mark n h)))|_=>o end.
Lemma call_run n kind f es(s:state 64 F):prior s->(n<=5)%nat->advances n(Call kind f es)s.
Proof.
intros IH N r t k pad Plain C E Good Nt L;pose proof(bare_same n _ Plain)as H.
assert(Ak:mark n(Call kind f es)=Call(mkind n kind)f es)by(destruct kind as[[dst[[tag[x h]]|]]|];reflexivity).
rewrite Ak in H|-*.
rewrite evaluate_eqn in E|-*;cbn[evaluate_body]in E|-*;rewrite !YaO;cbn[work_layer];unfold YgK;rewrite H,painted_eval.
rewrite C in E|-*;change(code(painted s k))with shadow_table.
destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- _;contradiction].
destruct(lookup_code orig_table f vs)as[[b[ls sh]]|]eqn:B;[|injection E as<- _;contradiction].
destruct(lookup_marked _ _ _ _ _ B)as[[Pl Bound]Look];rewrite Look.
destruct(clock s=?0)eqn:Z;[injection E as<- _;contradiction|apply N.eqb_neq in Z].
change(clock(painted s k))with k;rewrite(proj2(N.eqb_neq k 0)ltac:(lia)).
rewrite fix_clock_evaluate in E|-*.
set(z:=set_locals ls(dec_clock s))in*.
change(set_locals ls(dec_clock(painted s k)))with(painted z(k-1)).
destruct(evaluate(b,z))as[a m]eqn:Body.
assert(X:clock z=clock s-1)by reflexivity.
assert(Toll:N.of_nat(levy f)<=240)by(unfold levy;repeat match goal with|-context[if ?b then _ else _]=>destruct b;[lia|]end;lia).
destruct(paid_prefix(levy f)(mark(reserve f)b)z(k-1)ltac:(lia))as[PE PW].
rewrite PE,PW.
destruct(IH(reserve f)b z(reserve_limit f)ltac:(lia)a m(k-1-N.of_nat(levy f)) (pad+front(Call kind f es))Pl C Body ltac:(intros ->;injection E as<- _;contradiction)ltac:(intros ->;injection E as<- _;contradiction)ltac:(lia))as(j&J&R&T).
assert(J0:400*clock m+pad<=j)by lia.
rewrite R,T;pose proof(evaluate_clock _ _ _ _ Body)as M.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)as CM.
destruct a as[[]|];try solve[injection E as<- _;contradiction|injection E as<- <-;exists j;split;[exact J0|split;reflexivity]].
all:destruct kind as[[dst[[tag[x q]]|]]|];cbn[mkind]in*;try solve[injection E as<- <-;exists j;split;[exact J0|split;reflexivity]].
all:try match goal with|-context[negb ?b]=>destruct(negb b);[injection E as<- _;contradiction|]end.
all:try destruct dst as[[rk rt]|];try solve[injection E as<- <-;exists j;split;[exact J0|split;reflexivity]].
all:assert(Val:forall a b,is_valid_value(painted s k)a b=is_valid_value s a b)by(intros;unfold painted;rewrite is_valid_value_set_clock,is_valid_value_set_code;reflexivity).
all:rewrite !Val.
all:try solve[destruct(is_valid_value s rk rt v);[injection E as<- <-;exists j;destruct rk;split;try exact J0;split;reflexivity|injection E as<- _;contradiction]].
all:change(eshapes(painted s k))with(eshapes s);destruct(bool_decide(m0=tag));[|injection E as<- <-;exists j;split;[exact J0|split;reflexivity]].
all:destruct(FLOOKUP(eshapes s)m0);[|injection E as<- _;contradiction].
all:destruct(andb _ _);[|injection E as<- _;contradiction].
all:set(y:=set_var x v(set_locals(locals s)m))in*;destruct(IH n q y N ltac:(change(clock y)with(clock m);lia)r t j pad Plain CM E Good Nt ltac:(change(clock y)with(clock m);cbn[front]in J;lia))as(l&V&U&G);change(set_var x v(set_locals(locals(painted s k))(painted m j)))with(painted y j);rewrite U,G;exists l;split;[exact V|split;reflexivity].
Qed.
End Marked.
End Qeye.
Module Qeyf.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import Qao QeQ QaP Qay.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import SourceDeclarations.
Open Scope N_scope. Open Scope hol_string_scope.
Import Qexx QbM.
Local Open Scope fmap_scope.
Import Qexy Qexz Qeyb Qeyc Qeyd Qeye.
Local Opaque orig_table shadow_table bare YA evaluate source_work.
Section Marked.
Context {F:Type}.
Theorem marked_runs n p(s:state 64 F):(n<=5)%nat->advances n p s.
Proof.
assert(B:forall cap n p(s:state 64 F),clock s<N.of_nat cap ->(n<=5)%nat ->advances n p s).
{ induction cap as[|cap IH];[intros;lia|].
intros i q;induction q;intros x L N;try solve[apply simple_run;exact Logic.I].
all:assert(Sm:prior x)by(intros j b u NJ Lx;apply IH;lia).
- apply dec_run;intros;apply IHq;[exact L|exact N].
- apply seq_run;[apply IHq1;assumption|]. intros m E;apply IHq2;[pose proof(evaluate_clock _ _ _ _ E);lia|exact N].
- apply if_run;[apply IHq1|apply IHq2];assumption.
- apply while_run;[exact N|apply IHq;[change(clock(dec_clock x))with(clock x-1);lia|exact N]|].
intros;apply Sm;assumption.
- apply call_run;assumption.
- apply deccall_run;assumption. }
exact(B(Datatypes.S(N.to_nat(clock s)))n p s ltac:(lia)).
Qed.
End Marked.
End Qeyf.
Module Qeyg.
  Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import finite_map alist.
Import llist.
Import lprefix_lub.
Import string.
Import mlstring.
Import misc.
Import ffi.
Import asm.
Import panLang pan_globals.
Import panSem pan_commonProps panProps.
Open Scope N_scope.
Local Open Scope fmap_scope.
Open Scope hol_string_scope.
Import pan_globalsProof.
Import SourceOrder SourceFacts SourceAllocation SourceDeclarations SourceSemantics Parameters.
Import Ast HostMemory.
Import FrontendSimplify FrontendStructs FrontendGlobals.
Import Qa4G QG.
Local Opaque structured simplified guestAst sourceDeclarations.
Import Qa4H Qexv.
Import panProps.
Lemma nonfailure(s:panSem.state 64 HostMemory)k r t out:evaluate(entry_call,set_clock k s)=(r,t) ->YXZ r out ->semantics s(strlit "main") <>Fail.
Proof.
intros E O. assert(Nt:r<>Some panSem.TimeOut)by(intros ->;exact O).
unfold semantics;cbv zeta;destruct(classical_dec _)as[[j Bad]|Ok].
- change(Call None(strlit "main") [])with entry_call in Bad.
destruct(evaluate(entry_call,set_clock j s))as[a u]eqn:A.
assert(Na:a<>Some panSem.TimeOut)by(intros ->;exact Bad).
pose proof(evaluate_add_clock_eq _ _ _ _ j(conj E Nt))as Ej.
pose proof(evaluate_add_clock_eq _ _ _ _ k(conj A Na))as Ak.
change(set_clock(clock(set_clock k s)+j)(set_clock k s))with(set_clock(k+j)s)in Ej.
change(set_clock(clock(set_clock j s)+k)(set_clock j s))with(set_clock(j+k)s)in Ak.
rewrite N.add_comm,Ak in Ej;injection Ej as<- _.
destruct a as[[]|];exact(False_rect _ ltac:(first[exact Bad|exact O])).
- destruct(some _)as[b|]eqn:Chosen;[|discriminate].
apply targetProps.some_SOME in Chosen. destruct Chosen as(?&?&?&?&_&_&->);discriminate.
Qed.
Lemma early_context:decs_stcnames[]early=Some[].
Proof. vm_compute;reflexivity. Qed.
Lemma early_names:ALL_DISTINCT(MAP FST(functions early)).
Proof.
replace(MAP FST(functions early))with(MAP FST(functions structured));[exact YalA|].
vm_cast_no_check(eq_refl(MAP FST(functions structured))).
Qed.
Lemma early_size:SUM(MAP size_of_shape(dec_shapes early))=globalsWords.
Proof. vm_compute;reflexivity. Qed.
End Qeyg.
Module Qeyh.
  Import Base Classical.
Import arithmetic.
Import bit.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import lemmas.
Import pred_set.
Import finite_map alist.
Import llist.
Import lprefix_lub.
Import string.
Import mlstring.
Import misc.
Import ffi.
Import asm.
Import panLang pan_globals.
Import panSem pan_commonProps panProps.
Open Scope N_scope.
Local Open Scope fmap_scope.
Open Scope hol_string_scope.
Import pan_globalsProof.
Import SourceOrder SourceFacts SourceAllocation SourceDeclarations SourceSemantics Parameters.
Import Ast HostMemory.
Import FrontendSimplify FrontendStructs FrontendGlobals.
Import Qa4G QG.
Local Opaque structured simplified guestAst sourceDeclarations.
Import Qa4H Qexv.
Import panProps.
Import Qeyg.
Theorem early_entry input s0 k r t:evaluate_decls(set_structs[] (sourceInitialState input))shadow=Some s0 ->evaluate(entry_call,set_clock k s0)=(r,t) ->r<>Some panSem.Error ->exists c0 ct,evaluate_decls(set_structs[] (sourceInitialState input))early=Some c0/\ evaluate(entry_call,set_clock k c0)=(r,ct) /\ clock ct=clock t/\ ffi ct=ffi t.
Proof.
intros D E good. unfold early.
set(initial:=set_structs[] (sourceInitialState input))in*.
assert(start_rel:pan_simpProof.state_rel initial initial(code initial)).
{ split; [unfold initial;reflexivity|]. split; [auto|].
intros f ps p sh lookup. change(FLOOKUP FEMPTY f=Some(ps,(p,sh)))in lookup;discriminate lookup. }
destruct(pan_simpProof.state_rel_evaluate_decls_aux shadow initial initial s0 start_rel D)as[c0[decls rel]].
destruct rel as[R[_ translated]]. exists c0,(set_code(code c0)t). split; [exact decls|].
split; [|split;reflexivity].
replace(set_clock k c0)with(set_code(code c0) (set_clock k s0))by(rewrite R at 2;destruct s0;reflexivity).
exact(pan_simpProof.compile_correct_aux entry_call(set_clock k s0)r t(code c0)E good translated).
Qed.
Definition shadow_run input out events cap:=exists s0 res t,evaluate_decls(set_structs[] (sourceInitialState input))shadow=Some s0/\ evaluate(entry_call,set_clock cap s0)=(res,t) /\ YXZ res out/\ events=io_events(ffi t).
Lemma early_identity:early=pan_structs.compile_top early.
Proof. vm_cast_no_check(eq_refl early). Qed.
Theorem local_globals_observe input mem ls k: (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->semantics_decls(sourceInitialState input) (strlit "main")early<>Fail ->Yal1 k(sourceInitialState input) (strlit "main")early=Yal1(SUC k) (Yal8 input mem ls) (strlit "main")later.
Proof.
intros memory_ok src. unfold later.
pose proof(source_globals_allocatable input)as alloc. unfold pan_to_wordProof.globals_allocatable in alloc.
rewrite source_structs_empty in alloc;cbn[THE]in alloc. rewrite source_globals_size in alloc.
destruct alloc as(_&disjoint&outside&fits).
apply(Yal7 k _ _ _ _(bytes_in_word*n2w globalsWords)%w(addresses(top_addr(sourceInitialState input))globalsWords)mem ls).
split; [exact early_names|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
split; [vm_compute;reflexivity|]. split; [vm_compute;intuition congruence|].
split; [now rewrite early_size|]. split; [now rewrite early_size|].
split; [exact disjoint|]. split; [exact memory_ok|]. split; [exact outside|].
split; [rewrite early_size,N.mul_comm;exact fits|]. split.
- rewrite early_identity;apply pan_structsProof.compile_top_no_names.
- exact src.
Qed.
Theorem local_globals_run input mem ls out events cap: (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->shadow_run input out events cap ->exists ctx s r t,decs_stcnames[]later=Some ctx/\ evaluate_decls(set_structs ctx(Yal8 input mem ls))later=Some s/\ evaluate(entry_call,set_clock(SUC cap)s)=(r,t) /\ YXZ r out/\ events=io_events(ffi t).
Proof.
intros M(s0&r&t&D0&E0&O&obs0).
destruct(early_entry input s0 cap r t D0 E0 ltac:(intros ->;exact O))as(c0&ct&D&E&Clk&Obs).
assert(obs:events=io_events(ffi ct))by now rewrite Obs.
assert(Nf:semantics_decls(sourceInitialState input)(strlit "main")early<>Fail).
{ unfold semantics_decls;rewrite early_context,D. exact(nonfailure _ _ _ _ _ E O). }
pose proof(local_globals_observe input mem ls cap M Nf)as walk.
assert(priced:Yal1 cap(sourceInitialState input) (strlit "main")early=Some(r,events)).
{ unfold Yal1;rewrite early_context,D. unfold Yal0;change(TailCall(strlit "main") [])with entry_call. now rewrite E,obs. }
rewrite walk in priced. destruct(YalC _ _ _ _ _ _ priced)as(ctx&s&u&C&A&R&same).
exists ctx,s,r,u;repeat split;try assumption;symmetry;exact same.
Qed.
End Qeyh.
Module Qeyi.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import QeQ QaP.
Open Scope N_scope.
Import ZArith.
Import Qewx Qexw QMo.
Local Opaque evaluate.
Lemma loop_consumes_break {F} g p(s t:state 64 F):evaluate(While g p,s)<>(Some panSem.Break,t).
Proof.
remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|]in E;try discriminate E;destruct(negb _)in E;[|discriminate E].
destruct(clock s=?0)%N eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B;[destruct r|];try discriminate E;pose proof(evaluate_clock _ _ _ _ B)as Cl;cbn[clock dec_clock set_clock]in Cl;exact(IH(clock u)ltac:(lia)u eq_refl E).
Qed.
Lemma no_brk {F} p:straight p=true ->forall(st u:state 64 F),evaluate(p,st)<>(Some panSem.Break,u).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[straight];intros C st u E;try discriminate C.
all:try exact(loop_consumes_break _ _ _ _ E).
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with|context[match ?x with _=>_ end]=>destruct x end;discriminate E].
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r t]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[r|]t]eqn:R;[injection E as ->_;exact(IH _ A _ _ R)|exact(IH _ B _ _ E)].
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(IH _ A _ _ E)|exact(IH _ B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];destruct o as[[dst[[tag[var h]]|]]|];try discriminate E;repeat match type of E with|context[if ?test then _ else _]=>destruct test|context[match FLOOKUP ?m ?v with _=>_ end]=>destruct(FLOOKUP m v) |context[match dst with _=>_ end]=>destruct dst as[[? ?]|]end;try discriminate E.
all:try exact(IH h C _ _ E).
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E];destruct(evaluate(p,_))as[r last]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- unfold sh_mem_load in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- unfold sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Lemma no_cont {F} b allow p:safe b allow p=true ->forall(st u:state 64 F),evaluate(p,st)<>(Some panSem.Continue,u).
Proof.
revert p;fix IH 1;intro p;destruct p;cbn[safe];intros C st u E;try discriminate C;try solve[exact(YaIM _ _ _ _ E)].
all:rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
all:try solve[repeat match type of E with|context[match ?x with _=>_ end]=>destruct x end;discriminate E].
- destruct(eval st e);[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r t]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[r|]t]eqn:R;[injection E as ->_;exact(IH _ A _ _ R)|exact(IH _ B _ _ E)].
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(IH _ A _ _ E)|exact(IH _ B _ _ E)].
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];destruct o as[[dst[[tag[var h]]|]]|];try discriminate E;repeat match type of E with|context[if ?test then _ else _]=>destruct test|context[match FLOOKUP ?m ?v with _=>_ end]=>destruct(FLOOKUP m v) |context[match dst with _=>_ end]=>destruct dst as[[? ?]|]end;try discriminate E.
all:try exact(IH h C _ _ E).
- destruct(OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate E].
destruct(clock st=?0);[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[r|]t];[destruct r|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E];destruct(evaluate(p,_))as[r last]eqn:R;injection E as ->_;exact(IH _ C _ _ R).
- unfold sh_mem_load in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- unfold sh_mem_store in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Local Opaque shadow_table a5 bare evaluate.
Local Open Scope Z_scope.
Definition second {F} (e:exp 64)(q:prog 64)(st:state 64 F):Z:=match e with|Cmp _(Var Local x)_=>if(bool_decide(e=guard x) &&doubles x q)then if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 0))))then 3*award 10 q else if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 1))))then 2*award 10 q else if bool_decide(FLOOKUP(locals st)x=Some(Val(Word(n2w 2))))then award 10 q else 0 else 0|_=>0 end.
Lemma second_nonnegative {F} e q(st:state 64 F):0<=second e q st.
Proof.
unfold second,award;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;lia.
Qed.
Fixpoint bonus {F} (p:prog 64)(st:state 64 F):Z:=match p with|Seq x _=>bonus x st|While e q=>match eval st e with Some(Val(Word w))=>if negb(bool_decide(w=n2w 0))then award 10 q+second e q st else 0|_=>0 end|_=>0 end.
Lemma positive {F} p(st:state 64 F):0<=bonus p st.
Proof.
induction p;cbn[bonus];try lia;pose proof(second_nonnegative e p st);unfold award in*;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;lia.
Qed.
Lemma hit_guard x e g:hits x e g=true ->e=panLang.Const(n2w 0) /\ g=guard x.
Proof.
unfold hits;destruct e;try discriminate;destruct g;try discriminate;repeat match goal with|-context[match ?v with _=>_ end]=>destruct v;try discriminate end;rewrite !Bool.andb_true_iff;intros[[A B]C];apply bool_decide_spec in A,B,C;unfold guard;split;congruence.
Qed.
Lemma after_zero {F} x e p(st:state 64 F)v:eval st e=Some v ->credit 10 x e p<=bonus p(set_locals(locals st|+ (x,v))st).
Proof.
intro E;destruct p;try exact(positive _ _).
destruct p1;try exact(positive _ _).
unfold credit;destruct(hits _ _ _)eqn:B;[|exact(positive _ _)].
apply hit_guard in B as[-> ->].
cbn[eval]in E;injection E as<-.
cbn[bonus guard eval locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x));[|congruence].
change(award 10 p1+ (if doubles x p1 then 3*award 10 p1 else 0) <=award 10 p1+second(guard x)p1(set_locals(locals st|+ (x,Val(Word(n2w 0))))st)).
cbn[second guard locals set_locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x));[|congruence].
unfold guard;repeat match goal with|-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end;destruct(doubles x p1);apply Z.le_refl.
Qed.
Lemma plain_cost p:plain p=true ->snd(fst(flows 10 a5 p))=base p.
Proof.
induction p;cbn[plain];intro H;try discriminate;cbn[flows base fst snd].
- rewrite IHp by assumption. assert(credit 10 m e p=0)by(destruct p;try reflexivity;destruct p1;try reflexivity;discriminate).
lia.
- lia.
- apply Bool.andb_true_iff in H as[A B];rewrite IHp1,IHp2 by assumption;lia.
Qed.
Lemma plain_result {F} p(st u:state 64 F)r:plain p=true ->evaluate(p,st)=(r,u) ->r=None \/r=Some panSem.Error.
Proof.
revert st u r;induction p;intros st u z H E;try discriminate H;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[destruct(bool_decide _)|];try(injection E as<- _;auto).
destruct(evaluate(p,_))as[r t]eqn:R;injection E as<- _;eapply IHp;eassumption.
- repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;injection E as<- _;auto.
- apply Bool.andb_true_iff in H as[A B].
destruct(evaluate(p1,st))as[[w|]t]eqn:R;[injection E as<- _;eapply IHp1|eapply IHp2];eassumption.
Qed.
Lemma second_paid {F} e p(st t:state 64 F):evaluate(p,dec_clock st)=(None,t) ->second e p st<=bonus(While e p)t.
Proof.
intro E;unfold second.
destruct e;try apply positive;destruct e1;try apply positive;destruct v;try apply positive.
destruct(_&&_)%bool eqn:B;[|apply positive].
apply Bool.andb_true_iff in B as[D W];apply bool_decide_spec in D.
pose proof W as W0;unfold doubles in W.
destruct(walk m p false)as[[]|]eqn:J;try discriminate W.
rewrite D.
destruct(bool_decide(FLOOKUP(locals st)m=Some(Val(Word(n2w 0)))))eqn:A0.
{ apply bool_decide_spec in A0.
pose proof(advance 0%N ltac:(auto)_ _(dec_clock st)t _ _ J A0 E)as T.
unfold at_bit in T;cbn[bonus guard eval];rewrite T.
change(3*award 10 p<=award 10 p+second(guard m)p t).
cbn[second guard];rewrite T,W0.
repeat match goal with|-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end.
assert(0<=award 10 p)by(unfold award;destruct(plain p);lia).
cbn[andb];repeat match goal with|-context[bool_decide ?d]=>destruct(bool_decide d)end;lia. }
destruct(bool_decide(FLOOKUP(locals st)m=Some(Val(Word(n2w 1)))))eqn:A1.
{ apply bool_decide_spec in A1.
pose proof(advance 1%N ltac:(auto)_ _(dec_clock st)t _ _ J A1 E)as T.
unfold at_bit in T;cbn[bonus guard eval];rewrite T.
change(2*award 10 p<=award 10 p+second(guard m)p t).
cbn[second guard];rewrite T,W0.
repeat match goal with|-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end.
assert(0<=award 10 p)by(unfold award;destruct(plain p);lia).
cbn[andb];repeat match goal with|-context[bool_decide ?d]=>destruct(bool_decide d)end;lia. }
destruct(bool_decide(FLOOKUP(locals st)m=Some(Val(Word(n2w 2)))))eqn:A2.
{ apply bool_decide_spec in A2.
pose proof(advance 2%N ltac:(auto)_ _(dec_clock st)t _ _ J A2 E)as T.
unfold at_bit in T;cbn[bonus guard eval];rewrite T.
change(award 10 p<=award 10 p+second(guard m)p t).
cbn[second guard];rewrite T,W0.
repeat match goal with|-context[bool_decide ?d]=>rewrite(proj2(bool_decide_spec d)eq_refl)end.
assert(0<=award 10 p)by(unfold award;destruct(plain p);lia).
cbn[andb];repeat match goal with|-context[bool_decide ?d]=>destruct(bool_decide d)end;lia. }
- apply positive.
Qed.
Lemma second_zero {F} e p(st:state 64 F):award 10 p=0 ->second e p st=0.
Proof. unfold second;intro A;rewrite A;repeat match goal with|-context[match ?x with _=>_ end]=>destruct x end;lia. Qed.
End Qeyi.
Module Qeyj.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import QeQ QaP Qay.
Open Scope N_scope.
Import ZArith.
Import Qexw.
Local Opaque evaluate.
Import Qeyi.
Section Simulation.
Variable defs:list(funname*(list(varname*shape)*(prog 64*shape))).
Hypothesis OK:List.forallb(ok 10 a5)defs=true.
Variable charge:prog 64->N.
Hypothesis Above:forall p,bare p<=charge p.
Context {F:Type}.
Definition paid(p:prog 64) (st:state 64 F) (k:N) (out:option(result 64)*state 64 F) :=fst out<>Some panSem.TimeOut ->fst out<>Some panSem.Error ->let balance:=(Z.of_N k+10*Z.of_N(clock(snd out))-10*Z.of_N(clock st)-bonus p st)%Z in(fst(fst(flows 10 a5 p))<=balance)%Z/\ (fst out=None -> (snd(fst(flows 10 a5 p))<=balance)%Z) /\ (forall v,fst out=Some(panSem.Return v) -> (snd(flows 10 a5 p)<=balance)%Z).
Definition priced_run(f:@subrun F)p:=forall st k,valid p=true ->code st=env defs ->f p st=Some k ->paid p st k(evaluate(p,st)).
Lemma tick_exit p(st u:state 64 F)r:is_t p=true ->evaluate(p,st)=(Some r,u) ->r=panSem.TimeOut \/r=panSem.Error.
Proof. intros T E;destruct p;try discriminate T;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;first[left;congruence|right;congruence]. Qed.
Ltac cash:=repeat multimatch goal with H:paid ?p ?s _ _|- _=>match goal with _: (0<=bonus p s)%Z|- _=>fail 1|_=>pose proof(positive p s)end end;unfold paid in*;cbn[bonus fst snd flows clock set_locals dec_clock set_clock empty_locals set_var upd_locals set_global set_globals set_kvar]in*;let Nt:=fresh in let Ne:=fresh in intros Nt Ne;try solve[exfalso;apply Nt;reflexivity|exfalso;apply Ne;reflexivity];repeat match goal with H:?r<>Some panSem.TimeOut ->_|- _=>specialize(H ltac:(congruence)ltac:(congruence))end;repeat match goal with H:_/\ _|-_=>destruct H end;try match goal with|-context[if is_t ?q then _ else _]=>let T:=fresh in destruct(is_t q)eqn:T; [try solve[match goal with H:evaluate(q,?s)=(Some ?r,?u)|-_=>destruct(tick_exit _ _ _ _ T H);congruence end]|]end;try match goal with B:straight _=_|-_=>rewrite B in*end; (split;[|split;[let D:=fresh in intro D;try discriminate D|let v:=fresh in let D:=fresh in intros v D;try discriminate D]]);repeat match goal with H:forall v,?r=Some(panSem.Return v) ->_|- _=>first[specialize(H _ eq_refl)|specialize(H _ ltac:(eassumption))|clear H]end;repeat match goal with H:?r=None ->_|- _=>first[specialize(H eq_refl)|specialize(H ltac:(assumption))|clear H]end;try match goal with|-context[if straight ?q then _ else _]=>destruct(straight q)end;first[lia|exfalso;match goal with H:fst(evaluate(?q,?s))=_|-_=>rewrite evaluate_eqn in H;cbn[evaluate_body]in H;try unfold sh_mem_load,sh_mem_store in H;repeat match type of H with context[match ?x with _=>_ end]=>destruct x in H end;discriminate H end].
Lemma priced_layer lower: (forall p,priced_run lower p) ->forall p,priced_run(work_layer charge lower)p.
Proof.
intros low p;induction p;intros st k V M W;lazymatch type of W with work_layer _ _ ?q _=_=>pose proof(Above q)as AB end.
all:try discriminate V.
all:try solve[lazymatch type of W with work_layer _ _ ?q _=_=>pose proof(YGj q 0 eq_refl st)end;cbn[work_layer]in W;injection W as<-;cash].
all:pose proof V as Whole.
all:unfold valid in V;cbn[safe]in V;try apply Bool.andb_true_iff in V as[V1 V2].
all:rewrite evaluate_eqn;cbn[evaluate_body];rewrite ?fix_clock_evaluate;cbn[work_layer]in W.
- destruct(eval st e)as[v|]eqn:Ex; [destruct(bool_decide _)|];try(try injection W as<-;cash).
destruct(work_layer charge lower p _)as[n|]eqn:A; [|discriminate W].
pose proof(after_zero m _ p _ _ Ex)as Bonus;pose proof(IHp(set_locals(locals st|+ (m,v))st)_ V M A)as C. destruct(evaluate(p,_));injection W as<-.
cash.
- destruct(work_layer charge lower p1 st)as[n|]eqn:A;destruct(evaluate(p1,st))as[[r|]t]eqn:E;try discriminate W;pose proof(IHp1 _ _ V1 M A)as C;rewrite E in C;cbn[snd]in*.
+injection W as<-;cash.
+destruct(work_layer charge lower p2 t)as[more|]eqn:B; [|discriminate].
pose proof(IHp2 _ _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B);injection W as<-;cash.
- destruct(eval st e)as[[[w]|vals|name vals]|];try(try injection W as<-;cash).
destruct(negb _);match type of W with context[work_layer _ _ ?q ?t] =>destruct(work_layer charge lower q t)eqn:A; [|discriminate W];match goal with IH:priced_run _ q|- _=>pose proof(IH _ _ ltac:(assumption)M A)end end;injection W as<-;cash.
- apply Z.leb_le in V1. unfold Yam in W;unfold paid;cbn[bonus]. destruct(eval st e)as[[[w]|vals|name vals]|];try(try injection W as<-;cash).
destruct(negb(bool_decide _)); [|try injection W as<-;cash].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;cash|].
cbn[negb andb]in W. rewrite ?fix_clock_evaluate.
destruct(work_layer charge lower p(dec_clock st))as[n|]eqn:A;destruct(evaluate(p,dec_clock st))as[r t]eqn:E;try discriminate W.
pose proof(IHp(dec_clock st)_ V2 M A)as C. rewrite E in C.
assert(No:r<>Some panSem.Continue)by(intro D;subst r;exact(no_cont _ _ _ V2 _ _ E)).
assert(Active:award 10 p=0%Z \/ (r=None/\ (award 10 p<=snd(fst(flows 10 a5 p))-10)%Z) \/r=Some panSem.Error).
{ unfold award;destruct(plain p)eqn:H;[|auto].
rewrite(plain_cost _ H);destruct(plain_result _ _ _ _ H E)as[-> | ->];auto.
destruct(Z_le_gt_dec(base p)10);[left;lia|right;left;split;[reflexivity|lia]]. }
destruct(straight p)eqn:Br;[pose proof(no_brk _ Br(dec_clock st)t)as NB|].
all:destruct r as[[]|];try solve[exfalso;apply No;reflexivity|exfalso;apply NB;exact E];cbn[Ykh]in W;try solve[injection W as<-;assert(award 10 p=0%Z)by(intuition congruence);pose proof(second_zero e p st ltac:(assumption));cash];try solve[injection W as<-;cash].
all:destruct Active as[Haward|[[_ Haward]|Bad]];try discriminate Bad.
all:first[pose proof(second_zero e p st Haward)|pose proof(second_paid e p st t E)].
all:destruct(lower(While e p)t)as[more|]eqn:B; [|discriminate W];pose proof(low(While e p)t _ Whole(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B);injection W as<-;cash.
- rename V into V2. unfold YgK in W.
destruct(OPT_MMAP _ _)as[vs|]; [|try injection W as<-;destruct o as[[dest[[tag[var h]]|]]|];cash].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L; [|try injection W as<-;destruct o as[[dest[[tag[var h]]|]]|];cash].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;destruct o as[[dest[[tag[var h]]|]]|];cash|].
rewrite ?fix_clock_evaluate.
set(entry:=set_locals ls(dec_clock st))in*.
destruct(lower body entry)as[n|]eqn:A; [|destruct(evaluate(body,entry));discriminate W].
destruct(rate_callee defs OK _ _ _ _ _ _ M L)as[valid credit]. unfold surplus in credit.
pose proof(low _ entry _ valid M A)as C.
destruct(evaluate(body,entry))as[r t]eqn:E. subst entry.
destruct r as[[]|];destruct o as[[dest[[tag[var h]]|]]|];cbn beta iota in W,V2;try solve[injection W as<-;cash].
all:repeat match goal with| |- context[if ?test then _ else _] =>destruct test|dest:option(varkind*_) |- _=>destruct dest as[[? ?]|] | |- context[FLOOKUP ?m ?v] =>destruct(FLOOKUP m v)end;try match goal with|- context[set_kvar ?vk _ _ _] =>destruct vk end;try solve[injection W as<-;cash].
all:match goal with|- context[evaluate(?h,?u)] =>destruct(lower h u)as[more|]eqn:B; [|discriminate W];pose proof(low h u _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as D end;injection W as<-;cash.
- rename V into V2. unfold YgK in W.
destruct(OPT_MMAP _ _)as[vs|]; [|try injection W as<-;cash].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L; [|try injection W as<-;cash].
destruct(clock st=? 0)eqn:Z; [apply N.eqb_eq in Z;injection W as<-;cash|].
rewrite ?fix_clock_evaluate.
set(entry:=set_locals ls(dec_clock st))in*.
destruct(lower body entry)as[n|]eqn:A; [|destruct(evaluate(body,entry));discriminate W].
destruct(rate_callee defs OK _ _ _ _ _ _ M L)as[valid credit]. unfold surplus in credit.
pose proof(low _ entry _ valid M A)as C.
destruct(evaluate(body,entry))as[r t]eqn:E. subst entry.
destruct r as[[]|];cbn beta iota in W;try solve[injection W as<-;cash].
destruct(andb _ _); [|injection W as<-;cash].
match type of W with context[lower ?q ?u] =>destruct(lower q u)as[more|]eqn:B; [|discriminate W];pose proof(low q u _ V2(eq_trans(evaluate_code_invariant _ _ _ _ E)M)B)as D;destruct(evaluate(q,u))end.
injection W as<-;cash.
- injection W as<-;destruct(clock st=? 0);cash.
Qed.
Theorem priced_work_clock p(s:state 64 F)k:valid p=true ->code s=env defs ->source_work charge p s=Some k ->paid p s k(evaluate(p,s)).
Proof.
assert(H:forall d p,priced_run(Ybq charge d)p).
{ induction d;apply priced_layer;[intros q st n V M bad;discriminate bad|exact IHd]. }
apply H.
Qed.
End Simulation.
End Qeyj.
Module Qeyk.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panSem.
Import Ast.
Import list.
Import extra.
Import alist.
Import option.
Import panLang.
Import panProps.
Import QeQ QaP.
Open Scope N_scope.
Import ZArith.
Local Open Scope Z_scope.
Import Qexw.
Import SourceDeclarations.
Lemma allowance_ok:List.forallb(ok 10 a5)(functions sourceDeclarations)=true/\ fst(a5(strlit "main"))= (-5)%Z.
Proof. vm_compute;split;reflexivity. Qed.
Definition unmarked_ok:=proj1 allowance_ok.
End Qeyk.
Module Qeyl.
Import Base.
Import panSem panProps.
Import targetSem.
Import ffi.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import GasLimit.
Import Submission.
Import Qa3g Qj3 Qay Qao QG QmN.
Open Scope N_scope.
Import ZArith.
Import QdOE Qfl QdOm QdOn.
Import SourceOrder SourceDeclarations.
Import finite_map.
Import Qexv Qexy Qexw Qeyj Qeyk.
Local Opaque sourceDeclarations shadow a5 panSem.evaluate.
Lemma marked_floor:fst(fst(flows 10 a5 entry_call))=(-14)%Z.
Proof. unfold entry_call;cbn[flows fst snd];rewrite(proj2 allowance_ok);reflexivity. Qed.
Definition budget_ticks(n:N):=(n+14)/10.
Lemma dominates p:bare p<=YA p.
Proof. unfold bare;destruct p;try lia;destruct p1;lia. Qed.
Theorem work_clock input out budget:Yajn input out budget ->Ykmy input out(budget_ticks budget).
Proof.
intros bounded ctxt s0 k res t D I E O.
destruct(Yaz YA entry_call(set_clock k s0))as[n W].
pose proof(bounded _ _ _ _ _ _ D I E O W)as Price.
rewrite guest_ast_structs_empty in D;injection D as<-.
rewrite<-source_declarations_evaluation in I.
assert(M:panSem.code(set_clock k s0)=orig_table)by exact(evaluate_decls_functions _ _ s0 I).
pose proof(Qeyj.priced_work_clock _ unmarked_ok YA dominates entry_call(set_clock k s0)n eq_refl M W)as Paid.
rewrite E in Paid;unfold Qeyj.paid in Paid;destruct(Paid ltac:(cbn[fst];intros ->;exact O)ltac:(cbn[fst];intros ->;exact O))as[P _];rewrite marked_floor in P.
cbn[Qeyi.bonus entry_call snd clock set_clock]in P;unfold budget_ticks;lia.
Qed.
End Qeyl.
Module Qeym.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte.
Import pred_set.
Import finite_map alist sptree.
Import mlstring.
Import misc.
Import ffi.
Import asm.
Import wordLang(word_loc(..)).
Import loopLang pan_common.
Import loopSem pan_commonProps.
Open Scope N_scope.
Import loopProps.
  Section Clock2.
Context {a:N} {ffi_t:Type}.
Implicit Types s t:state a ffi_t.
Lemma YmzN l r s q s' ck:cut_res l(r,s) = (q,s') ->q<>SOME TimeOut ->ck<=clock s' ->cut_res l(r,set_clock(clock s - ck)s) = (q,set_clock(clock s' - ck)s').
Proof.
unfold cut_res;destruct(IS_SOME r); [intros H _;inversion H;reflexivity|].
rewrite cut_state_set_clock. destruct(cut_state l s)as[s0|]eqn:E;cbn[OPTION_MAP]; [|intros H _;inversion H;reflexivity].
pose proof(cut_state_clock _ _ _ E)as Hc.
destruct(N.eqb_spec(clock s0)0)as[Z|Z];intros H Hq L;inversion H;subst;cbn[clock dec_clock set_clock]in L; [congruence|].
cbn[clock set_clock]. destruct(N.eqb_spec(clock s - ck)0); [lia|].
f_equal. unfold dec_clock,set_clock;cbn[clock]. f_equal. lia.
Qed.
Ltac state_eq:=unfold dec_clock,call_env,set_var,set_vars,set_globals,set_clock,set_locals,set_memory,set_ffi;cbn[clock locals globals memory mdomain sh_mdomain code be ffi base_addr top_addr];f_equal;lia.
Ltac rnt:=first[discriminate|assumption|congruence|match goal with E:cut_res _(?r,_) = (?q,_) |- ?r<>_=>eapply cut_res_not_timeout; [exact E|assumption]end].
Theorem YmzO:forall(p:prog a)t res st ck,evaluate(p,t) = (res,st) /\ res<>SOME TimeOut ->ck<=clock st ->evaluate(p,set_clock(clock t - ck)t) = (res,set_clock(clock st - ck)st).
Proof.
enough(G:forall x:prog a*state a ffi_t,forall res st ck,evaluate x= (res,st) ->res<>SOME TimeOut ->ck<=clock st ->evaluate(fst x,set_clock(clock(snd x) - ck) (snd x)) = (res,set_clock(clock st - ck)st))by(intros p t res st ck[H1 H2];exact(G(p,t)res st ck H1 H2)).
intros x;induction x as[[p t]IH]using(well_founded_induction eval_lt_wf).
intros res st ck H Hres Left;cbn[fst snd]in*.
destruct p;unfold_eval_in H;unfold_eval.
all:repeat first[rewrite fix_clock_evaluate in H|split_nonrec H|match type of H with|evaluate _=_=>fail 1|context[evaluate ?x] =>let r:=fresh "r" in let t:=fresh "t" in let E:=fresh "Ev" in destruct(evaluate x)as[r t]eqn:E;cbn beta iota zeta in H end].
all:try match type of H with(_,_) = (_,_) =>injection H as<- <- end.
all:unfold exit_loop in Hres;cbn beta iota in Hres.
all:try(exfalso;apply Hres;reflexivity).
all:repeat match goal with|E: (?k=? 0)%N=false|- _=>let c:=fresh "C" in pose proof(proj1(N.eqb_neq _ _)E)as c;revert E end;intros.
all:repeat match goal with|E:loop_arith _ _=SOME _|- _=>let c:=fresh "C" in pose proof(loop_arith_clock _ _ _ E)as c;revert E|E:mem_store _ _ _=SOME _|- _=>let c:=fresh "C" in pose proof(mem_store_clock _ _ _ _ E)as c;revert E|E:cut_state _ _=SOME _|- _=>let c:=fresh "C" in pose proof(cut_state_clock _ _ _ E)as c;revert E|E:sh_mem_op _ _ _ _= (_,_) |- _=>let c:=fresh "C" in pose proof(sh_mem_op_clock _ _ _ _ _ _ E)as c;revert E end;intros.
all:repeat match goal with|E:evaluate _= (_,_) |- _=>pose proof(evaluate_clock _ _ _ _ E);revert E|E:cut_res _(_,_) = (_,_) |- _=>pose proof(cut_res_clock _ _ _ _ _ E);revert E end;intros.
all:cbn[dec_clock call_env set_clock set_locals set_var set_vars set_globals set_memory set_ffi clock]in Left.
all:repeat first[progress(autorewrite with clk) |progress(cbn beta iota zeta) |rewrite fix_clock_evaluate|progress(unfold exit_loop) |progress(cbn[option_map fst snd]) |match goal with|E: ?x=_|- context[?x] =>tryif is_var x then fail else lazymatch x with evaluate _=>fail|cut_res _ _=>fail|_=>rewrite E end end|match goal with| |- context[(?k - ?c=? 0)%N] =>rewrite(proj2(N.eqb_neq(k - c)0))by(state_cbn;lia)end|match goal with| |- context[evaluate(?c, ?X)] =>match goal with|Ev:evaluate(c, ?s') = (?r, ?s'') |- _=>replace X with(set_clock(clock s' - ck)s')by state_eq;let HH:=fresh "HH" in pose proof(IH(c,s')ltac:(prove_lt)r s'' ck Ev ltac:(rnt)ltac:(state_cbn;lia))as HH;cbn[fst snd]in HH;rewrite HH;clear HH end end|match goal with| |- context[cut_res ?l(?r, ?X)] =>match goal with|E:cut_res l(r, ?Y) = (?q, ?Y') |- _=>replace X with(set_clock(clock Y - ck)Y)by state_eq;rewrite(YmzN _ _ _ _ _ ck E ltac:(rnt)ltac:(state_cbn;lia))end end].
all:try solve[first[reflexivity|f_equal;state_eq]].
Qed.
End Clock2.
End Qeym.
Module Qeyn.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.
Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.
Import pan_commonProps loopSem loopProps.
Open Scope N_scope.
Import crep_to_loopProof.
Import Qa4E Qa4I.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qa4J QdOE QdOF Qdn8 Qew2 Qdo5 Qdn7 Qew5 Qew8.
Lemma simplified_billed:billed(FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap FrontendCrep.crep))=FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (alist_to_fmap YlXP).
Proof.
apply fmap_ext;intro f;unfold billed,YlXP;rewrite !FLOOKUP_FMAP_MAP2,!FLOOKUP_alist_to_fmap.
generalize FrontendCrep.crep;induction l as[|[g[ns p]]l IH];[reflexivity|].
cbn[ALOOKUP List.map]. destruct(decide(g=f));[subst g|exact IH].
assert(E:forall n,cticks n(crep_arith.simp_prog p)=crep_arith.simp_prog(cticks n p)).
{ induction n;[reflexivity|cbn[cticks crep_arith.simp_prog];rewrite IHn;reflexivity]. }
change(Some(ns,cticks(entry_fee f)(crep_arith.simp_prog p))=Some(ns,crep_arith.simp_prog(cticks(entry_fee f)p))).
rewrite E;reflexivity.
Qed.
Theorem YmzP input mem target_mem out events cap pad(base:N) : (forall addr,ordinaryDomain addr ->sourceMemory addr=mem addr) ->mem_rel mem target_mem(crepSem.memaddrs(YF9 input mem)) ->Ykmy input out cap ->sourceBehaviour input=Terminate out events ->let k:=SUC cap+pad in exists ck r u,ck<=guest_entry_grade input mem k/\ evaluate(loopLang.Call None(Some first_name) []None,set_clock(SUC cap+ck) (metered_initial input mem base target_mem))=(r,u) /\ YalN r out/\ events=io_events(loopSem.ffi u).
Proof.
intros source_mem target_ok priced src k.
destruct(Ykn1 input mem out events cap source_mem priced src)as(r&u0&E0&O&obs).
assert(Nt:r<>Some crepSem.TimeOut)by(intros ->;exact O).
pose proof(crepProps.evaluate_add_clock_eq _ _ _ _ pad(conj E0 Nt))as E.
set(u:=crepSem.set_clock(crepSem.clock u0+pad)u0)in*.
assert(ok:r<>Some crepSem.Error)by(intros ->;exact O).
set(s:=crepSem.set_clock k(YF9 input mem))in*.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],s)=(r,u))in E.
pose proof(crep_arithProof.simp_prog_correct _ _ _ _ E ok)as simp.
change(crepSem.evaluate(crepLang.Call None(strlit "main") [],YLm s)=(r,YLm u))in simp.
set(t:=set_clock k(metered_initial input mem base target_mem)).
assert(R:rels(YLm s)t YalJ LN).
{ split; [repeat split;reflexivity|]. split; [exact target_ok|]. split; [intros ad v bad;discriminate|].
split.
- change(crep_to_loopProof.code_rel YalJ(billed(FMAP_MAP2(fun '(name,(ns,p))=>(ns,crep_arith.simp_prog p)) (crepSem.code(YF9 input mem)))) (fromAList YlXQ)).
rewrite YalH,simplified_billed;exact Ymts.
- split; [intros x y z m[bad _];discriminate|]. split; [intros x y bad;discriminate|].
split; [intros x bad;contradiction|intros x y bad;discriminate]. }
destruct(crep_steps_sound _ _ r _ t _ _ simp ok R)as(ck&final&B&run&S&rest).
cbn[compile compile_exps]in run. match type of run with context[gen_temps ?x ?y] =>change(gen_temps x y)with(@nil N)in run end.
cbn[MAP2 app nested_seq]in run;rewrite evaluate_Seq_Skip,YalK in run.
assert(Z:pad<=clock final).
{ rewrite<-(proj1(proj2(proj2 S)));change(pad<=crepSem.clock u0+pad);lia. }
assert(NT:nc_res r<>Some loopSem.TimeOut)by(clear - Nt;destruct r as[[]|];first[discriminate|exfalso;apply Nt;reflexivity]).
pose proof(Qeym.YmzO _ _ _ _ pad(conj run NT)Z)as Short.
exists ck,(nc_res r),(set_clock(clock final-pad)final);split; [exact B|]. split.
{ assert(reset:forall(z:loopSem.state 64 HostMemory)j m n,set_clock(clock(set_clock(clock(set_clock j z)+m)(set_clock j z))-n) (set_clock(clock(set_clock j z)+m)(set_clock j z))=set_clock(j+m-n)z)by reflexivity.
unfold t in Short;rewrite reset in Short.
replace(k+ck-pad)with(SUC cap+ck)in Short by(unfold k;lia);exact Short. }
split; [destruct r as[[]|];exact O|].
rewrite obs. apply f_equal. apply S.
Qed.
End Qeyn.
Module Qeyo.
Import Base Classical.
Import arithmetic.
Import list rich_list.
Import extra list_to_set.
Import option pair.
Import combin.
Import words alignment byte bitstring.
Import pred_set.
Import finite_map alist sptree.
Import llist.
Import lprefix_lub.
Import mlstring.
Import misc.
Import ffi.
Import asm.
Import wordLang(word_loc(..)).
Import pan_common crepLang loopLang crep_to_loop.
Import pan_commonProps loopSem loopProps.
Open Scope N_scope.
Import crep_to_loopProof.
Import string.
Import crep_arith.
Import crep_arithProof pan_to_wordProof.
Import riscv_target.
Import SourceSemantics SourceDeclarations.
Import HostMemory.
Import FrontendCrep FrontendLoops.
Open Scope hol_string_scope.
Import Qdo5 Qewv.
Import Challenge NatE SubmissionModel Observations.
Import GasLimit.
Import QmN Qa4n QewF.
Definition local_runs cap:=forall input,declaredGasLimit input<=200000000 ->forall out events,sourceBehaviour input=Terminate out events ->coveredOutcome out ->exists q v,crepSem.evaluate(crepLang.Call None(strlit "main") [],crepSem.set_clock(SUC cap) (Ymwe input Y7V))=(q,v) /\ q<>Some crepSem.Error/\ q<>Some crepSem.TimeOut.
Import Qa4n QewF Qeyn.
Definition tight cap large:=SUC cap+5*SUC large.
Lemma charged_inputs cap large:cap<=large ->covered_clock cap ->local_runs large ->YlYO(tight cap large).
Proof.
intros Small P R input gas out events src ok target_mem T base.
pose proof(P input gas out events src ok)as price.
destruct(R input gas out events src ok)as(q&v&E&O&Nt).
pose proof(Ymwk _ _ _ _ _ E O Nt)as grade.
destruct(YmzP input Y7V target_mem out events cap(large-cap)base Yam3 T price src)as(extra&r&u&bound&run&outcome&trace).
cbn zeta in bound.
replace(SUC cap+(large-cap))with(SUC large)in bound by lia.
unfold tight. exists(SUC cap+extra),r,u. split; [clear -bound grade;cbn zeta in*;lia|auto].
Qed.
End Qeyo.
Module Qeyp.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import QmN Qfl QdOj QdSP QdQm QdSc QdSd QdT4 QdTR QFv Qjq FrameIterationWork QJ Qcn QcR Qej.
Open Scope N_scope.
Import QtQ QdW0 QdWf QdWg QdPc QdJu QdWk.
Import QdXI QdXc QdXg QdXq QdXr QdXN QdXO.
Section StorageScans.
Hypothesis Ready:Qdf4.YlNF.
Import Qdo5 Qdo4 Qdo9 QdoA QdoB QdxQ Qdqw Qcg Qff QdjX QetC Qeu6 Qeu8 Qb8 QkT.
Import Ast.
Import QT.
Definition YmzQ:N:=511000000000.
Hypothesis Ordinary:Qevd.Ymtf.
Lemma ExitFrames:Qeu6.frame_input.
Proof.
exact(QenY.joint_frames_hold QdyX.first_heads_database(Ykrv Yl9Z Yl16)sharp_blob_price).
Qed.
Lemma LiveFrames:Qevd.frame_input.
Proof. exact(Qeve.Ymtg(Ykrv Yl9Z Yl16)sharp_blob_price). Qed.
Definition YmzR:=Qevi.Ymtk.
Lemma SystemFrames:YjL YFC YE1 ->YK2 ->Yyx 485000000000(Yh guestFn_run_frames)YmzR.
Proof. exact(Qevi.Ymtl QdyX.first_heads_database). Qed.
Definition priced_rows:=Eval vm_compute in match Qeuh.Ymsh YmzR with Some l=>l|None=>nil end.
Lemma YmzS:Qeuh.Ymsh YmzR=Some priced_rows.
Proof. vm_cast_no_check(eq_refl(Some priced_rows)). Qed.
Definition fixed_cost:=Eval vm_compute in match Qeuh.Ymsj priced_rows with Some n=>n|None=>0 end.
Lemma YmzT:QdPb.YZ6(Qeuh.Ymsj priced_rows)fixed_cost=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition YmzU:=Eval vm_compute in Qeuh.system_flat fixed_cost.
Definition YmzV:=Eval vm_compute in match Qevn.Ymtn YmzU with Some k=>k|None=>0 end.
Definition YmzW:=Eval vm_compute in match QdJu.YkYp YmzV with Some k=>k|None=>0 end.
Print YmzV.
Print YmzW.
Lemma check_ok:Qevn.Ymtn YmzU=Some YmzV.
Proof. vm_compute;reflexivity. Qed.
Lemma tail_ok:QdJu.YkYp YmzV=Some YmzW.
Proof. vm_compute;reflexivity. Qed.
Definition request_fee:=200+QdWe.receipt_extra+YmzW.
Lemma YmzX:Yyx YmzQ Yww YmzU.
Proof.
refine(Qeuh.system_paid YmzR priced_rows YmzS SystemFrames fixed_cost YmzT YmzQ _(Ykrv Yl9Z Yl16)sharp_blob_price YlAa).
vm_compute;discriminate.
Qed.
Lemma YmzY:Yyx YmzQ request_program request_fee.
Proof.
refine(Ya8 _ _ _(Yab _ _(Yab _ _ QdJ6.covered_table Qevn.Ymtm) (Yab _ _ YmzX QdWf.Yl9W))).
intros input ctxt s0 k((Env&Recent) &Sys&Scan).
exact(QdWg.requests_paid YmzQ _ _ Env YmzV YmzW Scan(Qevn.checked_paid YmzQ _ _ Recent YmzU YmzV Sys check_ok)tail_ok).
Qed.
Definition YmzZ:=replaced(replaced YlAR SystemCall(YmzU+YmzQ*251658241))Requests(request_fee+YmzQ*251658241).
Lemma Ymza:YMp YmzZ.
Proof.
refine(YEK _ _ _ _(QdXr.YlAb _ _ YmzY)).
exact(YEK _ _ _ YlAS(QdXr.YlAc _ _ YmzX)).
Qed.
Import Qevp Qevo.
Definition Ymzb:=replaced YmzZ Withdrawals Qevo.withdrawal_cost.
Lemma Ymzc:YMp Ymzb.
Proof. refine(YEK _ _ _ _(Qevp.withdrawal_phase Ycn Yei)). exact Ymza. Qed.
Import Qevs.
Definition union_phases:=replaced(replaced Ymzb StateRoot Qevs.Ymto)AccessList QdVz.Yl7f.
Lemma union_phases_ok:YMp union_phases.
Proof. exact(YEK _ _ _(YEK _ _ _ Ymzc Qevs.Ymtq)QdVz.Yl7g). Qed.
Import Qew1.
Definition Ymzd:=replaced union_phases Merkle thin_merkle.
Lemma Ymze:YMp Ymzd.
Proof. exact(YEK _ _ _ union_phases_ok Qew1.thin_merkle_phase). Qed.
Import QdsZ.
Definition Ymzf:=replaced Ymzd Attempt(fast_attempt_rest+QewK.length_price).
Lemma Ymzg:YMp Ymzf.
Proof. exact(YEK _ _ _ Ymze(YleG _ QewK.Ymuz)). Qed.
Import Qdo8.
Definition Ymzh:=replaced Ymzf Init Qewc.capped_state_init.
Lemma init_ok:YMp Ymzh.
Proof. exact(YEK _ _ _ Ymzg Qewc.init_capped). Qed.
Definition Ymzi:=replaced Ymzh Main(QewP.short_price+QewO.main_tail_fixed).
Lemma Ymzj:YMp Ymzi.
Proof. exact(YEK _ _ _ init_ok(proj2 QewP.startup_phases)). Qed.
Definition Ymzk:=replaced(replaced Ymzi Oversized Qewd.YmwO)Block Qdo8.log_block_price.
Lemma Ymzl:YMp Ymzk.
Proof. exact(YEK _ _ _(YEK _ _ _ Ymzj Qewd.YmwR)Qdo8.log_block_closed). Qed.
Import Qeww QexC QexD Qa4n Qdsn QexE.
Definition Ymzm:=replaced(replaced Ymzk Header QexE.Ymwx)PayloadTrie Qdsn.Ylf6.
Lemma Ymzn:YMp Ymzm.
Proof. exact(YEK _ _ _(YEK _ _ _ Ymzl QexE.Ymwz)Qdsn.Ylf8). Qed.
Definition live_loop:=Eval vm_compute in(4+calm_price both_iteration_flat Qevd.row_fee).
Definition pooled:=QdxP.pool(QdxQ.last Ymzm)QdwY.withdrawal_cost(Y4Y Ymzm)YmzU live_loop request_fee 15%nat YaM.
Definition allowance:=Eval vm_compute in match pooled with Some n=>n|None=>0 end.
Print allowance.
Lemma Ymzo:QdxP.pool(QdxQ.last Ymzm)QdwY.withdrawal_cost(Y4Y Ymzm)YmzU live_loop request_fee 15%nat YaM=Some allowance.
Proof. vm_cast_no_check(eq_refl(Some allowance)). Qed.
Definition spent:=Eval vm_compute in allowance+YmzQ*234880305.
Lemma small_ok:allowance+YmzQ*234880305<=spent.
Proof. apply N.leb_le;vm_cast_no_check(eq_refl true). Qed.
Definition Ymzp:=Eval vm_compute in match pre_quote spent with Some n=>n|None=>0 end.
Print Ymzp.
Lemma Ymzq:region_quote(from_beacon spent)silent Qdo8.block_known QbY.Yjs=Some Ymzp.
Proof. vm_cast_no_check(eq_refl(Some Ymzp)). Qed.
Lemma offset_ok:1000<=spent.
Proof. apply N.leb_le;vm_cast_no_check(eq_refl true). Qed.
Theorem Ymzr:YlYR Ymzm Ymzp.
Proof.
apply QdxQ.Ylm9.
refine(QdxQ.Ylm7 Ready Ymzm 234880305 YmzQ YmzU live_loop request_fee allowance spent Ymzp QdtH.Ylfu ltac:(vm_compute;discriminate)YmzX(Qeu8.priced_live_loop both_rate both_iteration_flat Qevd.row_fee(Qeu6.warm_tx_paid ExitFrames(Ykrv Yl9Z Yl16)sharp_blob_price)(Qevd.warm_tx_paid Ordinary LiveFrames(Ykrv Yl9Z Yl16)sharp_blob_price))YmzY Ymzo small_ok offset_ok Ymzq).
Qed.
Import QdvE.
Import Qexu.
Import ListNotations.
Definition cut_price cap:=allowance+YmzQ*cap.
Definition cuts:=Eval vm_compute in List.map(fun c:N=>(c,match pre_quote(cut_price c)with Some n=>n|None=>0 end)) [100000000;207904244;229485093;233801263;234664497;234837144;234871673;234878579;234879960;234880236;234880292;234880303].
Print cuts.
Definition Ymzs(x:option N) (v:N):bool:=match x with Some n=>N.eqb n v|None=>false end.
Definition Ymzt(row:N*N):bool:=let amount:=cut_price(fst row)in andb(N.leb 1000 amount) (Ymzs(pre_quote amount) (snd row)).
Lemma Ymzu:List.forallb Ymzt cuts=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma Ymzv(v:N) (x:option N) (price:N):andb(N.leb 1000 v) (match x with Some n=>N.eqb n price|None=>false end)=true ->1000<=v/\ x=Some price.
Proof. destruct x as[n|];rewrite Bool.andb_true_iff,N.leb_le;intros[A B];[apply N.eqb_eq in B;subst;auto|discriminate]. Qed.
Local Opaque region_quote.
Lemma Ymzw:List.Forall(fun row=>Ylis Ymzm(fst row)(snd row))cuts.
Proof.
apply List.Forall_forall;intros[cap small]InCut.
pose proof Ymzu as Valid. rewrite List.forallb_forall in Valid.
specialize(Valid _ InCut).
destruct(Ymzv(cut_price cap) (pre_quote(cut_price cap))small Valid)as(Gap&Eq).
unfold pre_quote,cut_price in Eq;unfold cut_price in Gap.
change(Ylis Ymzm cap small).
apply QdxQ.Ylm8.
refine(QdxQ.Ylm7 Ready Ymzm cap YmzQ YmzU live_loop request_fee allowance(allowance+YmzQ*cap)small QdtH.Ylfu ltac:(vm_compute;discriminate)YmzX(Qeu8.priced_live_loop both_rate both_iteration_flat Qevd.row_fee(Qeu6.warm_tx_paid ExitFrames(Ykrv Yl9Z Yl16)sharp_blob_price)(Qevd.warm_tx_paid Ordinary LiveFrames(Ykrv Yl9Z Yl16)sharp_blob_price))YmzY Ymzo(N.le_refl _)Gap Eq).
Qed.
Lemma Ymzx n:Qeyl.budget_ticks n<=QexC.budget_ticks n.
Proof. unfold Qeyl.budget_ticks,QexC.budget_ticks;lia. Qed.
Definition union_quote:=Qdo4.word_quote(Qeyo.tight(Qeyl.budget_ticks(Qexu.YmzL Ymzm cuts Ymzp))(QexC.budget_ticks(Qexu.YmzL Ymzm cuts Ymzp))).
Definition lowered_bound:=Eval vm_compute in union_quote.
Example lowered_checked:union_quote=lowered_bound.
Proof. vm_cast_no_check(eq_refl lowered_bound). Qed.
Theorem lowered_literal_certificate:Certificate(YYf baselineSubmission lowered_bound)(finite lowered_bound).
Proof. rewrite<-lowered_checked;apply Qdo4.YlYM,Qdo5.clock_word_inputs,Qeyo.charged_inputs.
- apply Ymzx.
- intros input gas out events src ok.
apply Qeyl.work_clock;intros c st k r t n D I E O W.
exact(Qexu.YmzM _ _ _ Ymzn Ymzw Ymzr input gas out events src ok c st k r t n D I E O W).
- intros input gas out events src ok.
pose proof(QexC.Ymwn input out events _ src(Qexu.YmzM _ _ _ Ymzn Ymzw Ymzr input gas out events src ok))as Run.
destruct(Ymwq input Y7V out events _ Yam3 Run)as(r&u&E&O&_).
exists r,u;split;[exact E|split;intros ->;exact O].
Qed.
Print lowered_bound.
Eval vm_compute in Qexu.YmzL Ymzm cuts Ymzp.
Print both_iteration_flat.
Print YmzQ.
End StorageScans.
Check lowered_literal_certificate.
End Qeyp.
Module IRCedarSpineLiteral.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import Ast.
Import QmN Qcl Qcn Qeyp QT Qsp QrL QFv QdWk QdSP QdQm.
Open Scope N_scope.
Lemma late:Qdf4.YlNF.
Proof.
refine(Ya8 _ _ _ QdcW.YlKO).
intros input ctxt s0 k H _ en u Re At;exact(H en u Re At).
Qed.
Lemma Ymzy:Qevd.Ymtf.
Proof.
exact(Qev1.completed_delegation_price(YkhS(Ykgz(Yh guestFn_set_delegation)_ _(Ykrv Yl9Z Yl16))sharp_blob_price)).
Qed.
Definition Ymzz:N:=2486999196676743655586.
Theorem phase_literal_certificate:Certificate(YYf baselineSubmission Ymzz) (finite Ymzz).
Proof. exact(lowered_literal_certificate late Ymzy). Qed.
End IRCedarSpineLiteral.
