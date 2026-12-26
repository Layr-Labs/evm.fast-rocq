From Candidate Require Import ProofBatch0000 ProofBatch0014 ProofBatch0023 ProofBatch0015 ProofBatch0034 ProofBatch0001 ProofBatch0042 ProofBatch0045 ProofBatch0024 ProofBatch0052 ProofBatch0016 ProofBatch0053 ProofBatch0046 ProofBatch0069 ProofBatch0073 ProofBatch0009 ProofBatch0013 ProofBatch0004 ProofBatch0047 ProofBatch0018 ProofBatch0030 ProofBatch0005 ProofBatch0068 ProofBatch0054 ProofBatch0043 ProofBatch0026 ProofBatch0022 ProofBatch0036 ProofBatch0056 ProofBatch0012 ProofBatch0049 ProofBatch0038 ProofBatch0033 ProofBatch0006 ProofBatch0037 ProofBatch0035 ProofBatch0039 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0021 ProofBatch0051 ProofBatch0044 ProofBatch0055 ProofBatch0048 ProofBatch0027 ProofBatch0061 ProofBatch0062 ProofBatch0058 ProofBatch0070 ProofBatch0063 ProofBatch0057 ProofBatch0025 ProofBatch0003 ProofBatch0007 ProofBatch0019 ProofBatch0074 ProofBatch0059 ProofBatch0064 ProofBatch0071 ProofBatch0066 ProofBatch0008 ProofBatch0011 ProofBatch0041 ProofBatch0028 ProofBatch0010 ProofBatch0031 ProofBatch0032 ProofBatch0067 ProofBatch0060 ProofBatch0072 ProofBatch0065.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.

Module Qz1800.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Import Qz3ce Qza0 Qz150c Qz1754 Qz1488.
Import Qz157b Qz1755 Qzd83 Qzd7f Qzd77 Qz1564 Qz1d1 Qz250 Qz1db Qzdaa Qz822 Qzb0 Qz24f Qz1d5 Qz348 Qz2c1 Qza14 Qz7b0.
Import Qz1756 Qz2e3 Qz24e Qz7ce.
Import extra.
Import Qza1 Qz483 Qz487 Qz488.
Import Qz137 Qz8e.
Import Qz489.
Import Qz1757 Qz1758.
Import Qze8c.
Import Qzdfe Qzd80.
Import Qz9f4.
Import Qz197.
Import Qz2c4 Qz34d.
Import Qza01.
Import Qza2a.
Import Qzb48 Qz96 Qzb49 Qzb33.
Import Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz34b Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz11 Qzc4.
Import Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz30f Qz306.
Import Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import lemmas.
Import Qz9fb Qz45e Qz9fa.
Import Qza02 Qz9f9 Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4.
Import Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7.
Import Qzbe6 Qzbe9.
Import Qzc82 Qzc8b Qzc8c.
Import Qzaf Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz50a.
Import Qzce5.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfa.
Import Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd Qza0c.
Import Qz80c Qza11 Qz80b Qz819.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd8a Qz84b.
Import Qzd97.
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a.
Import Qze76 Qzafb Qzd0e Qz9cc.
Import Qze77 Qze7a Qzdfc Qze7b.
Import Qze7c Qze7d Qze7e Qze80 Qze81 Qze85 Qz350.
Import Qzdde Qzde0 Qze86 Qze89 Qze8a Qzd9b Qz349.
Import Qze9f Qzea2 Qz34c Qz9f5 Qz9f6 Qzddf.
Import Qzea3 Qzea4 Qzde7 Qze8f Qz3ba Qzde9 Qz79a Qz36b.
Import Qze92.
Import Qzece Qze9e Qzed0 Qz4f8 Qz876 Qze13.
Import Qzed1 Qzed2 Qz3bb Qze0d Qz258 Qzd9f.
Import Qzedb.
Import Qz1160 Qz175b Qz11ad Qzfc5.
Import Qz115f Qz115c Qz115d Qzef0 Qz873 Qz788.
Import Qz175a.
Import Qz15a0.
Import Qzedc.
Import Qz175c.
Import Qz1230 Qzf0e.
Import Qz175d Qz11be.
Import Qz175e.
Import Qz136 Qz324.
Import Qze8d.

Import Qzdea Qze94.

Import Qzede Qzedf Qzedd Qz312 Qzb05 Qzda3 Qzee6.
Import Qzf1e.
Import Qzf55 Qz175f Qzf15 Qz2d0 Qz377.
Import Qz1760 Qz11c1.
Import Qz1761 Qzfc2.
Import Qz1762.
Import option.
Import Qz6f Qzeb Qzec Qz27c.
Import Qz3c6 Qz255 Qz256.
Import Qz1579 Qzd8c Qzd7d Qz1585 Qz156e Qz4b2 Qzc41 Qz1567.
Import Qz1583.
Import Qz1777 Qz1779 Qz1789.
Import Qz178a Qzd7c Qz19f.
Import Qz178b.
Import Qz1029 Qz9d Qz340 Qzd9e Qz12e4 Qz9c.
Import asm.
Import list.
Import alist.
Import Qzc46 Qz125c Qz12dc Qz376 Qzee5 Qz2e8 Qzda1 Qz362 Qz374 Qz361 Qzf7b Qz27d.
Import Qz1790 Qza0f.
Import Qze32 Qze6a Qze6d Qz1607 Qz17d9 Qz17da.
Import Qz17db Qz17dc Qz17e0.

Import Qz17e1.
Import Qz1153.
Import Qz5e2 Qz9d6.
Import Qz1154.
Import Qz114c.
Import Qz310 Qz33e.
Import Qz33f.
Import Qz341 Qz2e4.
Import Qz34f.
Import Qz352 Qzb4 Qz353 Qzd7 Qz355 Qz4b0 Qzd5 Qz2e2.
Import Qz4b1 Qzd9 Qz1d9 Qz128.
Import Qzc0 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b8.
Import Qz4c7.
Import Qzb15.
Import Qzb16 Qz820 Qz7da.
Import Qzb17.

Import Qz13c7 Qz87e Qz87a.
Import Qz17e2.

Import Qz8a Qzb1 Qz99 Qzbf Qz2c0 Qzd6.
Import Qz344.
Import Qz345 Qz25e.
Import Qz346.
Import Qz347 Qza2.
Import Qz311 Qz112.
Import Qz34a Qz171.
Import Qz86e.
Import Qz5dd Qz9ea Qz9eb Qz373 Qz4ae Qz86f Qz375.
Import Qz2d2.
Import Qz769 Qzddd Qzda6.
Import Qze0b.
Import Qz191.
Import Qz209 Qz2d3.
Import Qzf66 Qzea0.

Import Qz1da.
Import Qz17e3.
Import Qzd9c.
Import Qza8 Qzf9.
Import Qz1eb Qzfc Qz116.
Import Qz4b7.
Import Qz9cf Qz9d1.
Import Qz9dc Qz9e3 Qz5dc.
Import Qze8b Qz9d7 Qzde5 Qzde6.
Import Qzb12 Qz9e7.
Import Qzde4.
Import Qzf1f Qz9e9.

Import Qzcfc.
Import Qza03 Qzcf4.
Import Qzafd Qzd03.
Import Qz9e8.
Import Qzd07 Qzd04.
Import Qz17e4 Qzd19 Qzd20 Qz17e5 Qz17e6 Qz17e7 Qzd13.
Import Qzcbc Qz7a6.
Import Qzcff Qzcfe Qz5d1 Qzcac.
Import Qzd01 Qz9f8 Qz8a5 Qzaff.
Import Qzd1b.
Import Qz17e8.
Import Qz17e9.
Import Qzea1.
Import Qz50d Qz22 Qzd2.
Import Qz86b Qz86d Qz86c.
Import Qz7d6 Qz5ed Qz7d9.
Import Qz5ec.
Import ffi.
Import Qz33b.
Import Qzd9d Qze87.
Import Qze88.
Import Qz89f Qz9ad Qz9ae.
Import Qz818.
Import Qzaf9.
Import Qzafa.
Import Qzafc.
Import Qz9cd Qz989.
Import Qzb01 Qz9db.
Import Qzb13 Qzb14 Qz5f7.
Import Qz508 Qz641 Qzb00.
Import Qz795 Qz5ca.
Import Qzb1a.
Import Qzd05 Qzcf3.
Import Qze7f.
Import Qz8e7.
Import Qz381 Qzff Qz9a Qz382 Qzed.

Import Qz383 Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6.
Import Qz343.
Import Qz3de.
Import Qz3ab Qz3b2 Qzb2 Qzc.
Import Qz3df.
Import Qz3e0 Qz3e1.
Import Qz163 Qz76 Qz3e3 Qz3d6 Qz32d.
Import Qz3e4 Qzf0.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Import Qz3ef Qz3f0 Qz3aa.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz45d Qz428 Qz45c Qz45a.
Import Qz307 Qz308.
Import Qz463 Qz309 Qz30a.
Import Qz465 Qz464.
Import Qz30b Qz30d Qz30e.
Import Qz5ce Qz5da Qz5d8 Qz5cf Qz5cc.
Import Qz5ef.
Import Qz79e Qz7a0.

Import Qz506 Qz1ee Qz3d4.
Import Qz507 Qz1f2 Qzc1 Qzc8.
Import Qz1f0 Qz1f4 Qz3cd.
Import Qz50b Qz50c Qz423.
Import Qz50e.

Import Qzd14.
Import Qzcf7.
Import Qzd15.
Import Qz19b Qz7b2.
Import Qz7d8.

Import Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz1c0 Qz1b6.
Import Qz7f0 Qz7f2 Qz7f1.
Import Qz51e.
Import Qz5bf Qz55b.
Import Qz7f4 Qz7f5.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.
Import Qz7fc Qz7fb.
Import Qz7fd Qz802.
Import Qz803 Qz81b.
Import Qz81c Qz19a.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz9a4 Qz839.
Import Qz817 Qz81a.
Import Qz9a5.

Import Qz83c.


Import Qz9a7.
Import Qzd76.
Import Qz17eb Qz17ea.
Import Qzd7e.
Import Qzdfb Qzd22 Qzd2e Qzd2d.
Import Qzcf2 Qzcf5.
Import Qzcf6.

Import Qz17ec.
Import Qz17ed.

Import Qzd81 Qzf2c Qz9f1 Qz993.
Import Qzcaa.
Import Qz17ee.
Import Qz1448 Qz1458 Qz1457 Qz13fc.

Import Qz14d4 Qz14fe Qz14fd Qz14ff Qz150a Qz150b Qz1459 Qzc9d Qzca8 Qz7cd Qz957 Qzd16 Qza07 Qzd0b.
Import Qz1509 Qzd6e Qz1505.
Import Qz14bb.
Import Qz17ef.

Import Qz9b4.
Import Qz145a Qzf0f.
Import Qz17f1.
Import Qz5cd.

Import Qz305.
Import Qz313 Qz314.
Import Qz315.
Import Qz316.
Import Qz336 Qz337 Qz338.
Import Qz339.
Import Qz82.
Import Qz37e.
Import Qz37f Qz2d4.
Import Qz380 Qz471.
Import Qz33d.
Import Qz472 Qz18f Qz18e Qz1de.
Import Qz473 Qz475.
Import Qz476 Qz478 Qz477.
Import Qz207 Qz206 Qz37a.
Import Qz479 Qz47d.
Import Qz203 Qz481 Qz482 Qz47f Qz47c Qz200.

Import Qzfa Qz37d.
Import Qz484.
Import Qz485 Qz486.

Import Qz3d9 Qz3dd Qza2c Qz3d3 Qz2c6.
Import Qza2d Qza2e Qza31.
Import Qzd61 Qzb39 Qzd09 Qza08.
Import Qzd62 Qzd65 Qzd33 Qzd38 Qz9d2 Qzd1e Qzd08 Qzd68.
Import Qza0b.
Import Qz17ff Qz17f4 Qz17f5 Qz1758 Qz17fe Qz1029 Qz953 Qz7d2 Qz5d5 Qz5d6 Qz5d4 Qz7b4 Qz248 Qz24e Qzc0 Qz1df Qz9b Qzb0 Qz2e9 Qze82 Qz5dc Qz489 Qz78e Qz785.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Stores into fresh records of the ordinary prefix (te+off, m+off, al_addrs). A dataflow over the root activation
   tracks locals bound by te_new/msg_new/alloc, whose results are heap pointers at or above the entry heap pointer;
   callee activations never reach such a store, since the cut body calls no function that can. *)
Definition tracked_alloc f:=bool_decide(f=strlit "alloc") || bool_decide(f=strlit "te_new") || bool_decide(f=strlit "msg_new").
Definition fresh_names:=map strlit ["te";"m";"al_addrs"].
Definition fresh_target(a:exp 64):=match a with
|Op asm.Add[Var Local x;panLang.Const _]|Var Local x=>existsb(fun k=>bool_decide(x=k))fresh_names|_=>false end.
Definition fresh_mark(p:prog 64):=match p with panLang.Store a _=>fresh_target a|_=>false end.
Definition drop(y:varname)(env:list varname):=filter(neqv y)env.
Definition keep_in(p:prog 64)(env:list varname):=filter(fun k=>keeps_local k p)env.
Definition fresh_addr(env:list varname)(a:exp 64):=match a with
|Op asm.Add[Var Local x;panLang.Const c]=>existsb(fun k=>bool_decide(x=k))env && (w2n c<=?4096)
|Var Local x=>existsb(fun k=>bool_decide(x=k))env |_=>false end.
Lemma fresh_addr_inv env(a:exp 64):fresh_addr env a=true ->
(exists x,a=Var Local x /\List.In x env) \/(exists x w,a=Op asm.Add[Var Local x;panLang.Const w] /\List.In x env /\w2n w<=4096).
Proof.
unfold fresh_addr;intros H.
repeat match type of H with context[match ?x with _=>_ end]=>destruct x;try discriminate H end.
all:first[apply andb_true_iff in H as(H & Hc);apply N.leb_le in Hc;right|left].
all:apply existsb_exists in H as(k & In & E);apply bool_decide_spec in E;subst k.
all:first[do 2 eexists;split;[reflexivity|split;[exact In|exact Hc]]|eexists;split;[reflexivity|exact In]].
Qed.
Fixpoint fr(env:list varname)(p:prog 64):bool:=match p with
|Seq a b=>fr env a && fr(keep_in a env)b
|If _ a b=>fr env a && fr env b
|While _ b=>fr(keep_in b env)b
|Dec y _ _ b=>fr(drop y env)b
|DecCall y _ f _ b=>fr(if tracked_alloc f then y::drop y env else drop y env)b
|panLang.Call o _ _=>match o with Some(_,Some(_,(key,h)))=>fr(drop key env)h|_=>true end
|panLang.Store a _=>negb(fresh_target a) || fresh_addr env a
|_=>true end.
Definition fresh_ok {F} low(env:list varname)(s:state 64 F):=
forall x,List.In x env ->exists p,FLOOKUP(locals s)x=Some(ValWord p) /\low<=w2n p<=w2n heap_limit.
Lemma fresh_ok_keep {F}(s u:state 64 F)low env pr:fresh_ok low env s ->
(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->fresh_ok low(filter pr env)u.
Proof. intros O K x I;apply filter_In in I as(I & Px);rewrite(K x Px);exact(O x I). Qed.
Lemma filter_idem {A}(pr:A->bool)l:filter pr(filter pr l)=filter pr l.
Proof. induction l as[|x l IH];cbn;[reflexivity|];destruct(pr x)eqn:P;cbn;[rewrite P,IH|];reflexivity||exact IH. Qed.

(* The value returned by a tracked allocator is the caller's heap pointer. *)
Lemma tracked_return {F}(s u:state 64 F)f args body ls rt val hp:code s=guest_table ->tracked_alloc f=true ->
entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->
heap_ptr_at s hp ->val=ValWord hp.
Proof.
intros C Tf Enter Run H;pose proof Enter as(vs & _ & L & _).
assert(Hs:heap_ptr_at(set_locals ls(dec_clock s))hp)by exact H.
unfold tracked_alloc in Tf;repeat rewrite Bool.orb_true_iff in Tf;rewrite !bool_decide_spec in Tf.
destruct Tf as[[->| ->]| ->].
- pose proof L as L';rewrite C in L'.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L')as(nv & _ & Ln & ->).
destruct(heap_alloc_return(set_locals ls(dec_clock s))u nv val C ltac:(unfold has_word;exact Ln)Run)
as(p & P & _ & _ & -> & _).
unfold heap_ptr_at in Hs;rewrite Hs in P;injection P as ->;reflexivity.
- assert(Fn:FLOOKUP guest_table(strlit "te_new")=Some([],(function_body guestFn_te_new,One)))by(vm_compute;reflexivity).
rewrite(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)in Run.
destruct(new_environment_heap_prefix(set_locals ls(dec_clock s))u val C Run)as(p & P & -> & _).
unfold heap_ptr_at in P,Hs;rewrite Hs in P;injection P as ->;reflexivity.
- assert(Fn:FLOOKUP guest_table(strlit "msg_new")=Some([],(function_body guestFn_msg_new,One)))by(vm_compute;reflexivity).
rewrite(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)in Run.
destruct(new_message_heap_prefix(set_locals ls(dec_clock s))u val C Run)as(p & P & -> & _).
unfold heap_ptr_at in P,Hs;rewrite Hs in P;injection P as ->;reflexivity.
Qed.

Section Tracker.
Context {F:Type}(b:prog 64)(e:state 64 F)(low:N).
Hypothesis C:code e=guest_table.
Hypothesis HA:forall y sh f args tl(s:state 64 F),lreach b e(DecCall y sh f args tl)s ->tracked_alloc f=true ->
exists hp,heap_ptr_at s hp /\low<=w2n hp<=w2n heap_limit.
Lemma fresh_step env p(s:state 64 F)q u:lreach b e p s ->fr env p=true ->fresh_ok low env s ->lchild p s q u ->
exists env',fr env' q=true /\fresh_ok low env' u.
Proof.
intros At A O L;pose proof(lreach_code b e p s C At)as Cs.
destruct L;cbn[fr]in A;repeat rewrite andb_true_iff in A.
- exists(drop x env);split;[exact A|apply(fresh_ok_keep s _ low env _ O);intros k K;apply set_var_key;exact(neqv_true x k K)].
- exists env;split;[tauto|exact O].
- exists(keep_in p env);split;[tauto|apply(fresh_ok_keep s u low env _ O)].
intros k K;exact(keeps_local_sound k(p,s)K None u H(or_introl eq_refl)).
- exists env;split;[destruct(negb _);tauto|exact O].
- exists(keep_in p env);split;[exact A|apply(fresh_ok_keep s _ low env _ O);intros k K;reflexivity].
- exists(keep_in p env);split;[cbn[fr];unfold keep_in;rewrite filter_idem;exact A|].
apply(fresh_ok_keep s u low env _ O);intros k K.
rewrite(keeps_local_sound k(p,dec_clock s)K r u H2 ltac:(destruct H3 as[-> | ->];[left|right;right];reflexivity));reflexivity.
- exists(drop key env);split;[exact A|apply(fresh_ok_keep s _ low env _ O)].
intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
- exists(if tracked_alloc f then key::drop key env else drop key env);split;[exact A|].
assert(Keep:fresh_ok low(drop key env)(set_var key val(set_locals(locals s)u))).
{ apply(fresh_ok_keep s _ low env _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
destruct(tracked_alloc f)eqn:Tf;[|exact Keep].
destruct(HA key sh f args q s At Tf)as(hp & Hp & Span).
rewrite(tracked_return s u f args body ls rt val hp Cs Tf H H0 Hp)in *.
intros x[<-|I];[|exact(Keep x I)].
exists hp;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|exact Span].
Qed.
Theorem fresh_sound env q(u:state 64 F):fr env b=true ->fresh_ok low env e ->lreach b e q u ->
exists env',fr env' q=true /\fresh_ok low env' u.
Proof.
intros A O R;induction R as[|p s q u R IH L];[exists env;split;assumption|].
destruct IH as(env' & A' & O');exact(fresh_step env' p s q u R A' O' L).
Qed.
End Tracker.

Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Local Abbreviation sites:=(spine_sites prefix_leaf process_message_binding body).

(* Functions that may (transitively) reach a fresh-target store: none of them is called from the cut body. *)
Fixpoint has_mark(p:prog 64):bool:=fresh_mark p || match p with
|Seq a b|If _ a b=>has_mark a || has_mark b
|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>has_mark b
|panLang.Call(Some(_,Some(_,(_,b)))) _ _=>has_mark b |_=>false end.
Fixpoint callees(p:prog 64):list funname:=match p with
|Seq a b|If _ a b=>callees a++callees b
|While _ b|Dec _ _ _ b=>callees b
|DecCall _ _ f _ b=>f::callees b
|panLang.Call o f _=>f::match o with Some(_,Some(_,(_,h)))=>callees h|_=>[] end
|_=>[] end.
Definition memb(f:funname)(l:list funname):=existsb(fun k=>bool_decide(f=k))l.
Definition grow(bad:list funname):=map fst(filter(fun d=>memb(fst d)bad || existsb(fun g=>memb g bad)(callees(fst(snd(snd d)))))(functions guestAst)).
Fixpoint iter(k:nat)(l:list funname):=match k with O=>l|S k=>iter k(grow l) end.
Definition marked_callers:=Eval vm_compute in iter 40(map fst(filter(fun d=>has_mark(fst(snd(snd d))))(functions guestAst))).
Definition clean f:=negb(memb f marked_callers).
Definition no_mark(p:prog 64):=false.
Example clean_fresh:forallb(excluded_entry fresh_mark clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example clean_calls:forallb(excluded_entry no_mark clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example clean_root:excludes_site no_mark clean body=true.
Proof. vm_compute;reflexivity. Qed.
Definition tracked_observer(p:prog 64):=match p with DecCall _ _ f _ _=>tracked_alloc f|_=>false end.
Example tracked_observer_checked:forallb(excluded_entry tracked_observer Qz5d5.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example body_floor_checked:output_tail_floor_check body=true.
Proof. vm_compute;reflexivity. Qed.
Example body_fresh_checked:fr [] body=true.
Proof. vm_compute;reflexivity. Qed.

Section Stores.
Context {F:Type}(m:state 64 F)(h0:word 64).
Hypothesis Cm:code m=guest_table.
Hypothesis H0:heap_ptr_at m h0.
Hypothesis L0:w2n h0<=w2n heap_limit.

Lemma fresh_store_in_root a v u:reached body m(panLang.Store a v)u ->fresh_target a=true ->lreach body m(panLang.Store a v)u.
Proof.
intros R Ft;destruct(activation_split _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Cm;induction Rp;[exact clean_root|].
exact(exclusion_step no_mark clean clean_calls _ _ _ _(path_code _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst [[tag [k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(path_code _ _ Cm _ _ Rp)as Cs.
pose proof(excluded_body fresh_mark clean clean_fresh s f args b ls rt Cs Enter Cl)as Eb.
pose proof(excluded_reach fresh_mark clean clean_fresh b(set_locals ls(dec_clock s))_ _ Cs Eb(lreach_reached _ _ _ _ Lb))as Mk.
cbn[fresh_mark]in Mk;congruence.
Qed.

Lemma fresh_store_base a v u:reached body m(panLang.Store a v)u ->fresh_target a=true ->
exists dst,eval u a=Some(ValWord dst) /\w2n h0<=w2n dst.
Proof.
intros R Ft;pose proof(fresh_store_in_root a v u R Ft)as Lr.
assert(HA:forall y sh f args tl(s:state 64 F),lreach body m(DecCall y sh f args tl)s ->tracked_alloc f=true ->
exists hp,heap_ptr_at s hp /\w2n h0<=w2n hp<=w2n heap_limit).
{ intros y sh f args tl s Ls Tf.
destruct(observed_output_floor tracked_observer body m s(DecCall y sh f args tl)(w2n h0)tracked_observer_checked Cm
body_floor_checked ltac:(exists h0;split;[exact H0|split;[lia|exact L0]])(lreach_reached _ _ _ _ Ls)Tf)as(hp & Hp & Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(fresh_sound body m(w2n h0)Cm HA [] _ u body_fresh_checked(fun x I=>match I with end)Lr)as(env & Fq & Ok).
cbn[fr]in Fq;rewrite Ft in Fq;cbn[negb orb]in Fq.
destruct(fresh_addr_inv env a Fq)as[(x & -> & In)|(x & w & -> & In & Fc)].
- destruct(Ok _ In)as(p & Lp & Span);exists p;split;[cbn[eval];exact Lp|lia].
- destruct(Ok _ In)as(p & Lp & Lo & Hi).
assert(Off:fixed_offset x(Op asm.Add[Var Local x;panLang.Const w])=Some(w2n w))
by(cbn[fixed_offset];destruct(decide(x=x))as[_|N];[reflexivity|contradiction N;reflexivity]).
exists(p+n2w(w2n w))%w;split;[exact(fixed_address x _ _ u p Off Lp)|].
rewrite frame_slot_offset;[lia|change(w2n heap_limit)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia].
Qed.

Local Abbreviation P:=(fun bo arr pl rows n bs cells=>frozen bo arr pl rows n bs cells m h0).
Lemma frozen_fresh_store bo arr pl rows n bs cells a v:
mapped m ->transaction_request_invariant bo arr pl rows n bs cells m ->
fresh_target a=true ->preserves_phrase body m(frozen bo arr pl rows n bs cells m h0)(panLang.Store a v).
Proof.
intros Mm Im Ft u r t At Pu Run _.
pose proof(path_mapped _ _ _ _ Mm At)as Mu.
pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(fresh_store_base a v u At Ft)as(dst & A & Lo).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u v)as[val|];[|injection Run as _ <-;exact Pu].
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection Run as _ <-;[|exact Pu].
apply frozen_of_core;apply(frozen_step_low bo arr pl rows n bs cells m h0 Im H0 u _ Cu);[exact Mu|exact Bu|reflexivity|].
intros a0 Low;exact(stores_above _ _ _ _ _ Lo W a0 Low).
Qed.
End Stores.

(* ordinary_request_prefix with the fresh-record stores also discharged. *)
End Qz1800.

Module Qz1801.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qzdc7 Qz5ca.
Import Qzdc9 Qzdcb Qzdc8 Qzdcc Qz817 Qz80b Qz80c Qz5c9.
Import Qzdcd Qz3c6 Qzdd4 Qzdd1 Qz531.
Import Qz2ef Qz1da Qz11.
Definition destination_key:=panLang.Load One(message_slot 32).











Local Opaque destination_key.
End Qz1801.

Module Qz1802.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qzdc7 Qz5ca.
Import Qzdc9 Qzdcb Qzdc8 Qzdcc Qz817 Qz80b Qz80c Qz5c9.
Import Qzdcd Qz3c6 Qzdd4 Qzdd1 Qz531.
Import Qz2ef Qz1da Qz11.
Import Qz22 Qz1df Qz2c0 Qzdda.
Definition destination_operand(e:exp 64):=match e with Const _|panLang.Load One _=>true|Var Local k=>bool_decide(k=strlit "empty")|_=>false end.


Fixpoint destination_fields(lo hi:N)(p:prog 64):bool:=match p with
|Seq a b=>destination_fields lo hi a &&destination_fields lo hi b|panLang.Skip=>true
|Store a e=>match fixed_offset(strlit "m")a with Some off=>(lo<=?off)&&(off<?hi)&&destination_operand e|_=>false end
|_=>false end.
End Qz1802.

Module Qz1803.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qzdc7 Qz5ca.
Import Qzdc9 Qzdcb Qzdc8 Qzdcc Qz817 Qz80b Qz80c Qz5c9.
Import Qzdcd Qz3c6 Qzdd4 Qzdd1 Qz531.
Import Qz2ef Qz1da Qz11.
Import Qz1801 Qz1802 Qzddc Qz22.
Import Qzdda.
Definition recipient_choice:=match after_storage_warming with Seq _ (DecCall _ _ _ _ (Seq branch _))=>branch|_=>panLang.Skip end.


Definition create_branch:=match recipient_choice with If _ b _=>b|_=>panLang.Skip end.
End Qz1803.

Module Qz1804.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qzdc7 Qz5ca.
Import Qzdc9 Qzdcb Qzdc8 Qzdcc Qz817 Qz80b Qz80c Qz5c9.
Import Qzdcd Qz3c6 Qzdd4 Qzdd1 Qz531.
Import Qz2ef Qz1da.
Import Qz22 Qz1df Qz2c0 Qzdda.
Import Qz1801 Qz1803 Qz1802 Qzddc.
Import Qz11 Qz648 Qz422 Qz424 Qz5e7 Qz2f5.
Definition contract_digest_binding:=match find_binding(strlit "h")(function_body guestFn_compute_contract_address) with Some p=>p|_=>panLang.Skip end.
Definition contract_digest_tail:=match contract_digest_binding with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition contract_hash_input:=Op Sub[increment(strlit "buf")(n2w 9);loc "hl"]:exp 64.
Definition contract_hash_length:=Op Add[loc "payload";loc "hl"]:exp 64.
Definition contract_hash_call:=discard "keccak256"[contract_hash_input;contract_hash_length;loc "h"].
Definition contract_copy_call:=discard "memcpy"[loc "out";increment(strlit "h")(n2w 12);Const(n2w 20)].
Lemma contract_digest_shape:contract_digest_binding=DecCall(strlit "h")One(strlit "alloc")[Const(n2w 32)]contract_digest_tail /\
contract_digest_tail=Seq contract_hash_call(Seq contract_copy_call(heap_scope_exit(Const(n2w 0)))).
Proof. split;reflexivity. Qed.
Theorem contract_digest_frame {F}(s t:state 64 F) ret st pad h out mark frame:
code s=guest_table ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
has_word s(strlit "h")h ->has_word s(strlit "out")out ->has_word s(strlit "mark")mark ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
w2n h+32<=dimword 64 ->w2n out+20<=dimword 64 ->hash_permissions frame st pad h ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(contract_digest_tail,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\heap_ptr_at t mark.
Proof.
intros C St Pad H Out Mark As Ap Rs Rp Rh Ro Perm Sep Own Run;rewrite(proj2 contract_digest_shape) in Run.
destruct(returning_sequence contract_hash_call _ _ _ _ eq_refl Run) as(u & Hash & After).
destruct(returning_sequence contract_copy_call _ _ _ _ eq_refl After) as(v & Copy & Done).
unfold heap_scope_exit in Done;destruct(returning_sequence (discard "heap_release"[loc "mark"]) _ _ _ _ eq_refl Done) as(z & Release & Exit).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Hash)C) as Cu;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cu) as Cv.
destruct(hash_call_length_operand s u _ _ _ C Hash) as(len & Len).
pose proof(word_keccak_call_frame s u contract_hash_input contract_hash_length (loc "h") st pad h len C St Pad H Len As Ap Rs Rp Rh Hash frame Perm Own) as Hashed.
pose proof(discard_call_locals _ _ _ _ Hash) as Lu;pose proof(discard_call_locals _ _ _ _ Copy) as Lv.
assert(Ou:has_word u(strlit "out")out) by(unfold has_word;rewrite Lu;exact Out).
assert(Mv:has_word v(strlit "mark")mark) by(unfold has_word;rewrite Lv,Lu;exact Mark).
pose proof(copy_call_range u v (loc "out") (increment(strlit "h")(n2w 12)) (Const(n2w 20)) out 20 Cu Ou eq_refl ltac:(vm_compute;reflexivity) Ro Copy) as Writes.
destruct(release_mark_effect v z mark Cv Mv Release) as(_ & Mem & G).
apply returned_empty_locals in Exit;subst t;split.
- change(holds frame(memory z));rewrite Mem;exact(frame_byte_range u v _ _ Writes frame Sep Hashed).
- change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord mark));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qz1804.

Module Qz1805.
Import alist.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzb Qzd Qzf Qz3d4 Qz3d1.
Open Scope N_scope.
Local Opaque evaluate guest_table.

Theorem list_header_output_range {F} (s t:state 64 F) dst len ret:
code s=guest_table ->has_word s(strlit "dst")dst ->has_word s(strlit "payload_len")len ->
w2n dst+9<=dimword 64 ->
evaluate(function_body guestFn_rlp_encode_list_header,s)=(Some(panSem.Return ret),t) ->
encoded_range s t dst ret.
Proof.
intros C D L Fit Tail.
change(evaluate(Call None(strlit "rlp_write_header")[Var Local(strlit "dst");Const(n2w 192);Var Local(strlit "payload_len")],s)=(Some(panSem.Return ret),t)) in Tail.
rewrite evaluate_eqn in Tail;cbn [evaluate_body OPT_MMAP eval] in Tail;rewrite D,L in Tail;cbn [OPTION_BIND] in Tail.
assert(Fn:FLOOKUP guest_table(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(function_body guestFn_rlp_write_header,One))) by (vm_compute;reflexivity).
unfold lookup_code in Tail;rewrite C,Fn in Tail;destruct(_ && _)%bool in Tail;[|discriminate Tail].
destruct(clock s=?0) in Tail;[discriminate Tail|];rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(function_body _,?st)]=>set(entry:=st) in * end.
destruct(evaluate(function_body guestFn_rlp_write_header,entry)) as [[r|] z] eqn:Run in Tail;try destruct r;try discriminate Tail.
destruct(negb _) in Tail;[discriminate Tail|injection Tail as -> <-].
apply(rlp_header_output_range entry z dst len ret C);try assumption;
unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End Qz1805.

Module Qz1806.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qzdc7 Qz5ca.
Import Qzdc9 Qzdcb Qzdc8 Qzdcc Qz817 Qz80b Qz80c Qz5c9.
Import Qzdcd Qz3c6 Qzdd4 Qzdd1 Qz531.
Import Qz2ef Qz1da.
Import Qz22 Qz1df Qz2c0 Qzdda.
Import Qz1801 Qz1803 Qz1802 Qzddc.
Import Qz11 Qz648 Qz422 Qz424 Qz5e7 Qz2f5.
Import Qz1804 Qz7ba Qz1805 Qz3de Qz3d1 Qza1.
Definition contract_header_binding:=match find_binding(strlit "hl")(function_body guestFn_compute_contract_address) with Some p=>p|_=>panLang.Skip end.
Definition contract_header_call:=discard "rlp_encode_list_header"[contract_hash_input;loc "payload"].
Example contract_header_shape:contract_header_binding=DecCall(strlit "hl")One(strlit "rlp_list_header_len")[loc "payload"](Seq contract_header_call contract_digest_binding).
Proof. reflexivity. Qed.
Lemma contract_header_store {F}(s t:state 64 F) buf width:
code s=guest_table ->has_word s(strlit "buf")buf ->has_word s(strlit "hl")(n2w width) ->
1<=width<=9 ->w2n buf+18<=dimword 64 ->evaluate(contract_header_call,s)=(None,t) ->
globals t=globals s /\forall a,w2n a+8<=w2n buf ->memory t a=memory s a.
Proof.
intros C Buf Hl Small Fit Run.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I) as(vs & pc & ls & rt & rv & z & Args & Look & Body & _ & ->).
set(dst:=(buf+n2w 9-n2w width)%w).
assert(Dst:eval s contract_hash_input=Some(ValWord dst)).
{ change(eval s(loc "hl")=Some(ValWord(n2w width))) in Hl;unfold contract_hash_input;cbn [eval extra.OPT_MMAP];rewrite(increment_eval _ _ _ _ Buf),Hl;reflexivity. }
change(extra.OPT_MMAP(eval s)[contract_hash_input;loc "payload"]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;rewrite Dst in Args;destruct(eval s(loc "payload")) as[v|] in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(function_body guestFn_rlp_encode_list_header,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(B9:w2n(buf+n2w 9)%w=w2n buf+9) by(apply frame_slot_offset;lia).
assert(W:w2n(n2w width:word 64)=width) by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
assert(Pos:w2n dst=w2n buf+9-width) by(unfold dst;rewrite word_sub_w2n;[rewrite B9,W;reflexivity|apply WORD_LS;rewrite B9,W;lia]).
lazymatch type of Body with evaluate(_,?st)=_=>destruct(returning_list_header st z dst rv C ltac:(unfold has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity) ltac:(lia) Body) as(k & _ & _ & G & Mem) end.
split;[exact G|intros a L;apply Mem;left;lia].
Qed.
End Qz1806.

Module Qz1807.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qzdc7 Qz5ca.
Import Qzdc9 Qzdcb Qzdc8 Qzdcc Qz817 Qz80b Qz80c Qz5c9.
Import Qzdcd Qz3c6 Qzdd4 Qzdd1 Qz531.
Import Qz2ef Qz1da.
Import Qz22 Qz1df Qz2c0 Qzdda.
Import Qz1801 Qz1803 Qz1802 Qzddc.
Import Qz11 Qz648 Qz422 Qz424 Qz5e7 Qz2f5.
Import Qz1804 Qz428.
Theorem contract_digest_allocation {F}(s t:state 64 F) h mark out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "out")out ->has_word s(strlit "mark")mark ->w2n out+20<=dimword 64 ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame h ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(contract_digest_binding,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\heap_ptr_at t mark.
Proof.
intros C Hp Fit (St & Pad & As & Ap & Left & Right) Out Mark Room High Low Sep Own Run.
rewrite(proj1 contract_digest_shape) in Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & result & z & last & [= <-] & Lookup & Allocate & Tail & ->).
unfold lookup_code in Lookup;rewrite C,alloc_lookup_fields in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Allocate with evaluate(_,?st)=_=>destruct(heap_alloc_return st z(n2w 32) result C eq_refl Allocate) as(p & H & Bound & Lim & -> & Mem & G) end.
change(heap_ptr_at s p) in H;unfold heap_ptr_at in H,Hp;rewrite Hp in H;injection H as <-.
specialize(Bound Fit);change(w2n h+32<=w2n(heap_next h(n2w 32))) in Bound.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st) in Tail end.
apply(contract_digest_frame b last ret st pad h out mark frame);[exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate) C)| | |apply bind_same|
apply bind_other;[discriminate|exact Out]|apply bind_other;[discriminate|exact Mark]|exact As|exact Ap| | | |exact Room| |exact Sep| |exact Tail].
- change(globals b) with(globals z);rewrite G,FLOOKUP_UPDATE;exact St.
- change(globals b) with(globals z);rewrite G,FLOOKUP_UPDATE;exact Pad.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt frontier);lia.
- pose proof(w2n_lt(heap_next h(n2w 32)));lia.
- unfold hash_permissions,disjoint_cells,overlaps_bytes;repeat split;intros a Cell [L R];specialize(High a Cell);specialize(Low a Cell);lia.
- change(memory b) with(memory z);rewrite Mem;exact Own.
Qed.
End Qz1807.

Module Qz1808.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qzdc7 Qz5ca.
Import Qzdc9 Qzdcb Qzdc8 Qzdcc Qz817 Qz80b Qz80c Qz5c9.
Import Qzdcd Qz3c6 Qzdd4 Qzdd1 Qz531.
Import Qz2ef Qz1da.
Import Qz22 Qz1df Qz2c0 Qzdda.
Import Qz1801 Qz1803 Qz1802 Qzddc.
Import Qz11 Qz648 Qz422 Qz424 Qz5e7 Qz2f5.
Import Qz1804 Qz7ba Qz1805 Qz3de Qz3d1 Qza1.
Import Qz3d6 Qz1806 Qz1807 Qz428.
Theorem contract_header_digest {F}(s t:state 64 F) buf payload h mark out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "buf")buf ->has_word s(strlit "payload")payload ->has_word s(strlit "out")out ->
has_word s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+18<=dimword 64 ->
w2n buf<=w2n h ->(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame buf ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(contract_header_binding,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\heap_ptr_at t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order High Low Sep Own Run.
rewrite contract_header_shape in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & result & z & last & Args & Look & Measure & Next & ->).
change(extra.OPT_MMAP(eval s)[loc "payload"]=Some vs) in Args;cbn [extra.OPT_MMAP] in Args.
change(eval s(loc "payload")=Some(ValWord payload)) in P;rewrite P in Args;injection Args as <-.
rewrite C in Look;pose proof(checked_readers_sound sizing_readers sizing_readers_checked (strlit "rlp_list_header_len") eq_refl _ _ _ _ Look (set_locals ls(dec_clock s)) z _ C Measure) as Data.
assert(Fn:FLOOKUP guest_table(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(function_body guestFn_rlp_list_header_len,One))) by (vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Measure with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(L:has_word entry(strlit "payload_len")payload) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(list_length_range entry z payload result C L Measure) as(width & Small & ->).
lazymatch type of Next with evaluate(_,?st)=_=>set(b:=st) in * end.
assert(Cb:code b=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Measure) C).
destruct(returning_sequence contract_header_call _ _ _ _ eq_refl Next) as(u & Store & Tail).
destruct(contract_header_store b u buf width Cb ltac:(apply bind_other;[discriminate|exact Buf]) ltac:(apply bind_same) Small BufRoom Store) as(G & Keep).
assert(Gu:globals u=globals s) by exact(eq_trans G (f_equal snd Data)).
pose proof(discard_call_locals _ _ _ _ Store) as Loc.
apply(contract_digest_allocation u last h mark out st pad frontier ret frame).
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Store) Cb).
- unfold heap_ptr_at;rewrite Gu;exact Hp.
- exact Fit.
- unfold keccak_scratch_layout;rewrite Gu;exact Layout.
- unfold has_word;rewrite Loc;apply bind_other;[discriminate|exact Out].
- unfold has_word;rewrite Loc;apply bind_other;[discriminate|exact Mark].
- exact Room.
- exact High.
- intros a A;specialize(Low a A);lia.
- exact Sep.
- apply(frame_below frame buf (memory b) (memory u) Keep Low).
change(holds frame(memory z));rewrite (f_equal fst Data:memory z=memory s);exact Own.
- exact Tail.
Qed.
End Qz1808.

Module Qz1809.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qzdc7 Qz5ca.
Import Qzdc9 Qzdcb Qzdc8 Qzdcc Qz817 Qz80b Qz80c Qz5c9.
Import Qzdcd Qz3c6 Qzdd4 Qzdd1 Qz531.
Import Qz2ef Qz1da.
Import Qz22 Qz1df Qz2c0 Qzdda.
Import Qz1801 Qz1803 Qz1802 Qzddc.
Import Qz11 Qz648 Qz422 Qz424 Qz5e7 Qz2f5.
Import Qz1804 Qz7ba Qz1805 Qz3de Qz3d1 Qza1.
Import Qz3d6 Qz1806 Qz1807 Qz428.
Import Qzd6 Qz1808 Qz3dd Qz3d9.
Definition contract_word_call:=width_call(strlit "rlp_encode_word")[loc "p";loc "nonce"].
Definition contract_payload:=Dec(strlit "payload")One(Op Sub[loc "p";increment(strlit "buf")(n2w 9)]) contract_header_binding.
Definition contract_nonce_suffix:=Seq contract_word_call(Seq cursor_advance contract_payload).
Definition contract_address_bytes:=match find_binding(strlit "w")(function_body guestFn_compute_contract_address) with Some p=>p|_=>panLang.Skip end.
Example contract_bytes_shape:contract_address_bytes=DecCall(strlit "w")One(strlit "rlp_encode_bytes")
[loc "p";loc "addr";Const(n2w 20)](Seq cursor_advance contract_nonce_suffix).
Proof. reflexivity. Qed.
Theorem contract_nonce_digest {F}(s t:state 64 F) p buf h mark out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "buf")buf ->has_word s(strlit "p")p ->has_word s(strlit "out")out ->
has_word s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+18<=dimword 64 ->
w2n buf<=w2n p ->w2n p+9<=dimword 64 ->w2n buf<=w2n h ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame buf ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(contract_nonce_suffix,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\heap_ptr_at t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order Pr Horder High Low Sep Own Run.
destruct(returning_sequence contract_word_call _ _ _ _ eq_refl Run) as(v & Call & Rest).
destruct(returning_sequence cursor_advance _ _ _ _ eq_refl Rest) as(u & Advance & Pay).
assert(Emit:evaluate(emit_word(loc "nonce"),s)=(None,u)).
{ change(evaluate(Seq contract_word_call cursor_advance,s)=(None,u));rewrite(evaluate_eqn(Seq _ _));cbn [evaluate_body];rewrite fix_clock_evaluate,Call;exact Advance. }
destruct(word_emission_range s u p (loc "nonce") C P Pr Emit) as(n & Bound & NextP & G & Writes).
destruct(returned_decl _ _ _ _ _ _ _ Pay) as(val & last & Sub & Tail & ->).
destruct(op_returns_word _ _ _ _ Sub) as(payload & ->).
assert(Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Emit) C).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st) in * end.
apply(contract_header_digest b last buf payload h mark out st pad frontier ret frame);[exact Cu| |exact Fit| | | | | |exact Room|exact BufRoom|exact Horder|exact High|exact Low|exact Sep| |exact Tail].
- change(heap_ptr_at u h);unfold heap_ptr_at;rewrite G;exact Hp.
- change(keccak_scratch_layout u st pad frontier);unfold keccak_scratch_layout;rewrite G;exact Layout.
- apply bind_other;[discriminate|];unfold has_word;rewrite(framed_sound (strlit "buf") (emit_word(loc "nonce")) eq_refl _ _ _ Emit Logic.I);exact Buf.
- apply bind_same.
- apply bind_other;[discriminate|];unfold has_word;rewrite(framed_sound (strlit "out") (emit_word(loc "nonce")) eq_refl _ _ _ Emit Logic.I);exact Out.
- apply bind_other;[discriminate|];unfold has_word;rewrite(framed_sound (strlit "mark") (emit_word(loc "nonce")) eq_refl _ _ _ Emit Logic.I);exact Mark.
- change(holds frame(memory u));apply(frame_below frame buf (memory s) (memory u));[intros a L;apply Writes;left;lia|exact Low|exact Own].
Qed.
End Qz1809.

Module Qz180a.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qzdc7 Qz5ca.
Import Qzdc9 Qzdcb Qzdc8 Qzdcc Qz817 Qz80b Qz80c Qz5c9.
Import Qzdcd Qz3c6 Qzdd4 Qzdd1 Qz531.
Import Qz2ef Qz1da.
Import Qz22 Qz1df Qz2c0 Qzdda.
Import Qz1801 Qz1803 Qz1802 Qzddc.
Import Qz11 Qz648 Qz422 Qz424 Qz5e7 Qz2f5.
Import Qz1804 Qz7ba Qz1805 Qz3de Qz3d1 Qza1.
Import Qz3d6 Qz1806 Qz1807 Qz428.
Import Qz1808 Qz3dd Qz3d9.
Import Qz1809 Qz3d8.
Theorem contract_bytes_digest {F}(s t:state 64 F) buf h mark out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s h ->w2n h<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "buf")buf ->has_word s(strlit "p")(buf+n2w 9)%w ->has_word s(strlit "out")out ->
has_word s(strlit "mark")mark ->w2n out+20<=dimword 64 ->w2n buf+65<=dimword 64 ->
w2n buf<=w2n h ->(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame buf ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(contract_address_bytes,s)=(Some(panSem.Return ret),t) ->holds frame(memory t) /\heap_ptr_at t mark.
Proof.
intros C Hp Fit Layout Buf P Out Mark Room BufRoom Order High Low Sep Own Run.
rewrite contract_bytes_shape in Run;destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(vs & pc & ls & rt & result & z & last & Args & Look & Encode & Next & ->).
set(p:=(buf+n2w 9)%w) in *.
change(extra.OPT_MMAP(eval s)[loc "p";loc "addr";Const(n2w 20)]=Some vs) in Args.
cbn [extra.OPT_MMAP] in Args;change(eval s(loc "p")=Some(ValWord p)) in P;rewrite P in Args.
destruct(eval s(loc "addr")) as[arg|] in Args;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP guest_table(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(encode_bytes,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Pos:w2n p=w2n buf+9) by(unfold p;apply frame_slot_offset;lia).
lazymatch type of Encode with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(D:has_word entry(strlit "dst")p) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn:has_word entry(strlit "n")(n2w 20)) by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(short_bytes_output entry z p (n2w 20) result C D Nn ltac:(vm_compute;discriminate) ltac:(lia) Encode) as(k & Bound & -> & G & Writes).
change(1<=k<=21) in Bound.
destruct(returning_sequence cursor_advance _ _ _ _ eq_refl Next) as(u & Advance & Tail).
destruct(advance_by_width s z u p k P Advance) as(NextP & Gu & Mu).
assert(Glob:globals u=globals s) by exact(eq_trans Gu G).
lazymatch type of Advance with evaluate(_,?st)=_=>set(b:=st) in * end.
assert(Cu:code u=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Advance)(eq_trans(evaluate_code_invariant _ _ _ _ Encode) C)).
assert(Q:w2n(p+n2w k)%w=w2n p+k) by(apply frame_slot_offset;lia).
apply(contract_nonce_digest u last (p+n2w k)%w buf h mark out st pad frontier ret frame);[exact Cu| |exact Fit| | |exact NextP| | |exact Room|lia|lia|lia|exact Order|exact High|exact Low|exact Sep| |exact Tail].
- unfold heap_ptr_at;rewrite Glob;exact Hp.
- unfold keccak_scratch_layout;rewrite Glob;exact Layout.
- unfold has_word;rewrite(framed_sound (strlit "buf") cursor_advance eq_refl _ _ _ Advance Logic.I);apply bind_other;[discriminate|exact Buf].
- unfold has_word;rewrite(framed_sound (strlit "out") cursor_advance eq_refl _ _ _ Advance Logic.I);apply bind_other;[discriminate|exact Out].
- unfold has_word;rewrite(framed_sound (strlit "mark") cursor_advance eq_refl _ _ _ Advance Logic.I);apply bind_other;[discriminate|exact Mark].
- rewrite Mu;apply(frame_below frame buf (memory s) (memory z));[intros a L;apply Writes;left;lia|exact Low|exact Own].
Qed.
End Qz180a.

Module Qz180b.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qzdc7 Qz5ca.
Import Qzdc9 Qzdcb Qzdc8 Qzdcc Qz817 Qz80b Qz80c Qz5c9.
Import Qzdcd Qz3c6 Qzdd4 Qzdd1 Qz531.
Import Qz2ef Qz1da.
Import Qz22 Qz1df Qz2c0 Qzdda.
Import Qz1801 Qz1803 Qz1802 Qzddc.
Import Qz11 Qz648 Qz422 Qz424 Qz5e7 Qz2f5.
Import Qz1804 Qz7ba Qz1805 Qz3de Qz3d1 Qza1.
Import Qz3d6 Qz1806 Qz1807 Qz428.
Import Qz1808 Qz3dd Qz3d9.
Import Qz1809 Qz3d8.
Import Qz180a Qz429.
Theorem contract_address_preserves_journals {F}(s t:state 64 F) hp out st pad frontier ret frame:
code s=guest_table ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad frontier ->
has_word s(strlit "out")out ->w2n out+20<=dimword 64 ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame hp ->
disjoint_cells(cells frame)(overlaps_bytes(w2n out)20) ->holds frame(memory s) ->
evaluate(function_body guestFn_compute_contract_address,s)=(Some(panSem.Return ret),t) ->
holds frame(memory t) /\heap_ptr_at t hp.
Proof.
intros C Hp Fit Layout Out Room High Low Sep Own Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run) as(v0 & p0 & ls0 & sh0 & mark & z0 & t0 & _ & L0 & Mark & E0 & ->).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry L0) as ->.
destruct(encoding_return (set_locals ls0(dec_clock s)) z0 (Var Global(strlit "heap_ptr")) hp mark Hp Mark) as(-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a) in * end.
destruct(returned_bind_state _ _ _ _ _ _ _ _ E0) as(vs & pc & ls & rt & tmp & z & last & [= <-] & Look & Allocate & Next & ->).
unfold lookup_code in Look;rewrite (C:code m=guest_table),alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Allocate with evaluate(_,?a)=_=>destruct(heap_alloc_return a z(n2w 64) tmp C eq_refl Allocate) as(base & At & Space & Lim & -> & Mem & Glob) end.
change(heap_ptr_at s base) in At;unfold heap_ptr_at in At,Hp;rewrite Hp in At;injection At as <-.
specialize(Space Fit);set(h:=heap_next hp(n2w 64)) in *;change(w2n hp+64<=w2n h) in Space.
lazymatch type of Next with evaluate(_,?a)=_=>set(b:=a) in * end.
destruct(returned_decl _ _ _ _ _ _ _ Next) as(v & end_ & V & Tail & ->).
assert(Buf:has_word b(strlit "buf")hp) by apply bind_same.
change(eval b(increment(strlit "buf")(n2w 9))=Some v) in V;rewrite(increment_eval _ _ _ _ Buf) in V;injection V as <-.
lazymatch type of Tail with evaluate(_,?a)=_=>set(u:=a) in * end.
apply(contract_bytes_digest u end_ hp h hp out st pad frontier ret frame).
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate) C).
- unfold heap_ptr_at;change(globals u) with(globals z);rewrite Glob,FLOOKUP_UPDATE;reflexivity.
- exact Lim.
- destruct Layout as(St & Pad & Rest);unfold keccak_scratch_layout;change(globals u) with(globals z);rewrite Glob,!FLOOKUP_UPDATE;exact(conj St(conj Pad Rest)).
- apply bind_other;[discriminate|exact Buf].
- apply bind_same.
- repeat (apply bind_other;[discriminate|]);exact Out.
- unfold u,b,m,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Room.
- change(w2n hp<=2952790016) in Fit;change(w2n hp+65<=18446744073709551616);lia.
- lia.
- exact High.
- exact Low.
- exact Sep.
- change(memory u) with(memory z);rewrite Mem;exact Own.
- exact Tail.
Qed.
End Qz180b.

Module Qz180c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Import Qz3ce Qza0 Qz150c Qz1754 Qz1488.
Import Qz157b Qz1755 Qzd83 Qzd7f Qzd77 Qz1564 Qz1d1 Qz250 Qz1db Qzdaa Qz822 Qzb0 Qz24f Qz1d5 Qz348 Qz2c1 Qza14 Qz7b0.
Import Qz1756 Qz2e3 Qz24e Qz7ce.
Import extra.
Import Qza1 Qz483 Qz487 Qz488.
Import Qz137 Qz8e.
Import Qz489.
Import Qz1757 Qz1758.
Import Qze8c.
Import Qzdfe Qzd80.
Import Qz9f4.
Import Qz197.
Import Qz2c4 Qz34d.
Import Qza01.
Import Qza2a.
Import Qzb48 Qz96 Qzb49 Qzb33.
Import Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz34b Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz11 Qzc4.
Import Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz30f Qz306.
Import Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import lemmas.
Import Qz9fb Qz45e Qz9fa.
Import Qza02 Qz9f9 Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4.
Import Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7.
Import Qzbe6 Qzbe9.
Import Qzc82 Qzc8b Qzc8c.
Import Qzaf Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz50a.
Import Qzce5.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfa.
Import Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd Qza0c.
Import Qz80c Qza11 Qz80b Qz819.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd8a Qz84b.
Import Qzd97.
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a.
Import Qze76 Qzafb Qzd0e Qz9cc.
Import Qze77 Qze7a Qzdfc Qze7b.
Import Qze7c Qze7d Qze7e Qze80 Qze81 Qze85 Qz350.
Import Qzdde Qzde0 Qze86 Qze89 Qze8a Qzd9b Qz349.
Import Qze9f Qzea2 Qz34c Qz9f5 Qz9f6 Qzddf.
Import Qzea3 Qzea4 Qzde7 Qze8f Qz3ba Qzde9 Qz79a Qz36b.
Import Qze92.
Import Qzece Qze9e Qzed0 Qz4f8 Qz876 Qze13.
Import Qzed1 Qzed2 Qz3bb Qze0d Qz258 Qzd9f.
Import Qzedb.
Import Qz1160 Qz175b Qz11ad Qzfc5.
Import Qz115f Qz115c Qz115d Qzef0 Qz873 Qz788.
Import Qz175a.
Import Qz15a0.
Import Qzedc.
Import Qz175c.
Import Qz1230 Qzf0e.
Import Qz175d Qz11be.
Import Qz175e.
Import Qz136 Qz324.
Import Qze8d.

Import Qzdea Qze94.

Import Qzede Qzedf Qzedd Qz312 Qzb05 Qzda3 Qzee6.
Import Qzf1e.
Import Qzf55 Qz175f Qzf15 Qz2d0 Qz377.
Import Qz1760 Qz11c1.
Import Qz1761 Qzfc2.
Import Qz1762.
Import option.
Import Qz6f Qzeb Qzec Qz27c.
Import Qz3c6 Qz255 Qz256.
Import Qz1579 Qzd8c Qzd7d Qz1585 Qz156e Qz4b2 Qzc41 Qz1567.
Import Qz1583.
Import Qz1777 Qz1779 Qz1789.
Import Qz178a Qzd7c Qz19f.
Import Qz178b.
Import Qz1029 Qz9d Qz340 Qzd9e Qz12e4 Qz9c.
Import asm.
Import list.
Import alist.
Import Qzc46 Qz125c Qz12dc Qz376 Qzee5 Qz2e8 Qzda1 Qz362 Qz374 Qz361 Qzf7b Qz27d.
Import Qz1790 Qza0f.
Import Qze32 Qze6a Qze6d Qz1607 Qz17d9 Qz17da.
Import Qz17db Qz17dc Qz17e0.

Import Qz17e1.
Import Qz1153.
Import Qz5e2 Qz9d6.
Import Qz1154.
Import Qz114c.
Import Qz310 Qz33e.
Import Qz33f.
Import Qz341 Qz2e4.
Import Qz34f.
Import Qz352 Qzb4 Qz353 Qzd7 Qz355 Qz4b0 Qzd5 Qz2e2.
Import Qz4b1 Qzd9 Qz1d9 Qz128.
Import Qzc0 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b8.
Import Qz4c7.
Import Qzb15.
Import Qzb16 Qz820 Qz7da.
Import Qzb17.

Import Qz13c7 Qz87e Qz87a.
Import Qz17e2.

Import Qz8a Qzb1 Qz99 Qzbf Qz2c0 Qzd6.
Import Qz344.
Import Qz345 Qz25e.
Import Qz346.
Import Qz347 Qza2.
Import Qz311 Qz112.
Import Qz34a Qz171.
Import Qz86e.
Import Qz5dd Qz9ea Qz9eb Qz373 Qz4ae Qz86f Qz375.
Import Qz2d2.
Import Qz769 Qzddd Qzda6.
Import Qze0b.
Import Qz191.
Import Qz209 Qz2d3.
Import Qzf66 Qzea0.

Import Qz1da.
Import Qz17e3.
Import Qzd9c.
Import Qza8 Qzf9.
Import Qz1eb Qzfc Qz116.
Import Qz4b7.
Import Qz9cf Qz9d1.
Import Qz9dc Qz9e3 Qz5dc.
Import Qze8b Qz9d7 Qzde5 Qzde6.
Import Qzb12 Qz9e7.
Import Qzde4.
Import Qzf1f Qz9e9.

Import Qzcfc.
Import Qza03 Qzcf4.
Import Qzafd Qzd03.
Import Qz9e8.
Import Qzd07 Qzd04.
Import Qz17e4 Qzd19 Qzd20 Qz17e5 Qz17e6 Qz17e7 Qzd13.
Import Qzcbc Qz7a6.
Import Qzcff Qzcfe Qz5d1 Qzcac.
Import Qzd01 Qz9f8 Qz8a5 Qzaff.
Import Qzd1b.
Import Qz17e8.
Import Qz17e9.
Import Qzea1.
Import Qz50d Qz22 Qzd2.
Import Qz86b Qz86d Qz86c.
Import Qz7d6 Qz5ed Qz7d9.
Import Qz5ec.
Import ffi.
Import Qz33b.
Import Qzd9d Qze87.
Import Qze88.
Import Qz89f Qz9ad Qz9ae.
Import Qz818.
Import Qzaf9.
Import Qzafa.
Import Qzafc.
Import Qz9cd Qz989.
Import Qzb01 Qz9db.
Import Qzb13 Qzb14 Qz5f7.
Import Qz508 Qz641 Qzb00.
Import Qz795 Qz5ca.
Import Qzb1a.
Import Qzd05 Qzcf3.
Import Qze7f.
Import Qz8e7.
Import Qz381 Qzff Qz9a Qz382 Qzed.

Import Qz383 Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6.
Import Qz343.
Import Qz3de.
Import Qz3ab Qz3b2 Qzb2 Qzc.
Import Qz3df.
Import Qz3e0 Qz3e1.
Import Qz163 Qz76 Qz3e3 Qz3d6 Qz32d.
Import Qz3e4 Qzf0.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Import Qz3ef Qz3f0 Qz3aa.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz45d Qz45c Qz45a.
Import Qz307 Qz308.
Import Qz463 Qz309 Qz30a.
Import Qz465 Qz464.
Import Qz30b Qz30d Qz30e.
Import Qz5ce Qz5da Qz5d8 Qz5cf Qz5cc.
Import Qz5ef.
Import Qz79e Qz7a0.

Import Qz506 Qz1ee Qz3d4.
Import Qz507 Qz1f2 Qzc1 Qzc8.
Import Qz1f0 Qz1f4 Qz3cd.
Import Qz50b Qz50c Qz423.
Import Qz50e.

Import Qzd14.
Import Qzcf7.
Import Qzd15.
Import Qz19b Qz7b2.
Import Qz7d8.

Import Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz1c0 Qz1b6.
Import Qz7f0 Qz7f2 Qz7f1.
Import Qz51e.
Import Qz5bf Qz55b.
Import Qz7f4 Qz7f5.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.
Import Qz7fc Qz7fb.
Import Qz7fd Qz802.
Import Qz803 Qz81b.
Import Qz81c Qz19a.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz9a4 Qz839.
Import Qz817 Qz81a.
Import Qz9a5.

Import Qz83c.


Import Qz9a7.
Import Qzd76.
Import Qz17eb Qz17ea.
Import Qzd7e.
Import Qzdfb Qzd22 Qzd2e Qzd2d.
Import Qzcf2 Qzcf5.
Import Qzcf6.

Import Qz17ec.
Import Qz17ed.

Import Qzd81 Qzf2c Qz9f1 Qz993.
Import Qzcaa.
Import Qz17ee.
Import Qz1448 Qz1458 Qz1457 Qz13fc.

Import Qz14d4 Qz14fe Qz14fd Qz14ff Qz150a Qz150b Qz1459 Qzc9d Qzca8 Qz7cd Qz957 Qzd16 Qza07 Qzd0b.
Import Qz1509 Qzd6e Qz1505.
Import Qz14bb.
Import Qz17ef.

Import Qz9b4.
Import Qz145a Qzf0f.
Import Qz17f1.
Import Qz5cd.

Import Qz305.
Import Qz313 Qz314.
Import Qz315.
Import Qz316.
Import Qz336 Qz337 Qz338.
Import Qz339.
Import Qz82.
Import Qz37e.
Import Qz37f Qz2d4.
Import Qz380 Qz471.
Import Qz33d.
Import Qz472 Qz18f Qz18e Qz1de.
Import Qz473 Qz475.
Import Qz476 Qz478 Qz477.
Import Qz207 Qz206 Qz37a.
Import Qz479 Qz47d.
Import Qz203 Qz481 Qz482 Qz47f Qz47c Qz200.

Import Qzfa Qz37d.
Import Qz484.
Import Qz485 Qz486.

Import Qz3d9 Qz3dd Qza2c Qz3d3 Qz2c6.
Import Qza2d Qza2e Qza31.
Import Qzd61 Qzb39 Qzd09 Qza08.
Import Qzd62 Qzd65 Qzd33 Qzd38 Qz9d2 Qzd1e Qzd08 Qzd68.
Import Qza0b.
Import Qz17ff Qz1800 Qz17f4 Qz17f5 Qz1758 Qz17fe Qz1029 Qz953 Qz7d2 Qz5d5 Qz5d6 Qz5d4 Qz7b4 Qz248 Qz24e Qzc0 Qz1df Qz9b Qzb0 Qz2e9 Qze82 Qz5dc Qz489 Qz78e Qz785 Qz257 Qz10b3 Qz14b3 Qz3c6 Qz422 Qz424 Qz647 Qz428 Qz180b Qz13b Qzd5 Qz45e Qz11.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Writer calls into fresh buffers of the ordinary prefix: memcpy into al_keys, keccak256 into txh and
   compute_contract_address into ct. *)
Definition exp_base(e:exp 64):option varname:=match e with
|Var Local x=>Some x |Op asm.Add(Var Local x::_)=>Some x |_=>None end.
Definition dest_base(f:funname)(args:list(exp 64)):option varname:=
if bool_decide(f=strlit "memcpy") then match args with d::_=>exp_base d|_=>None end
else if bool_decide(f=strlit "keccak256") || bool_decide(f=strlit "compute_contract_address") then
match args with [_;_;d]=>exp_base d|_=>None end else None.
Definition call_names:=map strlit ["al_keys";"txh";"ct"].
Definition dest_ok(env:list varname)f args:=match dest_base f args with
|Some x=>negb(memb x call_names) || memb x env |None=>true end.
Fixpoint fw(env:list varname)(p:prog 64):bool:=match p with
|Seq a b=>fw env a && fw(keep_in a env)b
|If _ a b=>fw env a && fw env b
|While _ b=>fw(keep_in b env)b
|Dec y _ _ b=>fw(drop y env)b
|DecCall y _ f args b=>dest_ok env f args && fw(if tracked_alloc f then y::drop y env else drop y env)b
|panLang.Call o f args=>dest_ok env f args && match o with Some(_,Some(_,(key,h)))=>fw(drop key env)h|_=>true end
|_=>true end.
Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Example body_writers_tracked:fw [] body=true.
Proof. vm_compute;reflexivity. Qed.
Definition call_mark(p:prog 64):=match p with
|panLang.Call _ f args|DecCall _ _ f args _=>match dest_base f args with Some x=>memb x call_names|None=>false end|_=>false end.
Fixpoint has_call_mark(p:prog 64):bool:=call_mark p || match p with
|Seq a b|If _ a b=>has_call_mark a || has_call_mark b
|While _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>has_call_mark b
|panLang.Call(Some(_,Some(_,(_,b)))) _ _=>has_call_mark b |_=>false end.
Definition call_callers:=Eval vm_compute in iter 40(map fst(filter(fun d=>has_call_mark(fst(snd(snd d))))(functions guestAst))).
Definition call_clean f:=negb(memb f call_callers).
Example call_clean_marks:forallb(excluded_entry call_mark call_clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example call_clean_calls:forallb(excluded_entry no_mark call_clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example call_clean_root:excludes_site no_mark call_clean body=true.
Proof. vm_compute;reflexivity. Qed.
Definition fresh_writers:=map strlit ["memcpy";"keccak256";"compute_contract_address"].
Definition fwd(l:list funname):=l++flat_map(fun d=>if memb(fst d)l then callees(fst(snd(snd d)))else[])(functions guestAst).
Definition dedup(l:list funname):=fold_right(fun x acc=>if memb x acc then acc else x::acc)[]l.
Fixpoint fwd_iter(k:nat)(l:list funname):=match k with O=>l|S k=>fwd_iter k(dedup(fwd l)) end.
Definition writer_family:=Eval vm_compute in fwd_iter 30(strlit "trap_with"::fresh_writers).
Definition writer_member f:=memb f writer_family.
Example writer_family_closed:
forallb(excluded_entry(exception_leaf(strlit "EvmErr"))writer_member)(functions guestAst)=true /\
forallb writer_member fresh_writers=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition writer_keys_ok(allow:funname->bool)(keys:list mlstring)(b:prog 64):=forallb(fun k=>forallb(Qz257.entry_ok k allow)(functions guestAst) &&
keeps_key k allow b)keys.
Definition hash_family:=Eval vm_compute in fwd_iter 30(map strlit ["trap_with";"memcpy";"keccak256"]).
Definition hash_member f:=memb f hash_family.
Example memcpy_keys:writer_keys_ok hash_member(strlit "heap_ptr"::decoder_catalog_globals)(function_body guestFn_memcpy)=true.
Proof. vm_compute;reflexivity. Qed.
Example keccak_keys:writer_keys_ok hash_member(strlit "heap_ptr"::decoder_catalog_globals)(function_body guestFn_keccak256)=true.
Proof. vm_compute;reflexivity. Qed.
Example contract_keys:writer_keys_ok writer_member decoder_catalog_globals(function_body guestFn_compute_contract_address)=true.
Proof. vm_compute;reflexivity. Qed.
Definition sponge_allow f:=negb(bool_decide(f=strlit "main") || bool_decide(f=strlit "keccak_init")).
Example sponge_keys_kept:forallb(fun k=>forallb(Qz257.entry_ok k sponge_allow)(functions guestAst) &&
keeps_key k sponge_allow body)(map strlit ["keccak_st";"keccak_pad"])=true.
Proof. vm_compute;reflexivity. Qed.

(* Call-level frames. *)
Lemma writer_returns {F}(s t:state 64 F) f args b ls rt r:
code s=guest_table ->List.In f fresh_writers ->Qz1d0.entry_call s f args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->exists v,r=Some(panSem.Return v).
Proof.
intros C In Enter Run Flow.
destruct r as[[| | | |v|tag err|ev]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Flow;subst tag.
destruct writer_family_closed as(Closed & Roots).
pose proof(proj1(forallb_forall _ _) Roots f In)as Member.
pose proof(excluded_body _ _ Closed s f args b ls rt C Enter Member)as Good.
exfalso;exact(closed_exception_free _ _ Closed (b,set_locals ls(dec_clock s)) C Good err t Run).
Qed.

Lemma memcpy_keep {F}(u z:state 64 F)args b ls rt r low:code u=guest_table ->
Qz1d0.entry_call u(strlit "memcpy")args b ls rt ->
(forall vs dv nv,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 0=Some(ValWord dv) ->nth_error vs 2=Some(ValWord nv) ->
low<=w2n dv /\w2n dv+w2n nv<=dimword 64 /\w2n nv+32<dimword 64) ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return r),z) ->forall a,w2n a+8<=low ->memory z a=memory u a.
Proof.
intros Cu En Ok Run a Low.
assert(Dk:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)))
by(vm_compute;reflexivity).
pose proof En as(vs & Av & L & _);unfold lookup_code in L;rewrite Cu,Dk in L.
destruct(_ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst.
inversion Tail2 as[|p3 v3 ps3 vs3 Sh3 Tail3];subst;inversion Tail3;subst.
destruct v1 as[[dv]|fs|nm fs];cbn in Sh1;try discriminate Sh1.
destruct v3 as[[nv]|fs|nm fs];cbn in Sh3;try discriminate Sh3.
destruct(Ok _ dv nv Av eq_refl eq_refl)as(Lo & Room & Fit).
lazymatch type of Run with evaluate(_,?en)=_=>
pose proof(copied_range en z dv(w2n nv)r ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST,n2w_w2n;reflexivity)Fit Room Run)as Keep end.
apply Keep;left;lia.
Qed.

Lemma keccak_keep {F}(u z:state 64 F)args b ls rt r st pad(R:word 64->Prop):code u=guest_table ->
Qz1d0.entry_call u(strlit "keccak256")args b ls rt ->
FLOOKUP(globals u)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals u)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
(forall a,R a ->w2n st+200<=w2n a /\w2n pad+136<=w2n a) ->
(forall vs o,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 2=Some(ValWord o) ->
w2n o+32<=dimword 64 /\forall a,R a ->w2n a+8<=w2n o) ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return r),z) ->forall a,R a ->memory z a=memory u a.
Proof.
intros Cu En Kst Kpd As Ap Rs Rp Sp Ok Run.
assert(Dk:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
pose proof En as(vs & Av & L & _);unfold lookup_code in L;rewrite Cu,Dk in L.
destruct(_ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst.
inversion Tail2 as[|p3 v3 ps3 vs3 Sh3 Tail3];subst;inversion Tail3;subst.
destruct v2 as[[nv]|fs|nm fs];cbn in Sh2;try discriminate Sh2.
destruct v3 as[[ov]|fs|nm fs];cbn in Sh3;try discriminate Sh3.
destruct(Ok _ ov Av eq_refl)as(Ro & Out).
set(frame:=sender_snapshot R(memory u)).
assert(Perm:hash_permissions frame st pad ov).
{ unfold hash_permissions,overlaps_bytes;cbn[cells frame sender_snapshot].
split;[|split];intros a Ra(Hi & Lo);[pose proof(Sp a Ra)|pose proof(Sp a Ra)|pose proof(Out a Ra)];lia. }
lazymatch type of Run with evaluate(_,?en)=_=>
pose proof(word_keccak256_preserves_frame en z st pad ov(w2n nv)r Cu Kst Kpd
ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST,n2w_w2n;reflexivity)
(w2n_lt nv)As Ap Rs Rp Ro Run frame Perm(fun a _=>eq_refl))as Kept end.
exact Kept.
Qed.

Lemma contract_keep {F}(u z:state 64 F)args b ls rt r st pad hp(R:word 64->Prop):code u=guest_table ->
Qz1d0.entry_call u(strlit "compute_contract_address")args b ls rt ->
keccak_scratch_layout u st pad sponge_frontier ->heap_ptr_at u hp ->w2n hp<=w2n heap_limit ->
(forall a,R a ->w2n sponge_frontier<=w2n a) ->(forall a,R a ->w2n a+8<=w2n hp) ->
(forall vs o,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 2=Some(ValWord o) ->
w2n o+20<=dimword 64 /\forall a,R a ->w2n a+8<=w2n o) ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return r),z) ->(forall a,R a ->memory z a=memory u a) /\heap_ptr_at z hp.
Proof.
intros Cu En Layout Hp Fit High Low Ok Run.
assert(Dk:FLOOKUP guest_table(strlit "compute_contract_address")=Some([(strlit "addr",One);(strlit "nonce",One);(strlit "out",One)],
(function_body guestFn_compute_contract_address,One)))by(vm_compute;reflexivity).
pose proof En as(vs & Av & L & _);unfold lookup_code in L;rewrite Cu,Dk in L.
destruct(_ && _)%bool eqn:Acc in L;[injection L as <- <- <-|discriminate L].
apply andb_true_iff in Acc as(_ & Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst.
inversion Tail2 as[|p3 v3 ps3 vs3 Sh3 Tail3];subst;inversion Tail3;subst.
destruct v3 as[[ov]|fs|nm fs];cbn in Sh3;try discriminate Sh3.
destruct(Ok _ ov Av eq_refl)as(Ro & Out).
set(frame:=sender_snapshot R(memory u)).
lazymatch type of Run with evaluate(_,?en)=_=>
destruct(contract_address_preserves_journals en z hp ov st pad sponge_frontier r frame Cu Hp Fit Layout
ltac:(unfold has_word;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Ro High Low
ltac:(intros a Ra(Hi & Lo);pose proof(Out a Ra);unfold overlaps_bytes in *;lia)(fun a _=>eq_refl)Run)as(Kept & Hz) end.
exact(conj Kept Hz).
Qed.

(* The dataflow fw: fr's tracking, plus at each call into a fresh writer the destination base is a tracked local. *)
Section WriterTracker.
Context {F:Type}(b:prog 64)(e:state 64 F)(low:N).
Hypothesis C:code e=guest_table.
Hypothesis HA:forall y sh f args tl(s:state 64 F),lreach b e(DecCall y sh f args tl)s ->tracked_alloc f=true ->
exists hp,heap_ptr_at s hp /\low<=w2n hp<=w2n heap_limit.
Lemma writer_step env p(s:state 64 F)q u:lreach b e p s ->fw env p=true ->fresh_ok low env s ->lchild p s q u ->
exists env',fw env' q=true /\fresh_ok low env' u.
Proof.
intros At A O L;pose proof(lreach_code b e p s C At)as Cs.
destruct L;cbn[fw]in A;repeat rewrite andb_true_iff in A.
- exists(drop x env);split;[exact A|apply(fresh_ok_keep s _ low env _ O);intros k K;apply set_var_key;exact(neqv_true x k K)].
- exists env;split;[tauto|exact O].
- exists(keep_in p env);split;[tauto|apply(fresh_ok_keep s u low env _ O)].
intros k K;exact(keeps_local_sound k(p,s)K None u H(or_introl eq_refl)).
- exists env;split;[destruct(negb _);tauto|exact O].
- exists(keep_in p env);split;[exact A|apply(fresh_ok_keep s _ low env _ O);intros k K;reflexivity].
- exists(keep_in p env);split;[cbn[fw];unfold keep_in;rewrite filter_idem;exact A|].
apply(fresh_ok_keep s u low env _ O);intros k K.
rewrite(keeps_local_sound k(p,dec_clock s)K r u H2 ltac:(destruct H3 as[-> | ->];[left|right;right];reflexivity));reflexivity.
- destruct A as(_ & A);exists(drop key env);split;[exact A|apply(fresh_ok_keep s _ low env _ O)].
intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity.
- destruct A as(_ & A);exists(if tracked_alloc f then key::drop key env else drop key env);split;[exact A|].
assert(Keep:fresh_ok low(drop key env)(set_var key val(set_locals(locals s)u))).
{ apply(fresh_ok_keep s _ low env _ O);intros k K;rewrite set_var_key by exact(neqv_true key k K);reflexivity. }
destruct(tracked_alloc f)eqn:Tf;[|exact Keep].
destruct(HA key sh f args q s At Tf)as(hp & Hp & Span).
rewrite(tracked_return s u f args body ls rt val hp Cs Tf H H0 Hp)in *.
intros x[<-|I];[|exact(Keep x I)].
exists hp;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|exact Span].
Qed.
Theorem writer_sound env q(u:state 64 F):fw env b=true ->fresh_ok low env e ->lreach b e q u ->
exists env',fw env' q=true /\fresh_ok low env' u.
Proof.
intros A O R;induction R as[|p s q u R IH L];[exists env;split;assumption|].
destruct IH as(env' & A' & O');exact(writer_step env' p s q u R A' O' L).
Qed.
End WriterTracker.

Local Abbreviation sites:=(spine_sites prefix_leaf process_message_binding body).
Definition memcpy_shape(args:list(exp 64)):=match args with d::_=>match exp_base d with Some x=>memb x call_names|None=>false end|_=>false end.
Definition out_shape(args:list(exp 64)):=match args with [_;_;Var Local x]=>memb x call_names|_=>false end.
Definition site_shape(q:prog 64):=match q with
|panLang.Call _ f args|DecCall _ _ f args _=>
(negb(bool_decide(f=strlit "memcpy")) || memcpy_shape args) &&
(negb(bool_decide(f=strlit "keccak256") || bool_decide(f=strlit "compute_contract_address")) || out_shape args)
|_=>true end.







Section Sites.
Context {F:Type}(m:state 64 F)(h0:word 64).
Hypothesis Cm:code m=guest_table.
Hypothesis H0:heap_ptr_at m h0.
Hypothesis L0:w2n h0<=w2n heap_limit.

Lemma writer_call_in_root q u:reached body m q u ->call_mark q=true ->lreach body m q u.
Proof.
intros R Mk;destruct(activation_split _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark call_clean p=true).
{ clear -Rp Cm;induction Rp;[exact call_clean_root|].
exact(exclusion_step no_mark call_clean call_clean_calls _ _ _ _(path_code _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:call_clean f=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst [[tag [k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(path_code _ _ Cm _ _ Rp)as Cs.
pose proof(excluded_body call_mark call_clean call_clean_marks s f args b ls rt Cs Enter Cl)as Eb.
pose proof(excluded_reach call_mark call_clean call_clean_marks b(set_locals ls(dec_clock s))_ _ Cs Eb(lreach_reached _ _ _ _ Lb))as Mk'.
congruence.
Qed.

Lemma writer_dest_fresh q f args u x:reached body m q u ->calls_here q f args ->dest_base f args=Some x ->memb x call_names=true ->
exists p,FLOOKUP(locals u)x=Some(ValWord p) /\w2n h0<=w2n p<=w2n heap_limit.
Proof.
intros R Here Db Mx.
assert(Mk:call_mark q=true)by(destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[call_mark];rewrite Db;exact Mx).
pose proof(writer_call_in_root q u R Mk)as Lr.
assert(HA:forall y sh f args tl(s:state 64 F),lreach body m(DecCall y sh f args tl)s ->tracked_alloc f=true ->
exists hp,heap_ptr_at s hp /\w2n h0<=w2n hp<=w2n heap_limit).
{ intros y sh f0 args0 tl s Ls Tf.
destruct(observed_output_floor tracked_observer body m s(DecCall y sh f0 args0 tl)(w2n h0)tracked_observer_checked Cm
body_floor_checked ltac:(exists h0;split;[exact H0|split;[lia|exact L0]])(lreach_reached _ _ _ _ Ls)Tf)as(hp & Hp & Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(writer_sound body m(w2n h0)Cm HA [] q u body_writers_tracked(fun x I=>match I with end)Lr)as(env & Fq & Ok).
assert(D:dest_ok env f args=true).
{ destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[fw]in Fq;apply andb_true_iff in Fq;tauto. }
unfold dest_ok in D;rewrite Db,Mx in D;cbn[negb orb]in D.
unfold memb in D;apply existsb_exists in D as(k & In & E);apply bool_decide_spec in E;subst k.
exact(Ok x In).
Qed.

Variables (bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis Im:transaction_request_invariant bo arr pl rows n bs cells m.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
Local Abbreviation R:=(fun a=>exists c,cells c /\catalog_read_word m h0 bs pl rows n bo arr c a).

Lemma frozen_step_reads u t:frozen_core bo arr pl rows n bs cells m h0 u ->mapped t ->be t=be m ->
(exists top,heap_ptr_at t top /\w2n h0<=w2n top<=w2n heap_limit) ->(forall a,R a ->memory t a=memory u a) ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals u)k) ->frozen_core bo arr pl rows n bs cells m h0 t.
Proof.
intros(_ & _ & _ & Reads & Keys)Mt Bt Heap Low K.
split;[exact Mt|split;[exact Bt|split;[exact Heap|split]]].
- intros c a Hc Rd;rewrite(Low a(ex_intro _ c(conj Hc Rd)));exact(Reads c a Hc Rd).
- intros k In;rewrite(K k In);exact(Keys k In).
Qed.

Lemma writer_keys(allow:funname->bool)keys g(u t:state 64 F)ls r:code u=guest_table ->writer_keys_ok allow keys(function_body g)=true ->
evaluate(function_body g,set_locals ls(dec_clock u))=(r,t) ->
forall k,List.In k keys ->FLOOKUP(globals t)k=FLOOKUP(globals u)k.
Proof.
intros C Ok Run k In;unfold writer_keys_ok in Ok;rewrite List.forallb_forall in Ok;specialize(Ok k In);
apply Bool.andb_true_iff in Ok as(Cl & Sf).
exact(run_keeps_key _ _ Cl(function_body g,set_locals ls(dec_clock u))C Sf _ _ Run).
Qed.
End Sites.

Section FrozenWriters.
Context {F:Type}(m:state 64 F)(h0:word 64)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis H0:heap_ptr_at m h0.
Hypothesis L0:w2n h0<=w2n heap_limit.
Hypothesis Im:transaction_request_invariant bo arr pl rows n bs cells m.
Hypothesis Sponge:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n sponge_frontier<=w2n a.
Variables (st pad:word 64).
Hypothesis Layout:keccak_scratch_layout m st pad sponge_frontier.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
Local Abbreviation R:=(fun a=>exists c,cells c /\catalog_read_word m h0 bs pl rows n bo arr c a).
Lemma read_below a:R a ->w2n a+8<=w2n h0.
Proof. intros(c & Hc & Rd);exact(frozen_below bo arr pl rows n bs cells m h0 Im H0 c a Hc Rd). Qed.
Lemma read_above a:R a ->w2n sponge_frontier<=w2n a.
Proof. intros(c & Hc & Rd);exact(Sponge c a Hc Rd). Qed.

(* The sponge globals at every state reached from the cut body are those of m. *)
Lemma reached_sponge q u:reached body m q u ->keccak_scratch_layout u st pad sponge_frontier.
Proof.
intros At;pose proof sponge_keys_kept as K;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs & Bs) & (Cp & Bp) & _).
destruct(reached_keeps_key _ _ Cs body m q u(proj1 Mm)Bs At)as(_ & Gs).
destruct(reached_keeps_key _ _ Cp body m q u(proj1 Mm)Bp At)as(_ & Gp).
destruct Layout as(Ks & Kp & Rest);split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
Qed.

(* The memcpy destinations into al_keys: the access-list index premise, kept explicit. *)
Definition memcpy_index_ok q args:=forall u,reached body m q u ->forall vs dv nv,extra.OPT_MMAP(eval u)args=Some vs ->
nth_error vs 0=Some(ValWord dv) ->nth_error vs 2=Some(ValWord nv) ->
(forall d rest x ak,args=d::rest ->exp_base d=Some x ->FLOOKUP(locals u)x=Some(ValWord ak) ->w2n ak<=w2n dv) /\
w2n dv+w2n nv<=dimword 64 /\w2n nv+32<dimword 64.

Lemma writer_site_shape q f args:site_shape q=true ->calls_here q f args ->
(f=strlit "memcpy" ->memcpy_shape args=true) /\
(f=strlit "keccak256" \/f=strlit "compute_contract_address" ->out_shape args=true).
Proof.
intros A Here.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[site_shape]in A;apply Bool.andb_true_iff in A as(A1 & A2).
all:split;[intros ->;rewrite(proj2(bool_decide_spec _)eq_refl)in A1;exact A1|].
all:intros Ff;destruct(bool_decide(f=strlit "keccak256") || bool_decide(f=strlit "compute_contract_address"))eqn:B;[exact A2|].
all:destruct Ff as[->| ->];vm_compute in B;discriminate B.
Qed.



Lemma frozen_memcpy_site q args:site_shape q=true ->calls_here q(strlit "memcpy")args ->memcpy_index_ok q args ->
preserves_invocation body m P q(strlit "memcpy")args.
Proof.
intros In Here Idx u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu;pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(writer_returns u t(strlit "memcpy")args b ls rt r(proj1 Mu)ltac:(cbn[fresh_writers map List.In];tauto)Enter Run Flow)as(ret & ->).
pose proof(proj1(writer_site_shape q _ args In Here)eq_refl)as Sh.
destruct args as[|d rest];[discriminate Sh|];unfold memcpy_shape in Sh;destruct(exp_base d)as[x|]eqn:Ex;[|discriminate Sh].
assert(Db:dest_base(strlit "memcpy")(d::rest)=Some x)by(unfold dest_base;rewrite(proj2(bool_decide_spec _)eq_refl);exact Ex).
destruct(writer_dest_fresh m h0(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p & Lx & Lo & Hi).
pose proof(memcpy_keep u t(d::rest)b ls rt ret(w2n h0)(proj1 Mu)Enter
ltac:(intros vs dv nv Av D0 N2;destruct(Idx u At vs dv nv Av D0 N2)as(Base & Room & Fit);
split;[pose proof(Base d rest x p eq_refl Ex Lx);lia|exact(conj Room Fit)])Run)as Keep.
assert(Fn:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)))
by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & L & _);rewrite(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L)in Run.
pose proof(writer_keys hash_member _ guestFn_memcpy u t ls _(proj1 Mu)memcpy_keys Run)as K.
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
apply frozen_of_core;apply(frozen_step_reads m h0 bo arr pl rows n bs cells u t Cu).
- exact(mapped_preserved _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
- rewrite Byte;exact Bu.
- destruct Cu as(_ & _ & (top & Top & Span) & _);exists top;split;[unfold heap_ptr_at;rewrite(K _(or_introl eq_refl));exact Top|exact Span].
- intros a Ra;exact(Keep a(read_below a Ra)).
- intros k Kin;exact(K k(or_intror Kin)).
Qed.

Lemma out_dest(u:state 64 F)x(a1 a2:exp 64)p vs o:FLOOKUP(locals u)x=Some(ValWord p) ->
extra.OPT_MMAP(eval u)[a1;a2;Var Local x]=Some vs ->nth_error vs 2=Some(ValWord o) ->o=p.
Proof.
intros Lx Av N2;cbn[extra.OPT_MMAP]in Av.
destruct(eval u a1);[|discriminate Av];destruct(eval u a2);[|discriminate Av].
cbn[eval]in Av;rewrite Lx in Av;injection Av as <-;cbn in N2;injection N2 as ->;reflexivity.
Qed.

Lemma frozen_keccak_site q args:site_shape q=true ->calls_here q(strlit "keccak256")args ->
preserves_invocation body m P q(strlit "keccak256")args.
Proof.
intros In Here u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu;pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(writer_returns u t(strlit "keccak256")args b ls rt r(proj1 Mu)ltac:(cbn[fresh_writers map List.In];tauto)Enter Run Flow)as(ret & ->).
pose proof(proj2(writer_site_shape q _ args In Here)(or_introl eq_refl))as Sh.
destruct args as[|a1[|a2[|a3[|a4 rest]]]];try discriminate Sh;destruct a3 as[|[] x| | | | | | | | | | | | | |];try discriminate Sh.
assert(Db:dest_base(strlit "keccak256")[a1;a2;Var Local x]=Some x)by(vm_compute;reflexivity).
destruct(writer_dest_fresh m h0(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p & Lx & Lo & Hi).
pose proof(reached_sponge q u At)as(Ks & Kp & As & Ap & Sp1 & Sp2).
change(w2n sponge_frontier)with 2701132496 in Sp2.
pose proof(keccak_keep u t _ b ls rt ret st pad R(proj1 Mu)Enter Ks Kp As Ap
ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)
ltac:(intros a Ra;pose proof(read_above a Ra)as Ab;change(w2n sponge_frontier)with 2701132496 in Ab;lia)
ltac:(intros vs o Av N2;rewrite(out_dest u x a1 a2 p vs o Lx Av N2);
split;[change(w2n heap_limit)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia|intros a Ra;pose proof(read_below a Ra);lia])
Run)as Keep.
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_keccak256,One)))
by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & L & _);rewrite(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L)in Run.
pose proof(writer_keys hash_member _ guestFn_keccak256 u t ls _(proj1 Mu)keccak_keys Run)as K.
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
apply frozen_of_core;apply(frozen_step_reads m h0 bo arr pl rows n bs cells u t Cu).
- exact(mapped_preserved _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
- rewrite Byte;exact Bu.
- destruct Cu as(_ & _ & (top & Top & Span) & _);exists top;split;[unfold heap_ptr_at;rewrite(K _(or_introl eq_refl));exact Top|exact Span].
- exact Keep.
- intros k Kin;exact(K k(or_intror Kin)).
Qed.



End FrozenWriters.

(* ordinary_request_prefix with the fresh-buffer writers (memcpy into al_keys, keccak256 into txh,
   compute_contract_address into ct) also discharged. *)
End Qz180c.

Module Qz180d.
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
Import Qzffd Qz7da Qz7d9 Qz7b1 Qz7b3.
Import Qz12c Qz950 Qz87a Qzffc Qz8e Qz339 Qz33b Qz25e.
Import alignment.
Import Qz1d1 Qz2e3 Qz505 Qza1 Qz489 Qz78e Qz785 Qz30f Qz487 Qz256 Qz255.
Import Qz2ef Qz1e2 Qzfff Qz1000 Qz7d2 Qz7b4 Qz5d4 Qz5d8 Qz5d7 Qz5d6 Qz432 Qz7da.
Import Qz1001.
Import Qz1003 Qz1c6.
Import Qz10ae.
Import Qz10af Qz157b Qz24e Qz1db Qzbfd Qz33f Qz310 Qzb2e Qz10ad Qz7ad Qz1d6 Qzffe Qz248.
Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Definition encoded_store_mark (high:bool)(q:prog 64):=match high,q with
| false,Store _ (RField 0 (Var Local k))
| true,Store _ (RField 1 (Var Local k))=>bool_decide(k=strlit "enc")
| _,_=>false end.
End Qz180d.

Module Qz180e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz14d4 Qz13fc Qz14fe Qz14fd Qz14ff Qz150a Qz150b Qz1459 Qzd71 Qzc9d Qzca8 Qz3ce Qz1d0 Qz1a0 Qz96 Qz45f Qz30c Qz7ca Qza0 Qz9d9 Qz9d Qz45e Qz1e Qz15 Qzf Qzd Qz1dd Qz2ef Qz7cd Qz9b Qzaf Qz957 Qz257 Qz84f Qzd39 Qz432 Qzd16 Qza07 Qzd0b.
Open Scope N_scope.

Import Qz819 Qzc4 Qz12c Qz150d Qz17f6 Qz17f7.

Import Qz17f8 Qz1d4 Qz1006 Qz1755 Qz17fa Qzfff Qz78e.

Import Qz17fc Qzd16 Qza07 Qzd6a.
Import Qz17fb Qzc42 Qza0c Qza12 Qz1457 Qz1448 Qzd78 Qzd7e Qz848 Qzc45 Qz84d Qz1509 Qz13fc.
Import Qz17fd Qzd7b Qz145a Qzf0f Qz14ff.
Definition misses_block_instances {F}(s:state 64 F) hp bs pl rows n bo arr dst:=
forall log buf items,instance_group s hp(buffer_block_regions bs pl rows n log bo arr buf)items ->
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->
forall q,List.In q items ->forall b len,instance_segments q b len ->~contained_word b len dst.
End Qz180e.

Module Qz180f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Import Qz3ce Qza0 Qz150c Qz1754 Qz1488.
Import Qz157b Qz1755 Qzd83 Qzd7f Qzd77 Qz1564 Qz1d1 Qz250 Qz1db Qzdaa Qz822 Qzb0 Qz24f Qz1d5 Qz348 Qz2c1 Qza14 Qz7b0.
Import Qz1756 Qz2e3 Qz24e Qz7ce.
Import extra.
Import Qza1 Qz483 Qz487 Qz488.
Import Qz137 Qz8e.
Import Qz489.
Import Qz1757 Qz1758.
Import Qze8c.
Import Qzdfe Qzd80.
Import Qz9f4.
Import Qz197.
Import Qz2c4 Qz34d.
Import Qza01.
Import Qza2a.
Import Qzb48 Qz96 Qzb49 Qzb33.
Import Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz34b Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz11 Qzc4.
Import Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz30f Qz306.
Import Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import lemmas.
Import Qz9fb Qz45e Qz9fa.
Import Qza02 Qz9f9 Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4.
Import Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7.
Import Qzbe6 Qzbe9.
Import Qzc82 Qzc8b Qzc8c.
Import Qzaf Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz50a.
Import Qzce5.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfa.
Import Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd Qza0c.
Import Qz80c Qza11 Qz80b Qz819.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd8a Qz84b.
Import Qzd97.
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a.
Import Qze76 Qzafb Qzd0e Qz9cc.
Import Qze77 Qze7a Qzdfc Qze7b.
Import Qze7c Qze7d Qze7e Qze80 Qze81 Qze85 Qz350.
Import Qzdde Qzde0 Qze86 Qze89 Qze8a Qzd9b Qz349.
Import Qze9f Qzea2 Qz34c Qz9f5 Qz9f6 Qzddf.
Import Qzea3 Qzea4 Qzde7 Qze8f Qz3ba Qzde9 Qz79a Qz36b.
Import Qze92.
Import Qzece Qze9e Qzed0 Qz4f8 Qz876 Qze13.
Import Qzed1 Qzed2 Qz3bb Qze0d Qz258 Qzd9f.
Import Qzedb.
Import Qz1160 Qz175b Qz11ad Qzfc5.
Import Qz115f Qz115c Qz115d Qzef0 Qz873 Qz788.
Import Qz175a.
Import Qz15a0.
Import Qzedc.
Import Qz175c.
Import Qz1230 Qzf0e.
Import Qz175d Qz11be.
Import Qz175e.
Import Qz136 Qz324.
Import Qze8d.

Import Qzdea Qze94.

Import Qzede Qzedf Qzedd Qz312 Qzb05 Qzda3 Qzee6.
Import Qzf1e.
Import Qzf55 Qz175f Qzf15 Qz2d0 Qz377.
Import Qz1760 Qz11c1.
Import Qz1761 Qzfc2.
Import Qz1762.
Import option.
Import Qz6f Qzeb Qzec Qz27c.
Import Qz3c6 Qz255 Qz256.
Import Qz1579 Qzd8c Qzd7d Qz1585 Qz156e Qz4b2 Qzc41 Qz1567.
Import Qz1583.
Import Qz1777 Qz1779 Qz1789.
Import Qz178a Qzd7c Qz19f.
Import Qz178b.
Import Qz1029 Qz9d Qz340 Qzd9e Qz12e4 Qz9c.
Import asm.
Import list.
Import alist.
Import Qzc46 Qz125c Qz12dc Qz376 Qzee5 Qz2e8 Qzda1 Qz362 Qz374 Qz361 Qzf7b Qz27d.
Import Qz1790 Qza0f.
Import Qze32 Qze6a Qze6d Qz1607 Qz17d9 Qz17da.
Import Qz17db Qz17dc Qz17e0.

Import Qz17e1.
Import Qz1153.
Import Qz5e2 Qz9d6.
Import Qz1154.
Import Qz114c.
Import Qz310 Qz33e.
Import Qz33f.
Import Qz341 Qz2e4.
Import Qz34f.
Import Qz352 Qzb4 Qz353 Qzd7 Qz355 Qz4b0 Qzd5 Qz2e2.
Import Qz4b1 Qzd9 Qz1d9 Qz128.
Import Qzc0 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b8.
Import Qz4c7.
Import Qzb15.
Import Qzb16 Qz820 Qz7da.
Import Qzb17.

Import Qz13c7 Qz87e Qz87a.
Import Qz17e2.

Import Qz8a Qzb1 Qz99 Qzbf Qz2c0 Qzd6.
Import Qz344.
Import Qz345 Qz25e.
Import Qz346.
Import Qz347 Qza2.
Import Qz311 Qz112.
Import Qz34a Qz171.
Import Qz86e.
Import Qz5dd Qz9ea Qz9eb Qz373 Qz4ae Qz86f Qz375.
Import Qz2d2.
Import Qz769 Qzddd Qzda6.
Import Qze0b.
Import Qz191.
Import Qz209 Qz2d3.
Import Qzf66 Qzea0.

Import Qz1da.
Import Qz17e3.
Import Qzd9c.
Import Qza8 Qzf9.
Import Qz1eb Qzfc Qz116.
Import Qz4b7.
Import Qz9cf Qz9d1.
Import Qz9dc Qz9e3 Qz5dc.
Import Qze8b Qz9d7 Qzde5 Qzde6.
Import Qzb12 Qz9e7.
Import Qzde4.
Import Qzf1f Qz9e9.

Import Qzcfc.
Import Qza03 Qzcf4.
Import Qzafd Qzd03.
Import Qz9e8.
Import Qzd07 Qzd04.
Import Qz17e4 Qzd19 Qzd20 Qz17e5 Qz17e6 Qz17e7 Qzd13.
Import Qzcbc Qz7a6.
Import Qzcff Qzcfe Qz5d1 Qzcac.
Import Qzd01 Qz9f8 Qz8a5 Qzaff.
Import Qzd1b.
Import Qz17e8.
Import Qz17e9.
Import Qzea1.
Import Qz50d Qz22 Qzd2.
Import Qz86b Qz86d Qz86c.
Import Qz7d6 Qz5ed Qz7d9.
Import Qz5ec.
Import ffi.
Import Qz33b.
Import Qzd9d Qze87.
Import Qze88.
Import Qz89f Qz9ad Qz9ae.
Import Qz818.
Import Qzaf9.
Import Qzafa.
Import Qzafc.
Import Qz9cd Qz989.
Import Qzb01 Qz9db.
Import Qzb13 Qzb14 Qz5f7.
Import Qz508 Qz641 Qz1df Qzb00.
Import Qz795 Qz5ca.
Import Qzb1a.
Import Qzd05 Qzcf3.
Import Qze7f.
Import Qz8e7.
Import Qz381 Qzff Qz9a Qz2e9 Qz382 Qzed.

Import Qz383 Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6.
Import Qz343.
Import Qz3de.
Import Qz3ab Qz3b2 Qzb2 Qzc.
Import Qz3df.
Import Qz3e0 Qz3e1.
Import Qz163 Qz76 Qz3e3 Qz3d6 Qz32d.
Import Qz3e4 Qzf0.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Import Qz3ef Qz3f0 Qz3aa.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz45d Qz45c Qz45a.
Import Qz307 Qz308.
Import Qz463 Qz309 Qz30a.
Import Qz465 Qz464.
Import Qz30b Qz30d Qz30e.
Import Qz5ce Qz5da Qz5d8 Qz5cf Qz5cc.
Import Qz5ef.
Import Qz79e Qz7a0.

Import Qz506 Qz1ee Qz3d4.
Import Qz507 Qz1f2 Qzc1 Qzc8.
Import Qz1f0 Qz1f4 Qz3cd.
Import Qz50b Qz50c Qz423.
Import Qz50e.

Import Qzd14.
Import Qzcf7.
Import Qzd15.
Import Qz19b Qz7b2.
Import Qz7d8.

Import Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz1c0 Qz1b6.
Import Qz7f0 Qz7f2 Qz7f1.
Import Qz51e.
Import Qz5bf Qz55b.
Import Qz7f4 Qz7f5.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.
Import Qz7fc Qz7fb.
Import Qz7fd Qz802.
Import Qz803 Qz81b.
Import Qz81c Qz19a.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz9a4 Qz839.
Import Qz817 Qz81a.
Import Qz9a5.

Import Qz83c.


Import Qz9a7.
Import Qzd76.
Import Qz17eb Qz17ea.
Import Qzd7e.
Import Qzdfb Qzd22 Qzd2e Qzd2d.
Import Qzcf2 Qzcf5.
Import Qzcf6.

Import Qz17ec.
Import Qz17ed.

Import Qzd81 Qzf2c Qz9f1 Qz993.
Import Qzcaa.
Import Qz17ee.
Import Qz1448 Qz1458 Qz1457 Qz13fc.

Import Qz14d4 Qz14fe Qz14fd Qz14ff Qz150a Qz150b Qz1459 Qzc9d Qzca8 Qz7cd Qz957 Qzd16 Qza07 Qzd0b.
Import Qz1509 Qzd6e Qz1505.
Import Qz14bb.
Import Qz17ef.

Import Qz9b4.
Import Qz145a Qzf0f.
Import Qz17f1.


Import Qz305.
Import Qz313 Qz314.
Import Qz315.
Import Qz316.
Import Qz336 Qz337 Qz338.
Import Qz339.
Import Qz82.
Import Qz37e.
Import Qz37f Qz2d4.
Import Qz380 Qz471.
Import Qz33d.
Import Qz472 Qz18f Qz18e Qz1de.
Import Qz473 Qz475.
Import Qz476 Qz478 Qz477.
Import Qz207 Qz206 Qz37a.
Import Qz479 Qz47d.
Import Qz203 Qz481 Qz482 Qz47f Qz47c Qz200.

Import Qzfa Qz37d.
Import Qz484.
Import Qz485 Qz486.

Import Qz3d9 Qz3dd Qza2c Qz3d3 Qz2c6.
Import Qza2d Qza2e Qza31.
Import Qzd61 Qzb39 Qzd09 Qza08.
Import Qzd62 Qzd65 Qzd33 Qzd38 Qz9d2 Qzd1e Qzd08 Qzd68.
Import Qza0b.
Import Qz17ff Qz1800 Qz180c Qz17f4 Qz17f5 Qz1758 Qz17fe Qz157f Qz24e Qz1d1 Qz17f3 Qz505 Qz785 Qz78e Qz5cd Qz488 Qz489 Qz428 Qz45e Qz30c Qz1757.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* The ordinary prefix split at `var aa = htab_new(20,64)`: the frozen spine runs over the body cut at that binding,
   and the warming tail from the binding to invoke_message is a separate obligation. *)
Definition aa_binding(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "aa") && bool_decide(f=strlit "htab_new")|_=>false end.
Definition mark_aa p:=process_message_binding p || aa_binding p.
Local Abbreviation full:=(transaction_after_fresh false).
Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Local Abbreviation body_aa:=(before_mark mark_aa(transaction_after_fresh false)).
Local Abbreviation sites_aa:=(spine_sites prefix_leaf mark_aa body_aa).
Example body_aa_cut:body_aa=before_mark mark_aa body.
Proof. vm_compute;reflexivity. Qed.











(* path_preserves for a cut body under any mark that only looks at the head of a node. *)
Section CutSpine.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop)(mark:prog 64->bool).
Hypothesis frame:forall s t,state_frame t=state_frame s ->P s ->P t.
Hypothesis head_dec:forall k sh e b b',mark(Dec k sh e b)=mark(Dec k sh e b').
Hypothesis head_seq:forall a b b',mark(Seq a b)=mark(Seq a b').
Hypothesis head_call:forall k sh f args b b',mark(DecCall k sh f args b)=mark(DecCall k sh f args b').
Variable target:prog 64.
Theorem cut_path_preserves_head u p s:caller_path mark target u p s ->
reached root start(before_mark mark p)s ->spine_ok root start P mark(before_mark mark p) ->P s ->P u.
Proof.
induction 1 as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH];
intros At Ok Ps.
- exact Ps.
- cbn[before_mark]in At,Ok;rewrite Mk in At,Ok;cbn[spine_ok]in Ok;rewrite(head_dec k sh e _ b),Mk in Ok.
apply IH;[eapply reached_child;[exact At|eapply dec_run;eassumption]|exact Ok|].
apply(frame s);[reflexivity|exact Ps].
- cbn[before_mark]in At,Ok;rewrite Mk in At,Ok;cbn[spine_ok]in Ok;rewrite(head_seq a _ b),Mk in Ok;destruct Ok as(A & B).
apply IH;[eapply reached_child;[exact At|eapply seq_right_run;exact Ev]|exact B|].
exact(A s None mid(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))Ps Ev I).
- cbn[before_mark]in At,Ok;rewrite Mk in At,Ok;cbn[spine_ok]in Ok;rewrite(head_call k sh f args _ q),Mk in Ok;destruct Ok as(A & B).
apply IH;[eapply reached_child;[exact At|eapply continuation_run;eassumption]|exact B|].
apply(frame mid);[reflexivity|].
exact(A s pc ls rt _ mid At Ps Enter Ev I).
Qed.
End CutSpine.

(* A caller path to invoke_message either avoids the aa binding or passes through it. *)



(* Reaching a node of the aa-cut body reaches a node of the invoke-cut body. *)
Lemma reached_aa_image {F}(m:state 64 F)q u:reached body_aa m q u ->exists src,reached body m src u /\cut_image mark_aa src q.
Proof.
rewrite body_aa_cut;intros R.
remember(before_mark mark_aa body)as r eqn:Er;revert Er.
induction R as[|a v b t At IH Step];intros Er.
- exists body;split;[apply reached_root|right;exact Er].
- destruct(IH Er)as(site & Path & Rel);destruct(cut_child _ _ _ _ _ _ Rel Step)as(next & Edge & More).
exists next;split;[eapply reached_child;eassumption|exact More].
Qed.
Lemma reached_aa_store {F}(m:state 64 F)a v u:reached body_aa m(panLang.Store a v)u ->reached body m(panLang.Store a v)u.
Proof.
intros R;destruct(reached_aa_image m _ u R)as(src & Path & [->|E]);[exact Path|].
destruct src;cbn[before_mark]in E;destruct(mark_aa _);try discriminate E;injection E as -> ->;exact Path.
Qed.









Lemma split_reached_clock {F}root(s:state 64 F)q u:reached root s q u ->clock u<=clock s.
Proof. induction 1 as[|p v q u R IH Step];[lia|pose proof(child_clock_bound _ _ _ _ Step);lia]. Qed.

(* ordinary_request_prefix from the frozen obligations of the aa-cut spine and the warming tail. *)



(* The prefix obligations discharged with the frozen site lemmas; the warming tail stays explicit. *)
End Qz180f.

Module Qz1810.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Import Qz3ce Qza0 Qz150c Qz1754 Qz1488.
Import Qz157b Qz1755 Qzd83 Qzd7f Qzd77 Qz1564 Qz1d1 Qz250 Qz1db Qzdaa Qz822 Qzb0 Qz24f Qz1d5 Qz348 Qz2c1 Qza14 Qz7b0.
Import Qz1756 Qz2e3 Qz24e Qz7ce.
Import extra.
Import Qza1 Qz483 Qz487 Qz488.
Import Qz137 Qz8e.
Import Qz489.
Import Qz1757 Qz1758.
Import Qze8c.
Import Qzdfe Qzd80.
Import Qz9f4.
Import Qz197.
Import Qz2c4 Qz34d.
Import Qza01.
Import Qza2a.
Import Qzb48 Qz96 Qzb49 Qzb33.
Import Qz7b4 Qz257 Qz5d5 Qz7b5 Qz7b3 Qz7d2 Qz34b Qz432 Qz5d4 Qz5d6 ProtectedGlobal Qz84f Qz7b1.
Import Qz9af Qz9b0 Qz9b1 Qz34e Qz7ad Qz9c8 Qzc7 Qz11 Qzc4.
Import Qz50f Qz342 Qz9c9 Qz9d4 Qz9dd Qz4b6 Qz4b5 Qz509 Qz351 Qz30f Qz306.
Import Qz462 Qz9e1 Qz84d Qz847 Qz849 Qz848 Qz1bd Qz7f3 Qz988.
Import Qz9ca Qz9d8 Qz81f.
Import Qz9d9.
Import lemmas.
Import Qz9fb Qz45e Qz9fa.
Import Qza02 Qz9f9 Qz9f7 Qz637 Qza15 Qz3b0 Qz9bd Qz1d4.
Import Qza1e Qza1f Qza20 Qza29 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7.
Import Qzbe6 Qzbe9.
Import Qzc82 Qzc8b Qzc8c.
Import Qzaf Qzc8d Qzcb7 Qzcb8 Qzcad Qzc81.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz50a.
Import Qzce5.
Import Qzce8 Qzce7 Qz2be Qzceb Qzcf0.
Import Qzcf1 Qzd39 Qzd3a Qzd3b Qzd3c Qzd3d.
Import Qzd5f Qzd5d Qzd5b Qzd60.
Import Qzd71 Qzd72 Qzcf9 Qzcfa.
Import Qzc44.
Import Qzd73 Qzc45 Qza12 Qzd02 Qzcef Qzd74 Qzd69 Qzd6c.
Import Qzc42 Qz89e Qzd75 Qz5bd Qza0c.
Import Qz80c Qza11 Qz80b Qz819.
Import Qzd79 Qzd78 Qzd7a Qz9a8.
Import Qzd7b Qzd8a Qz84b.
Import Qzd97.
Import Qza27 Qz1d6 Qze75 Qz9aa Qz9cb Qz9d5 Qz9d3 Qzd1a.
Import Qze76 Qzafb Qzd0e Qz9cc.
Import Qze77 Qze7a Qzdfc Qze7b.
Import Qze7c Qze7d Qze7e Qze80 Qze81 Qze85 Qz350.
Import Qzdde Qzde0 Qze86 Qze89 Qze8a Qzd9b Qz349.
Import Qze9f Qzea2 Qz34c Qz9f5 Qz9f6 Qzddf.
Import Qzea3 Qzea4 Qzde7 Qze8f Qz3ba Qzde9 Qz79a Qz36b.
Import Qze92.
Import Qzece Qze9e Qzed0 Qz4f8 Qz876 Qze13.
Import Qzed1 Qzed2 Qz3bb Qze0d Qz258 Qzd9f.
Import Qzedb.
Import Qz1160 Qz175b Qz11ad Qzfc5.
Import Qz115f Qz115c Qz115d Qzef0 Qz873 Qz788.
Import Qz175a.
Import Qz15a0.
Import Qzedc.
Import Qz175c.
Import Qz1230 Qzf0e.
Import Qz175d Qz11be.
Import Qz175e.
Import Qz136 Qz324.
Import Qze8d.

Import Qzdea Qze94.

Import Qzede Qzedf Qzedd Qz312 Qzb05 Qzda3 Qzee6.
Import Qzf1e.
Import Qzf55 Qz175f Qzf15 Qz2d0 Qz377.
Import Qz1760 Qz11c1.
Import Qz1761 Qzfc2.
Import Qz1762.
Import option.
Import Qz6f Qzeb Qzec Qz27c.
Import Qz3c6 Qz255 Qz256.
Import Qz1579 Qzd8c Qzd7d Qz1585 Qz156e Qz4b2 Qzc41 Qz1567.
Import Qz1583.
Import Qz1777 Qz1779 Qz1789.
Import Qz178a Qzd7c Qz19f.
Import Qz178b.
Import Qz1029 Qz9d Qz340 Qzd9e Qz12e4 Qz9c.
Import asm.
Import list.
Import alist.
Import Qzc46 Qz125c Qz12dc Qz376 Qzee5 Qz2e8 Qzda1 Qz362 Qz374 Qz361 Qzf7b Qz27d.
Import Qz1790 Qza0f.
Import Qze32 Qze6a Qze6d Qz1607 Qz17d9 Qz17da.
Import Qz17db Qz17dc Qz17e0.

Import Qz17e1.
Import Qz1153.
Import Qz5e2 Qz9d6.
Import Qz1154.
Import Qz114c.
Import Qz310 Qz33e.
Import Qz33f.
Import Qz341 Qz2e4.
Import Qz34f.
Import Qz352 Qzb4 Qz353 Qzd7 Qz355 Qz4b0 Qzd5 Qz2e2.
Import Qz4b1 Qzd9 Qz1d9 Qz128.
Import Qzc0 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b8.
Import Qz4c7.
Import Qzb15.
Import Qzb16 Qz820 Qz7da.
Import Qzb17.

Import Qz13c7 Qz87e Qz87a.
Import Qz17e2.

Import Qz8a Qzb1 Qz99 Qzbf Qz2c0 Qzd6.
Import Qz344.
Import Qz345 Qz25e.
Import Qz346.
Import Qz347 Qza2.
Import Qz311 Qz112.
Import Qz34a Qz171.
Import Qz86e.
Import Qz5dd Qz9ea Qz9eb Qz373 Qz4ae Qz86f Qz375.
Import Qz2d2.
Import Qz769 Qzddd Qzda6.
Import Qze0b.
Import Qz191.
Import Qz209 Qz2d3.
Import Qzf66 Qzea0.

Import Qz1da.
Import Qz17e3.
Import Qzd9c.
Import Qza8 Qzf9.
Import Qz1eb Qzfc Qz116.
Import Qz4b7.
Import Qz9cf Qz9d1.
Import Qz9dc Qz9e3 Qz5dc.
Import Qze8b Qz9d7 Qzde5 Qzde6.
Import Qzb12 Qz9e7.
Import Qzde4.
Import Qzf1f Qz9e9.

Import Qzcfc.
Import Qza03 Qzcf4.
Import Qzafd Qzd03.
Import Qz9e8.
Import Qzd07 Qzd04.
Import Qz17e4 Qzd19 Qzd20 Qz17e5 Qz17e6 Qz17e7 Qzd13.
Import Qzcbc Qz7a6.
Import Qzcff Qzcfe Qz5d1 Qzcac.
Import Qzd01 Qz9f8 Qz8a5 Qzaff.
Import Qzd1b.
Import Qz17e8.
Import Qz17e9.
Import Qzea1.
Import Qz50d Qz22 Qzd2.
Import Qz86b Qz86d Qz86c.
Import Qz7d6 Qz5ed Qz7d9.
Import Qz5ec.
Import ffi.
Import Qz33b.
Import Qzd9d Qze87.
Import Qze88.
Import Qz89f Qz9ad Qz9ae.
Import Qz818.
Import Qzaf9.
Import Qzafa.
Import Qzafc.
Import Qz9cd Qz989.
Import Qzb01 Qz9db.
Import Qzb13 Qzb14 Qz5f7.
Import Qz508 Qz641 Qz1df Qzb00.
Import Qz795 Qz5ca.
Import Qzb1a.
Import Qzd05 Qzcf3.
Import Qze7f.
Import Qz8e7.
Import Qz381 Qzff Qz9a Qz2e9 Qz382 Qzed.

Import Qz383 Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qzf6.
Import Qz343.
Import Qz3de.
Import Qz3ab Qz3b2 Qzb2 Qzc.
Import Qz3df.
Import Qz3e0 Qz3e1.
Import Qz163 Qz76 Qz3e3 Qz3d6 Qz32d.
Import Qz3e4 Qzf0.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Import Qz3ef Qz3f0 Qz3aa.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz332 Qz32c.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz45d Qz45a.
Import Qz307 Qz308.
Import Qz463 Qz309 Qz30a.
Import Qz465.
Import Qz30b Qz30d Qz30e.
Import Qz5ce Qz5da Qz5d8 Qz5cf Qz5cc.
Import Qz5ef.
Import Qz79e Qz7a0.

Import Qz506 Qz1ee Qz3d4.
Import Qz507 Qz1f2 Qzc1 Qzc8.
Import Qz1f0 Qz1f4 Qz3cd.
Import Qz50b Qz50c Qz423.
Import Qz50e.

Import Qzd14.
Import Qzcf7.
Import Qzd15.
Import Qz19b Qz7b2.
Import Qz7d8.

Import Qz7db Qz7ee Qz7ef Qz7e9 Qz5be Qz1c0 Qz1b6.
Import Qz7f0 Qz7f2 Qz7f1.
Import Qz51e.
Import Qz5bf Qz55b.
Import Qz7f4 Qz7f5.
Import Qz5c9.
Import Qz7f6 Qz525 Qz5c7.
Import Qz7fc Qz7fb.
Import Qz7fd Qz802.
Import Qz803 Qz81b.
Import Qz81c Qz19a.
Import Qz81d Qz195 Qz531 Qz198 Qz537 Qz570 Qz595 Qz559 Qz545 Qz591 Qz52e.
Import Qz81e Qz9a4 Qz839.
Import Qz817 Qz81a.
Import Qz9a5.

Import Qz83c.


Import Qz9a7.
Import Qzd76.
Import Qz17eb Qz17ea.
Import Qzd7e.
Import Qzdfb Qzd22 Qzd2e Qzd2d.
Import Qzcf2 Qzcf5.
Import Qzcf6.

Import Qz17ec.
Import Qz17ed.

Import Qzd81 Qzf2c Qz9f1 Qz993.
Import Qzcaa.
Import Qz17ee.
Import Qz1448 Qz1458 Qz1457 Qz13fc.

Import Qz14d4 Qz14fe Qz14fd Qz14ff Qz150a Qz150b Qz1459 Qzc9d Qzca8 Qz957 Qzd16 Qza07 Qzd0b.
Import Qz1509 Qzd6e Qz1505.
Import Qz14bb.
Import Qz17ef.

Import Qz9b4.
Import Qz145a Qzf0f.
Import Qz17f1.
Import Qz5cd.
Import Qz785.
Import Qz305.
Import Qz313 Qz314.
Import Qz315.
Import Qz316.
Import Qz336 Qz337 Qz338.
Import Qz339.
Import Qz82.
Import Qz37e.
Import Qz37f Qz2d4.
Import Qz380 Qz471.
Import Qz33d.
Import Qz472 Qz18f Qz18e Qz1de.
Import Qz473 Qz475.
Import Qz476 Qz478 Qz477.
Import Qz207 Qz206 Qz37a.
Import Qz479 Qz47d.
Import Qz203 Qz481 Qz482 Qz47f Qz47c Qz200.

Import Qzfa Qz37d.
Import Qz484.
Import Qz485 Qz486.

Import Qz3d9 Qz3dd Qza2c Qz3d3 Qz2c6.
Import Qza2d Qza2e Qza31.
Import Qzd61 Qzb39 Qzd09 Qza08.
Import Qzd62 Qzd65 Qzd33 Qzd38 Qz9d2 Qzd1e Qzd08 Qzd68.
Import Qza0b.
Import Qz180f Qz17ff Qz1800 Qz180c Qz17f4 Qz17f5 Qz1758 Qz17fe Qz157f Qz24e Qz1d1 Qz17f3 Qz489 Qz428 Qz45e Qz847 Qz81f Qza0c Qz1663 Qz7cd Qzaf Qz30c Qz459 Qz15 Qz469 Qz462 Qz7ca Qz464 Qz7ad Qz45c.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* The warming tail of the ordinary prefix: the aa constructor at the concrete binding. *)
Fixpoint first_mark(mk:prog 64->bool)(p:prog 64):option(prog 64):=
if mk p then Some p else match p with Dec _ _ _ b=>first_mark mk b|Seq _ b=>first_mark mk b|DecCall _ _ _ _ b=>first_mark mk b|_=>None end.
Lemma caller_path_first {F}mk target(u:state 64 F)p s:caller_path mk target u p s ->first_mark mk p=Some target.
Proof.
induction 1 as[Mk|k sh e b s v Mk _ _ _ IH|a b s mid Mk _ _ IH|k sh f args q s pc ls rt v mid Mk _ _ _ _ _ IH];
destruct target;cbn[first_mark]in*;try rewrite Mk;try rewrite Mk in IH;try reflexivity;exact IH.
Qed.
Local Abbreviation full:=(transaction_after_fresh false).
Definition aa_node:=Eval vm_compute in match first_mark mark_aa(transaction_after_fresh false)with Some p=>p|None=>panLang.Skip end.
Definition aa_cont:=match aa_node with DecCall _ _ _ _ c=>c|_=>panLang.Skip end.


Example aa_node_shape:aa_node=DecCall(strlit "aa")One(strlit "htab_new")(constructor_operands 20 32)aa_cont.
Proof. vm_compute;reflexivity. Qed.

Section Constructor.
Context {F:Type}(m:state 64 F)(h0:word 64)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis H0:heap_ptr_at m h0.
Hypothesis Im:transaction_request_invariant bo arr pl rows n bs cells m.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).



End Constructor.

(* TAIL of ordinary_prefix_split_writers from the level-2 obligation after the aa constructor. *)
Lemma reached_clock {F}root(s:state 64 F)q u:reached root s q u ->clock u<=clock s.
Proof. induction 1 as[|p v q u R IH Step];[lia|pose proof(child_clock_bound _ _ _ _ Step);lia]. Qed.



Local Abbreviation body_aa:=(before_mark mark_aa(transaction_after_fresh false)).
Local Abbreviation sites_aa:=(spine_sites prefix_leaf mark_aa body_aa).
(* ordinary_request_prefix with the aa constructor discharged: the tail obligation starts after the binding,
   with the table address fixed and the table freshly created. *)
End Qz1810.

Module Qz1811.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3 Qz5f4 Qz1029 Qz5cd Qz1036 Qz102a Qz1033 Qz342 Qz174f Qz180c Qz1800 Qz157f Qz180d Qz180e Qzffe Qz8e Qz197.
Lemma inner_key_iteration {F}(initial s t:state 64 F) keys:key_area initial keys s ->
evaluate(key_copy_body,s)=(None,t) ->key_area initial keys t.
Proof.
intros (M & Keys & (k & K & R) & W) Run.
destruct(key_copy_iteration s t keys k M Keys K R Run) as(Kv & Room & Keep).
split;[exact(mapped_preserved _ _ _ _ Run M)|split].
- unfold has_word;rewrite(Qz8e.framed_sound (strlit "al_keys") key_copy_body eq_refl _ _ _ Run Logic.I);exact Keys.
- split;[exists(k+1);auto|intros a L;rewrite Keep by exact L;exact(W a L)].
Qed.
Lemma outer_key_iteration {F}(initial s t:state 64 F) keys:key_area initial keys s ->
evaluate(key_outer_body,s)=(None,t) ->key_area initial keys t.
Proof.
rename s into u;rename t into v;intros Area Run;pose proof Run as Orig.
change(evaluate(Dec(strlit "acc2") One address_record_expr (Dec(strlit "ns") One (panLang.Load One(increment(strlit "acc2")(n2w 16))) (Dec(strlit "j") One (panLang.Const(n2w 0)) (Seq(While key_inner_guard key_copy_body)(bump_named(strlit "i"))))),u)=(None,v)) in Run.
destruct(normal_decl _ _ _ _ _ _ Run) as(x & a & X & A & ->).
destruct(normal_decl _ _ _ _ _ _ A) as(y & b & Y & B & ->).
destruct(normal_decl _ _ _ _ _ _ B) as(z & c & Z & C & ->).
destruct(seq_done _ _ _ _ C) as(d & Loop & Next).
lazymatch type of Loop with evaluate(_,?st)=_=>assert(E:key_area initial keys st) by(apply(key_area_locals initial u _ keys Area (proj1 Area));unfold set_var,set_locals;cbn [locals];rewrite ?FLOOKUP_UPDATE;reflexivity) end.
pose proof(inner_keys_safe initial _ d keys E Loop) as Mid.
destruct(assignment_state _ _ _ _ Next) as(w & V & ->).
apply(key_area_locals initial d _ keys Mid);[exact(proj1 Mid)|..];repeat rewrite leave_other_local by discriminate;cbn [set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;reflexivity.
Qed.

Definition copy_site(high:bool):prog 64:=if high then copy_call key_payload_expr(snd key_copy_sources)(panLang.Const(n2w 32))
else copy_call key_address_expr(fst key_copy_sources)(panLang.Const(n2w 20)).
Definition key_copy_leaf(p:prog 64):=match p with
|panLang.Call _ f (a::_)=>bool_decide(f=strlit "memcpy") && match exp_base a with
|Some k=>bool_decide(k=strlit "al_keys")|_=>false end|_=>false end.
Lemma copy_leaf_in {F} p(s u:state 64 F)high:
lreach p s(copy_site high)u ->List.In(copy_site high)(collect_sites key_copy_leaf p).
Proof. intro P;apply(ProofBatch0073.Qz174f.selected_lexical_site _ _ _ _ _ P);destruct high;reflexivity. Qed.
Lemma copy_inner_site {F}(initial s u:state 64 F) keys high:
key_area initial keys s ->lreach(While key_inner_guard key_copy_body)s(copy_site high)u ->
exists k,has_word u(strlit "al_keys")keys /\has_word u(strlit "k")(n2w k) /\key_cursor_room keys k.
Proof.
intros Init At.
assert(Step:forall(x y:state 64 F)r w,key_area initial keys x ->eval x key_inner_guard=Some(ValWord w) ->
w<>n2w 0 ->clock x<>0 ->evaluate(key_copy_body,dec_clock x)=(r,y) ->
(r=None \/r=Some panSem.Continue) ->key_area initial keys y).
{ intros x y r w A _ _ _ E [->| ->];[exact(inner_key_iteration initial (dec_clock x)y keys A E)|exfalso;exact(byte_flow_sound key_copy_body eq_refl _ _ _ E)]. }
destruct(lreach_while _ _ _ _ _ _ Init Step At)as[(Bad & _)|(x & w & (Mx & Ks & (k & K & Room) & _) & _ & _ & Body)];[destruct high;discriminate Bad|].
rewrite key_copy_shape in Body.
destruct(lreach_seq _ _ _ _ _ Body)as[(Bad & _)|[Left|(mid & Put & Right)]];[destruct high;discriminate Bad| |].
- destruct(lreach_first _ _ _ _ Left)as[(_ & ->)|(z & v & Edge & _)];[exists k;auto|inversion Edge].
- destruct(lreach_seq _ _ _ _ _ Right)as[(Bad & _)|[Second|(z & E & Rest)]];[destruct high;discriminate Bad| |].
+ destruct(lreach_first _ _ _ _ Second)as[(_ & ->)|(z & v & Edge & _)];[|inversion Edge].
assert(Loc:locals mid=locals x)by(exact(discard_call_locals _ _ _ _ Put)).
exists k;unfold has_word;rewrite Loc;auto.
+ pose proof(copy_leaf_in _ _ _ _ Rest)as Bad;change(List.In(copy_site high)[])in Bad;contradiction.
Qed.

Lemma copy_outer_site {F}(initial s u:state 64 F) keys high:
key_area initial keys s ->lreach(While key_outer_guard key_outer_body)s(copy_site high)u ->
exists k,has_word u(strlit "al_keys")keys /\has_word u(strlit "k")(n2w k) /\key_cursor_room keys k.
Proof.
intros Init At.
assert(Step:forall(x y:state 64 F)r w,key_area initial keys x ->eval x key_outer_guard=Some(ValWord w) ->
w<>n2w 0 ->clock x<>0 ->evaluate(key_outer_body,dec_clock x)=(r,y) ->
(r=None \/r=Some panSem.Continue) ->key_area initial keys y).
{ intros x y r w A _ _ _ E [->| ->];[exact(outer_key_iteration initial (dec_clock x)y keys A E)|exfalso;exact(byte_flow_sound key_outer_body eq_refl _ _ _ E)]. }
destruct(lreach_while _ _ _ _ _ _ Init Step At)as[(Bad & _)|(x & w & Ax & _ & _ & Body)];[destruct high;discriminate Bad|].
change(lreach(Dec(strlit "acc2") One address_record_expr (Dec(strlit "ns") One (panLang.Load One(increment(strlit "acc2")(n2w 16))) (Dec(strlit "j") One (panLang.Const(n2w 0)) (Seq(While key_inner_guard key_copy_body)(bump_named(strlit "i"))))))(dec_clock x)(copy_site high)u)in Body.
destruct(lreach_dec _ _ _ _ _ _ _ Body)as[(Bad & _)|(acc & _ & D1)];[destruct high;discriminate Bad|].
destruct(lreach_dec _ _ _ _ _ _ _ D1)as[(Bad & _)|(ns & _ & D2)];[destruct high;discriminate Bad|].
destruct(lreach_dec _ _ _ _ _ _ _ D2)as[(Bad & _)|(j & _ & D3)];[destruct high;discriminate Bad|].
destruct(lreach_seq _ _ _ _ _ D3)as[(Bad & _)|[Loop|(z & _ & Inc)]];[destruct high;discriminate Bad| |].
- eapply(copy_inner_site initial _ u keys high);[|exact Loop].
apply(key_area_locals initial x _ keys Ax (proj1 Ax));unfold set_var,set_locals;cbn[locals];rewrite ?FLOOKUP_UPDATE;reflexivity.
- pose proof(copy_leaf_in _ _ _ _ Inc)as Bad;change(List.In(copy_site high)[])in Bad;contradiction.
Qed.

Import Qz157b Qz1db Qz180f Qz17f4 Qz1758 Qz15 Qz150d Qz1755 Qz7d2 Qz1a0 Qz10e2 Qzc93 Qz1810 Qz489.
Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Definition cut_key_tail:=before_mark process_message_binding key_allocation_tail.
Definition cut_key_fields:=before_mark process_message_binding fields_after_key_copies.
Example copy_binding:exists args,binding_before_sites(bind_key(strlit "al_keys"))key_copy_leaf body=
Some(DecCall(strlit "al_keys") One(strlit "alloc")args cut_key_tail).
Proof. eexists;reflexivity. Qed.
Example cut_key_shape:cut_key_tail=Dec(strlit "k")One(panLang.Const(n2w 0))
(Seq(panLang.Assign Local(strlit "i")(panLang.Const(n2w 0)))(Seq(While key_outer_guard key_outer_body)cut_key_fields)).
Proof. reflexivity. Qed.
Example cut_key_end:collect_sites key_copy_leaf cut_key_fields=[].
Proof. reflexivity. Qed.
Lemma installed_copy_site {F}(en u:state 64 F)keys high:
mapped en ->has_word en(strlit "al_keys")keys ->w2n keys<=w2n heap_limit ->lreach cut_key_tail en(copy_site high)u ->
exists k,has_word u(strlit "al_keys")keys /\has_word u(strlit "k")(n2w k) /\key_cursor_room keys k.
Proof.
intros M A Fit At;rewrite cut_key_shape in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Bad & _)|(k & V & Rest)];[destruct high;discriminate Bad|].
cbn[eval]in V;injection V as <-.
destruct(lreach_seq _ _ _ _ _ Rest)as[(Bad & _)|[Left|(mid & SetI & After)]];[destruct high;discriminate Bad| |].
{ pose proof(copy_leaf_in _ _ _ _ Left)as Bad;change(List.In(copy_site high)[])in Bad;contradiction. }
destruct(assignment_state _ _ _ _ SetI)as(iv & _ & ->).
destruct(lreach_seq _ _ _ _ _ After)as[(Bad & _)|[Loop|(z & _ & Tail)]];[destruct high;discriminate Bad| |].
- eapply(copy_outer_site en _ u keys high);[|exact Loop].
split;[exact M|split;[apply bind_other;[discriminate|apply bind_other;[discriminate|exact A]]|split]].
+ exists 0;split;[apply bind_other;[discriminate|apply bind_same]|unfold key_cursor_room;change heapEnd with 33806089704;change(w2n heap_limit)with 2952790016 in Fit;lia].
+ reflexivity.
- pose proof(copy_leaf_in _ _ _ _ Tail)as Bad;rewrite cut_key_end in Bad;contradiction.
Qed.
Theorem reached_copy_cursor {F}(m u:state 64 F)h0 high:
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->reached body m(copy_site high)u ->
exists keys k,has_word u(strlit "al_keys")keys /\has_word u(strlit "k")(n2w k) /\key_cursor_room keys k.
Proof.
intros M H Lim At.
assert(Mark:call_mark(copy_site high)=true)by(destruct high;reflexivity).
pose proof(writer_call_in_root m(proj1 M)(copy_site high)u At Mark)as Lex.
destruct copy_binding as(args & B).
destruct(binding_before_sites_sound _ _ _ _ m u _ B Lex ltac:(destruct high;reflexivity))as(mid & Before & Rest).
pose proof(lreach_reached _ _ _ _(caller_path_lexical _ _ _ _ _ Before))as Access.
pose proof(path_mapped _ _ _ _ M Access)as Mm.
destruct(observed_output_floor tracked_observer body m mid _ (w2n h0)tracked_observer_checked (proj1 M)
body_floor_checked ltac:(exists h0;split;[exact H|lia]) Access eq_refl)as(keys & Ptr & _ & Fit).
destruct(lreach_deccall _ _ _ _ _ _ _ _ Rest)as[(Bad & _)|(pc & ls & rt & val & last & Enter & Run & _ & Tail)];[destruct high;discriminate Bad|].
pose proof(tracked_return mid last (strlit "alloc") args pc ls rt val keys (proj1 Mm) eq_refl Enter Run Ptr)as ->.
exists keys;apply(installed_copy_site (set_var(strlit "al_keys")(ValWord keys)(set_locals(locals mid)last))u keys high);[exact(mapped_preserved _ _ _ _ Run Mm)|apply bind_same|exact Fit|exact Tail].
Qed.

Definition memcpy_site(p:prog 64):=match p with
|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "memcpy")|_=>false end.
Local Abbreviation body_aa:=(before_mark mark_aa(transaction_after_fresh false)).
Local Abbreviation sites_aa:=(spine_sites prefix_leaf mark_aa body_aa).
Example ordinary_copy_sites:filter memcpy_site sites_aa=[copy_site false;copy_site true].
Proof. vm_compute;reflexivity. Qed.
Definition copy_args(high:bool):list(exp 64):=if high then
[key_payload_expr;snd key_copy_sources;panLang.Const(n2w 32)] else
[key_address_expr;fst key_copy_sources;panLang.Const(n2w 20)].
Lemma copy_bounds_from_cursor {F}(s:state 64 F)keys k high vs dv nv:
has_word s(strlit "al_keys")keys ->has_word s(strlit "k")(n2w k) ->key_cursor_room keys k ->
extra.OPT_MMAP(eval s)(copy_args high)=Some vs ->nth_error vs 0=Some(ValWord dv) ->nth_error vs 2=Some(ValWord nv) ->
(forall d rest x ak,copy_args high=d::rest ->exp_base d=Some x ->FLOOKUP(locals s)x=Some(ValWord ak) ->w2n ak<=w2n dv) /\
w2n dv+w2n nv<=dimword 64 /\w2n nv+32<dimword 64.
Proof.
intros Keys K Room;unfold key_cursor_room in Room;change heapEnd with 33806089704 in Room.
set(base:=indexed_word keys(n2w k)52).
assert(B:w2n base=w2n keys+k*52)by(unfold base,indexed_word;rewrite word_mul_n2w;apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
assert(D:eval s key_address_expr=Some(ValWord base))by(exact(indexed_eval s _ _ _ _ _ Keys K)).
assert(E:eval s key_payload_expr=Some(ValWord(base+n2w 20)%w)).
{ unfold key_payload_expr;cbn [eval extra.OPT_MMAP];unfold has_word in Keys,K;rewrite Keys,K.
change(Some(ValWord(keys+((n2w k*n2w 52)+(n2w 20+n2w 0)))%w)=Some(ValWord((keys+n2w k*n2w 52)+n2w 20)%w));rewrite(proj1 WORD_ADD_0);rewrite WORD_ADD_ASSOC;reflexivity. }
assert(P:w2n(base+n2w 20)%w=w2n base+20)by(apply frame_slot_offset;change(dimword 64)with 18446744073709551616;lia).
destruct high;cbn[copy_args extra.OPT_MMAP];rewrite ?D,?E;
lazymatch goal with |-context[eval s ?e]=>destruct(eval s e)eqn:Src end;
cbn[eval];intros V A N;try discriminate V;injection V as <-;cbn[nth_error]in A,N;injection A as <-;injection N as <-.
all: split;[intros d rest x ak [= <- <-] [= <-] Ak;unfold has_word in Keys;rewrite Keys in Ak;injection Ak as <-;lia|
change(dimword 64)with 18446744073709551616;split;[|vm_compute;reflexivity];cbn;lia].
Qed.
Theorem ordinary_copy_indices {F}(m:state 64 F)h0 q args:
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->List.In q sites_aa ->calls_here q(strlit "memcpy")args ->
memcpy_index_ok m q args.
Proof.
intros M H Lim In Here.
assert(On:memcpy_site q=true)by(destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(E:List.In q(filter memcpy_site sites_aa))by(apply filter_In;auto).
rewrite ordinary_copy_sites in E;assert(P:exists high,q=copy_site high)by(destruct E as[<-|[<-|[]]];[exists false|exists true];reflexivity).
destruct P as(high & ->);assert(A:args=copy_args high)by(destruct high;exact(eq_sym(proj2 Here))).
subst args;intros u Site vs dv nv V A N;destruct(reached_copy_cursor m u h0 high M H Lim Site)as(keys & k & Keys & K & Room).
exact(copy_bounds_from_cursor u keys k high vs dv nv Keys K Room V A N).
Qed.
End Qz1811.

Module Qz1812.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz208 Qz3ce Qz351 Qz509.
Import Qzc8f Qzc94 Qzc8e Qzc91 Qz150c Qz1e3 Qz70 Qz34e Qza14 Qza0 Qz30c.
Theorem decoder_before_dispatch_frame {F}(start u:state 64 F):mapped start ->reached Qz15.entry_call start tx_call u ->
exists iter ls rv last,reached Qz15.entry_call start tx_iteration iter /\reached tx_iteration iter tx_call u /\
Qz1d0.entry_call iter (strlit "decode_transaction") decode_args tx_decoder_body ls One /\
evaluate(tx_decoder_body,set_locals ls(dec_clock iter))=(Some(panSem.Return rv),last) /\
state_frame u=state_frame last /\clock u=clock last.
Proof.
intros M Site;destruct(recover_route _ _ _ _ start u iteration_dispatch_route (proj1 M) Site)
as(iter & At & p & cont & [= <-] & Bind & q & mid & [= <-] & Sk & q2 & z & [= <-] & Left & _ & <-).
assert(Run:evaluate(panLang.Skip,cont)=(None,mid)) by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in Run;injection Run as <-.
assert(Eq:z=cont) by(inversion Left;subst;reflexivity).
subst z;pose proof(path_mapped _ _ _ _ M At) as Mi.
destruct(installed_binding_edge [seq_second;seq_first] tx_dispatch_mark _ _ _ _ _ tx_call iter cont iteration_dispatch_route (proj1 Mi) Bind)
as(pc & ls & rt & rv & last & Enter & Eval & ->).
destruct Enter as(vs & Args & Look & Tick).
assert(Fn:FLOOKUP guest_table(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(tx_decoder_body,One))) by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mi),Fn in L;destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
exists iter,ls,rv,last;split;[exact At|split;[|split;[exists vs;auto|split;[exact Eval|]]]].
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Bind]|exact Sk]|exact Left]. }
split;reflexivity.
Qed.

Lemma active_transaction_iteration {F}(s:state 64 F):
enters_loop tx_guard s=true ->reached tx_loop s tx_iteration(dec_clock s).
Proof.
intros Active;unfold enters_loop in Active;destruct(eval s tx_guard)as[[[w]|xs|name xs]|]eqn:E;try discriminate.
apply Bool.andb_true_iff in Active as[W C];apply Bool.negb_true_iff in W,C.
eapply reached_child;[apply reached_root|eapply while_body_run;[exact E| |apply N.eqb_neq;exact C]].
intro Eq;subst w;rewrite(proj2(bool_decide_spec _)eq_refl)in W;discriminate.
Qed.
Section Prefix.
Context {F:Type}(start:state 64 F)(lower:N)(I:state 64 F->Prop).
Hypothesis Frame:forall u v,state_frame v=state_frame u ->I u ->I v.
Hypothesis Decode:forall u v rv,reached Qz15.entry_call start tx_decoder_body u ->
evaluate(tx_decoder_body,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->I u ->I v.
Hypothesis Body:forall u v rv,reached Qz15.entry_call start tx_body u ->
evaluate(tx_body,u)=(Some(panSem.Return rv),v) ->lower<=clock v ->I u ->I v.
Lemma prior_iteration_invariant init head j:
mapped start ->reached Qz15.entry_call start (Seq tx_loop tx_loop_tail)init ->
earlier_transactions init head j ->lower<=clock head ->I init ->I head.
Proof.
intros M R Hist;induction Hist;intros Cut Base;[exact Base|].
pose proof(prefix_loop_path _ _ _ Hist)as Loop.
assert(At:reached Qz15.entry_call start tx_loop prior)
by(eapply reached_trans;[eapply reached_child;[exact R|apply seq_left_run]|exact Loop]).
pose proof(reached_trans _ _ _ _ _ _ At(active_transaction_iteration prior H))as Iter.
pose proof(evaluate_clock _ _ _ _ H0)as Time.
apply(transaction_iteration_invariant I Frame start lower Decode Body (dec_clock prior) s M Iter H0 Cut).
apply(Frame prior (dec_clock prior) eq_refl);apply (IHHist R);[ |exact Base].
change(clock s<=clock prior-1)in Time;lia.
Qed.
Theorem reached_transaction_entry_invariant en:
mapped start ->reached Qz15.entry_call start tx_body en ->lower<=clock en ->
(forall init,reached Qz15.entry_call start (Seq tx_loop tx_loop_tail)init ->I init) ->I en.
Proof.
intros M Root Cut Seed.
destruct(reached_transaction_caller_edge start en M Root)as(u & Site & Called & _).
assert(Fen:state_frame en=state_frame u)by(inversion Called;subst;reflexivity).
pose proof(path_clock_bound _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Called))as Tcall.
destruct(decoder_before_dispatch_frame start u M Site)as(iter & ls & rv & last & At & To & Enter & Run & Fu & Cu).
destruct(recover_sole_parent _ _ _ _ _ (proj1 transaction_loop_origins)(proj1 M)At eq_refl)as(head & Loop & Edge).
inversion Edge;subst.
destruct(reached_loop_prefix start head M Loop)as(init & j & R & Hist).
pose proof(evaluate_clock _ _ _ _ Run)as Time.
assert(T:lower<=clock head)by(change(clock last<=clock head-1-1)in Time;lia).
pose proof(prior_iteration_invariant init head j M R Hist T (Seed init R))as Ih.
assert(Rd:reached Qz15.entry_call start tx_decoder_body(set_locals ls(dec_clock(dec_clock head))))
by(eapply reached_child;[exact At|apply bound_run with(rt:=One);exact Enter]).
pose proof(Decode _ _ _ Rd Run ltac:(lia) (Frame head (set_locals ls(dec_clock(dec_clock head))) eq_refl Ih))as Iz.
exact(Frame last en (eq_trans Fen Fu) Iz).
Qed.
End Prefix.
End Qz1812.

Module Qz1813.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Lemma ordinary_mark_layout_extend {F}(en last:state 64 F)bs pl rows n bo arr tx log buf extra (regions:word 64->N->Prop) hp next:
ordinary_mark_layout bs pl rows n bo arr tx log buf extra en ->
active_block_transaction_tables last bs pl rows n bo arr tx log (BuilderKeyBuffer buf) ->
heap_ptr_at en hp ->heap_ptr_at last next ->w2n hp<=w2n next ->
memaddrs last=memaddrs en ->be last=be en ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a) ->
(forall b len,regions b len ->extra b len \/
(88<=w2n b /\24<=len /\w2n hp<=w2n b /\w2n b+len<=w2n next)) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf regions last.
Proof.
intros (G & Bounds & ExtraApart) Group H0 Stop Grow Dom Byte Old Extend.
set(builder:=BuilderKeyBuffer buf)in *.
destruct G as(h & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & _).
unfold heap_ptr_at in Ptr;rewrite H0 in Ptr;injection Ptr as <-.
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx).
assert(Bo:List.Forall2(represents_block_row last bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Old;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tf:List.Forall2(represents_block_row last tx)tx_rows fresh).
{ apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Old;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Full:instance_group last next owns(old++fresh)).
{ apply(group_data_frame en last hp next _ _ Gr Grow Dom Byte).
intros r b len a R Sg [L E];destruct(proj1 Gr r R)as(Ready & Apart).
destruct(instance_span en hp r b len Ready Sg)as(Lo & End).
assert(ApartPrefix:segment_apart(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Sg]. }
unfold segment_apart in ApartPrefix;change(w2n(n2w 88:word 64))with 88 in ApartPrefix;destruct ApartPrefix;apply Old;try lia.
destruct Ready as(BaseR & _);unfold sourceBase in BaseR;lia. }
split;[exact Group|split].
+ intros top H b len E;unfold heap_ptr_at in H;rewrite Stop in H;injection H as <-.
destruct(Extend b len E)as[Prev|Fresh];[specialize(Bounds hp H0 b len Prev)|];lia.
+ intros top os fs H B T Gr' item I.
destruct(record_groups_agree last next top bs tx _ _ old fresh os fs owns owns Bo Tf Full B T Gr')as(<- & <-).
intros b len d size R Seg;destruct(Extend b len R)as[Prev|(_ & _ & Above & _)].
* exact(ExtraApart hp old fresh H0 Block Tx Gr item I b len d size Prev Seg).
* pose proof(instance_span en hp item d size (proj1(proj1 Gr item I)) Seg).
unfold segment_apart;lia.
Qed.

Lemma ordinary_mark_layout_older {F}(en last:state 64 F)bs pl rows n bo arr tx log buf extra hp next:
ordinary_mark_layout bs pl rows n bo arr tx log buf extra en ->
active_block_transaction_tables last bs pl rows n bo arr tx log (BuilderKeyBuffer buf) ->
heap_ptr_at en hp ->heap_ptr_at last next ->w2n hp<=w2n next ->
memaddrs last=memaddrs en ->be last=be en ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a) ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra last.
Proof.
intros L G H T Grow Dom Byte Old.
exact(ordinary_mark_layout_extend en last bs pl rows n bo arr tx log buf extra extra hp next
L G H T Grow Dom Byte Old (fun _ _ R=>or_introl R)).
Qed.

Theorem ordinary_account_witness input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start after_block_read en ->FLOOKUP(globals en)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->
w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra en ->
withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra last /\
withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor /\
forall b len a,extra b len ->contained_word b len a ->memory last a=memory en a.
Proof.
intros D start At Nib NB SB NF SF EF U P (G & Bounds & ExtraApart)
(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions) Run Cut.
set(builder:=BuilderKeyBuffer buf)in *.
pose proof G as(h & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & _).
unfold heap_ptr_at in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_code _ _ (proj1 M) _ _ At)as C.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(witness_word_kept en last a rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At (proj1 Dir) Hi Top Nib A B U P Run Cut). }
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a)by(intros;apply Keep;lia).
destruct(catalog_account_witness input ctxt s0 k en last lower hp directory segments records zones bs pl rows n bo arr tx log builder nib rv
D At Nib NB U P G SB Dir Snap
ltac:(intros b len R;pose proof(catalog_read_piece_floor en hp directory segments records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Floor b len R);lia)
Run Cut)as(next & Grow & Out & Tables & _).
pose proof(catalog_index_witness_return input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf segments records zones
D At Nib NB U P G Ix SB Run Cut)as Index.
pose proof(withdrawal_group_witness_return input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv
D At Nib NB U P G SB Run Cut)as Group.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
split.
- exact(ordinary_mark_layout_older en last bs pl rows n bo arr tx log buf extra hp next
(conj G(conj Bounds ExtraApart)) Group (proj1 Dir)(proj1 Out) Grow Dom Byte Old).
- split;[exists next,segments,records,zones;exact(conj Out(conj Tables(conj Index(conj Floor(conj (N.le_trans _ _ _ Bound Grow) Regions)))))|].
intros b len a E [L H];destruct(EF b len E)as(A & B).
specialize(Bounds hp (proj1 Dir) b len E);apply Keep;lia.
Qed.

Import Qz257 Qzd Qz8a5 Qzaff Qz9af.
Local Abbreviation optional := (function_body guestFn_get_account_optional).
Lemma optional_nibble_stable:keeps_key nibble_key after_mpt_calls optional=true.
Proof. vm_compute;reflexivity. Qed.

Theorem ordinary_optional_account_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop) nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start optional s ->FLOOKUP(globals s)nibble_key=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n sponge_frontier<=w2n bs ->w2n nib+64<=floor ->w2n sponge_frontier<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b /\w2n sponge_frontier<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(block_key_address bs)+52<=w2n tx ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
query_owned extra addr ->has_word s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra t /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
forall b len a,extra b len ->contained_word b len a ->memory t a=memory s a.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
refine(ordinary_optional_account bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key
s t addr rv Ms L C Q Addr _ Run).
intros u v r Here Lu Cu Body Time.
refine(ordinary_account_witness input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r
D (reached_trans _ _ _ _ _ _ At Here) _ NB SB NF SF EF U P Lu Cu Body ltac:(lia)).
rewrite(proj2(reached_keeps_key _ _ (proj1 nibble_key_checked) _ _ _ _ (proj1 Ms) optional_nibble_stable Here));exact Nib.
Qed.
End Qz1813.

Module Qz1814.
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
Import Qz15 Qz1d0 Qz248 Qz459 Qz1e Qz5ef Qz45e Qz45d Qz428 Qz462 Qz45c Qz45a Qz16e4 Qz102e Qz16e5 Qz351 Qz509 Qzb Qzf Qzd Qzb0 Qz9b Qz2e9 Qzc7 Qz2ef.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Example early_sender_exclusion:forallb(excluded_entry sender_alloc_origin early_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_sender {F} a b (s dest:state 64 F) p:
code s=guest_table ->excludes_site sender_alloc_origin early_calls a=true ->sender_alloc_origin p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(reach_first _ _ _ _ Visit) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(excluded_reach _ _ early_sender_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem sender_allocation_sponge {F} (s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
sender_alloc_origin p=true ->reached Qz15.entry_call s p u ->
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
destruct(skip_before_sender first_initializer _ entry u p C eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(skip_before_sender sha_start _ a u p Ca eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(skip_before_sender sponge_start _ b u p Cb eq_refl Mark T2) as (c & Sponge & T3).
exact(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge p u T3).
Qed.
Import ProtectedGlobal Qz257.
Theorem sender_descendant_sponge {F}(start alloc u:state 64 F) p:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start sender_allocation alloc ->
reached sender_allocation alloc p u ->keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M B At Path;destruct(sender_allocation_sponge start alloc sender_allocation M B eq_refl At)as(S & P & Bounds).
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
destruct(proj1(Bool.andb_true_iff _ _) checked_scratch_keys)as(Cs & Cp).
unfold keccak_scratch_layout;rewrite(proj2(reached_keeps_key _ _ Cs _ _ _ _ C (eq_refl:keeps_key(strlit "keccak_st") after_keccak_init sender_allocation=true) Path)),
(proj2(reached_keeps_key _ _ Cp _ _ _ _ C (eq_refl:keeps_key(strlit "keccak_pad") after_keccak_init sender_allocation=true) Path));auto.
Qed.

Theorem sender_body_sponge {F}(start u:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start sender_body u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M B Site;destruct(recover_route _ _ _ _ start u recovery_sender_route (proj1 M) Site)as(s & At & p & z & [= <-] & Edge & _ & <-).
exact(sender_descendant_sponge start s z sender_body M B At (reached_child _ _ _ _ _ _ (reached_root _ _) Edge)).
Qed.
End Qz1814.

Module Qz1815.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qz257 Qz428 Qz45c Qz45a Qzed Qzaf Qz9b Qz1e Qzd Qz1d1 Qz2c1 Qz1e2 Qz11 Qzc7.
Import Qzb Qz45d Qzb0 Qz3d7 Qz3d4 Qz429 Qz3c6 Qzd5 Qz422.
Local Opaque evaluate guest_table.
Import Qz427 Qz1ee Qz3da Qz343 Qz171 Qzd7 Qz1e3.
Import Qz1030 Qz45e Qz209 Qz1db Qz96 Qzd9 Qzd4 Qz10.
Definition recover_public_call:=discard "recover_transaction_public_key"[local_arg "tx";local_arg "chain_id";
Op asm.Add[local_arg "pk";panLang.Const(n2w 1)]].
Definition derive_address_call:=discard "sender_address_from_public_key"[local_arg "pk";local_arg "out20"].
Definition release_return:=Seq address_release(panLang.Return(panLang.Const(n2w 0))).
Definition recovery_tag:=StoreByte(local_arg "pk")(panLang.Const(n2w 4)):prog 64.
Lemma public_call_keeps_scratch {F} (s t:state 64 F) st pad frontier:
code s=guest_table ->keccak_scratch_layout s st pad frontier ->
evaluate(recover_public_call,s)=(None,t) ->keccak_scratch_layout t st pad frontier.
Proof.
intros C (S & P & Bound) E;destruct(proj1(Bool.andb_true_iff _ _) checked_scratch_keys) as (Cs & Cp).
unfold keccak_scratch_layout;rewrite(run_keeps_key _ _ Cs (recover_public_call,s) C eq_refl _ _ E),
(run_keeps_key _ _ Cp (recover_public_call,s) C eq_refl _ _ E);auto.
Qed.
Import Qzc58 Qz9c9.
Theorem recovery_preserves_reached_frame {F} (s t:state 64 F) tx cid hp sender st pad frontier ret frame:
code s=guest_table ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
keccak_scratch_layout s st pad frontier ->has_word s(strlit "tx")tx ->has_word s(strlit "chain_id")cid ->
has_word s(strlit "out20")sender ->w2n sender+20<=w2n hp ->
(forall a,cells frame a ->w2n frontier<=w2n a) ->owned_below frame sender ->
(forall (entry last:state 64 F) value,reached recovery_routine s public_key_routine entry ->code entry=guest_table ->
has_word entry(strlit "tx")tx ->has_word entry(strlit "chain_id")cid ->
has_word entry(strlit "out64")(hp+n2w 1)%w ->
FLOOKUP(globals entry)(strlit "heap_ptr")=Some(ValWord(heap_next hp(n2w 72))) ->
keccak_scratch_layout entry st pad frontier ->evaluate(public_key_routine,entry)=(Some(panSem.Return value),last) ->
holds frame(memory entry) ->holds frame(memory last)) ->
evaluate(recovery_routine,s)=(Some(panSem.Return ret),t) ->holds frame(memory s) ->
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp) /\holds frame(memory t).
Proof.
intros C Hp Hi Layout Tx Id Out Room Above Below Recover E Own.
destruct(marked_scope_path s t (strlit "pk") 72 tagged_public_key hp ret C Hp Hi ltac:(discriminate) eq_refl E)
as (u & last & AtTag & Tail & Cu & Mark & Pk & Mu & Gu & Space & Cap & Names & Gt & Mt & _).
destruct(seq_return_after recovery_tag recovery_after_tag u last ret (fun a b v R=>byte_assign_exit recovery_tag eq_refl a b _ R) Tail)
as (v & Tag & Calls).
destruct(byte_write_range (local_arg "pk") _ u v hp (w2n hp) 1 Pk ltac:(lia) Tag) as (Lv & Gv & W).
assert(Ov:holds frame(memory v)).
{ eapply(holds_local frame (memory u));[intros k K;apply W;left;specialize(Below k K);lia|rewrite Mu;exact Own]. }
assert(Cv:code v=guest_table) by exact(eq_trans(evaluate_code_invariant _ _ _ _ Tag) Cu).
assert(Lay:keccak_scratch_layout v st pad frontier).
{ destruct Layout as (St & Pad & Rest);unfold keccak_scratch_layout;rewrite Gv,Gu,!FLOOKUP_UPDATE;auto. }
set(next:=heap_next hp(n2w 72)).
assert(Hv:FLOOKUP(globals v)(strlit "heap_ptr")=Some(ValWord next)) by (rewrite Gv,Gu,FLOOKUP_UPDATE;reflexivity).
destruct(returning_sequence recover_public_call (Seq derive_address_call release_return) v last ret eq_refl Calls) as (z & Pub & Suffix).
pose proof(public_call_keeps_scratch v z _ _ _ Cv Lay Pub) as Lz.
pose proof(discard_call_locals _ _ _ _ Pub) as Lpub.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Pub) Cv) as Cz.
assert(Recovered:FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord next) /\holds frame(memory z)).
{ destruct(ordinary_call_exit _ _ _ _ _ Pub Logic.I) as (vs & pc & ls & sh & rv & mid & A & L & Run & _ & ->).
assert(Rcall:reached recovery_routine s recover_public_call v).
{ eapply reached_child;[|apply seq_left_run];eapply reached_child;[exact AtTag|apply seq_right_run;exact Tag]. }
assert(Rpub:reached recovery_routine s pc (set_locals ls(dec_clock v))).
{ eapply reached_child;[exact Rcall|eapply called_run with(rt:=sh);exists vs;split;[exact A|split;[exact L|exact(returned_discard_has_clock _ _ _ _ Pub)]]]. }
assert(Tv:has_word v(strlit "tx")tx) by (unfold has_word;rewrite Lv,Names by discriminate;exact Tx).
assert(Iv:has_word v(strlit "chain_id")cid) by (unfold has_word;rewrite Lv,Names by discriminate;exact Id).
assert(Pv:has_word v(strlit "pk")hp) by (unfold has_word;rewrite Lv;exact Pk).
change(extra.OPT_MMAP(eval v)[local_arg "tx";local_arg "chain_id";increment(strlit "pk")(n2w 1)]=Some vs) in A.
cbn [extra.OPT_MMAP local_arg eval] in A;rewrite Tv,Iv,(increment_eval _ _ _ _ Pv) in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "recover_transaction_public_key")=Some([(strlit "tx",One);(strlit "chain_id",One);(strlit "out64",One)],(public_key_routine,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cv,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(entry:=a) in * end.
split;[exact(public_key_restores_heap entry mid next rv Cv Hv Cap Run)|].
refine(Recover entry mid rv Rpub Cv _ _ _ Hv Lay Run Ov).
all:unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
destruct Recovered as (Hz & Oz).
destruct(returning_sequence derive_address_call release_return z last ret eq_refl Suffix) as (y & Address & Final).
pose proof(discard_call_locals _ _ _ _ Address) as La.
assert(Oy:holds frame(memory y)).
{ destruct(ordinary_call_exit _ _ _ _ _ Address Logic.I) as (vs & pc & ls & sh & rv & mid & A & L & Run & _ & ->).
assert(Pz:has_word z(strlit "pk")hp) by (unfold has_word;rewrite Lpub,Lv;exact Pk).
assert(Outz:has_word z(strlit "out20")sender) by (unfold has_word;rewrite Lpub,Lv,Names by discriminate;exact Out).
cbn [extra.OPT_MMAP local_arg eval] in A;rewrite Pz,Outz in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "sender_address_from_public_key")=Some([(strlit "pubkey65",One);(strlit "out20",One)],(function_body guestFn_sender_address_from_public_key,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cz,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(entry:=a) in * end.
refine(sender_address_preserves_allocated_frame entry mid next sender st pad frontier rv Cz Hz Lz _ Cap ltac:(pose proof(w2n_lt hp);lia) Run frame Above _ _ Oz).
- unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- intros k K;specialize(Below k K);unfold next;lia.
- intros k K [_ Over];specialize(Below k K);lia. }
destruct(returning_sequence address_release _ y last ret eq_refl Final) as (end_ & Release & Ret).
assert(My:has_word y(strlit "mark")hp) by (unfold has_word;rewrite La,Lpub,Lv;exact Mark).
destruct(release_mark_call y end_ hp (eq_trans(evaluate_code_invariant _ _ _ _ Address) Cz) My Release) as (Ptr & Mem).
destruct(encoding_return end_ last (panLang.Const(n2w 0))(n2w 0) ret eq_refl Ret) as (-> & ->).
rewrite Gt,Mt;split;[exact Ptr|change(holds frame(memory end_));rewrite Mem;exact Oy].
Qed.
End Qz1815.

Module Qz1816.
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
Import Qzf Qzd Qz1d0 Qz1dd Qz7f7 Qz9f3 Qz427 Qz1de Qz7b2.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz16dd Qz16e0 Qz3d6 Qzbfc Qzaf Qz1e Qz2ef Qz647 Qz424 Qz428 Qz11 Qz422 Qz3c6 Qzcba Qzb Qz1e3.
Definition recovery_encoder_regions {F}(en:state 64 F) (a:word64) :=
forall u,reached public_key_routine en encoding_program u ->
exists hp fp sp,arena_pointers u hp fp sp /\ordered_arenas hp fp sp /\w2n a+8<=w2n hp.
Definition recovery_hash_regions {F}(en:state 64 F) (a:word64) :=
forall u,reached public_key_routine en hash_body u ->
exists st pad frontier out n,keccak_scratch_layout u st pad frontier /\w2n frontier<=w2n a /\
has_word u(strlit "out")out /\has_word u(strlit "n")n /\w2n a+8<=w2n out /\w2n out+32<=dimword 64.
Definition recovery_curve_regions {F}(en:state 64 F) (a:word64) :=
forall u t rv,reached public_key_routine en curve_recovery u ->evaluate(curve_recovery,u)=(Some(panSem.Return rv),t) ->memory t a=memory u a.


Theorem public_recovery_regions_word {F}(en z:state 64 F) a rv:
mapped en ->recovery_encoder_regions en a ->recovery_hash_regions en a ->recovery_curve_regions en a ->
evaluate(public_key_routine,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Enc Hash Curve Run;apply(public_recovery_word en z a rv (proj1 M));[|exact Run].
intros f vs p ls rt Ok Look u t v At Body;pose proof(path_mapped _ _ _ _ M At)as Mu.
unfold recovery_word_writer in Ok;apply existsb_exists in Ok as(nm & In & Same);apply bool_decide_spec in Same;subst f.
destruct In as[<-|[<-|[<-|[]]]].
- lookup_merge_table_body Look (function_body guestFn_tx_encode_generic);destruct(Enc _ At)as(hp & fp & sp & Ar & Ord & Low).
destruct(generic_encoding_frame u t hp fp sp v Mu Ar Ord Body)as(next & _ & _ & _ & Frame);exact(Frame a Low).
- lookup_merge_table_body Look (function_body guestFn_keccak256);destruct(Hash _ At)as(st & pad & frontier & out & n & (St & Pad & Ast & Apad & Bs & Bp) & Low & Out & Len & Disj & Fit).
rewrite <-(n2w_w2n n) in Len.
apply(word_keccak256_preserves_frame u t st pad out (w2n n) v (proj1 Mu) St Pad Out Len (w2n_lt n)
Ast Apad ltac:(pose proof(w2n_lt a);lia) ltac:(pose proof(w2n_lt a);lia) Fit Body (word_points_to a(memory u a))).
+ unfold hash_permissions,disjoint_cells,overlaps_bytes;cbn [word_points_to cells];repeat split;intros x Eq Over;subst x;lia.
+ reflexivity.
- lookup_merge_table_body Look (function_body guestFn_secp256k1_recover);exact(Curve _ _ _ At Body).
Qed.
End Qz1816.

Module Qz1817.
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
Import Qzf Qzd Qz1d0 Qz1dd Qz7f7 Qz9f3 Qz427 Qz1de Qz7b2.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Import Qz16dd Qz16e0 Qz3d6 Qzbfc Qzaf Qz1e Qz2ef Qz647 Qz424 Qz428 Qz11 Qz422 Qz3c6 Qzcba Qzb Qz1e3.
Import Qz1815 Qz1816 Qz9b.
Theorem sender_recovery_word {F}(s t:state 64 F) tx cid hp sender st pad frontier (a:word64) rv:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
keccak_scratch_layout s st pad frontier ->has_word s(strlit "tx")tx ->has_word s(strlit "chain_id")cid ->
has_word s(strlit "out20")sender ->w2n sender+20<=w2n hp ->w2n frontier<=w2n a ->w2n a+8<=w2n sender ->
(forall entry,reached recovery_routine s public_key_routine entry ->
has_word entry(strlit "tx")tx ->has_word entry(strlit "chain_id")cid ->
has_word entry(strlit "out64")(hp+n2w 1)%w ->
recovery_encoder_regions entry a /\recovery_hash_regions entry a /\recovery_curve_regions entry a) ->
evaluate(recovery_routine,s)=(Some(panSem.Return rv),t) ->
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp) /\memory t a=memory s a.
Proof.
intros M Hp Hi Lay Tx Id Out Room Above Below Regions Run.
refine(recovery_preserves_reached_frame s t tx cid hp sender st pad frontier rv (word_points_to a(memory s a))
(proj1 M) Hp Hi Lay Tx Id Out Room _ _ _ Run eq_refl).
- intros b ->;exact Above.
- intros b ->;exact Below.
- intros entry last v At _ T I O _ _ Body Own;destruct(Regions _ At T I O)as(Enc & Hash & Curve).
change(memory last a=memory s a);rewrite(public_recovery_regions_word entry last a v
(path_mapped _ _ _ _ M At) Enc Hash Curve Body);exact Own.
Qed.
End Qz1817.

Module Qz1818.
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
Import Qz15 Qz1d0 Qz248 Qz459 Qz1e Qz5ef Qz45e Qz45d Qz428 Qz462 Qz45c Qz45a Qz16e4 Qz102e Qz16e5 Qz351 Qz509 Qzb Qzf Qzd Qzb0 Qz9b Qz2e9 Qzc7 Qz2ef.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz427 Qz1d6.
Definition sender_cid_operand:exp 64:=match sender_body with Seq(panLang.Call _ _ [_;e;_]) _=>e|_=>Const(n2w 0)end.
Definition sender_recovery_call:prog 64:=panLang.Call(Some(None,None))(strlit "recover_sender_with_chain_id")
[Var Local(strlit "tx");sender_cid_operand;Var Local(strlit "sender")].
Definition after_sender_recovery:=match sender_body with Seq _ q=>q|_=>Skip end.
Example sender_call_layout:sender_body=Seq sender_recovery_call after_sender_recovery.
Proof. reflexivity. Qed.
Lemma sender_call_parameters (v c:panSem.v 64) (sender:word64) pc ls sh:
lookup_code guest_table(strlit "recover_sender_with_chain_id")[v;c;ValWord sender]=Some(pc,(ls,sh)) ->
pc=recovery_routine /\exists tx cid,FLOOKUP ls(strlit "tx")=Some(ValWord tx) /\
FLOOKUP ls(strlit "chain_id")=Some(ValWord cid) /\FLOOKUP ls(strlit "out20")=Some(ValWord sender).
Proof.
assert(D:FLOOKUP guest_table(strlit "recover_sender_with_chain_id")=Some([(strlit "tx",One);(strlit "chain_id",One);(strlit "out20",One)],(recovery_routine,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_&&_)%bool eqn:Check;[|discriminate].
intros[= -> <- _];apply Bool.andb_true_iff in Check as[_ Shapes];apply bool_decide_spec in Shapes.
inversion Shapes as[|x y xs ys V T];subst;inversion T as[|x y xs ys C End];subst.
destruct(shaped_one v(eq_sym V))as[tx ->];destruct(shaped_one c(eq_sym C))as[cid ->].
split;[reflexivity|exists tx,cid;repeat split;reflexivity].
Qed.
Import Qz9c9.
Theorem returning_sender_call_frames {F}(s t:state 64 F) sender:
code s=guest_table ->has_word s(strlit "sender")sender ->evaluate(sender_recovery_call,s)=(None,t) ->
exists en last rv tx cid,reached sender_recovery_call s recovery_routine en /\
evaluate(recovery_routine,en)=(Some(panSem.Return rv),last) /\
has_word en(strlit "tx")tx /\has_word en(strlit "chain_id")cid /\has_word en(strlit "out20")sender /\
globals en=globals s /\memory en=memory s /\memory t=memory last /\globals t=globals last.
Proof.
intros C Send E;destruct(ordinary_call_exit _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->).
assert(R:reached sender_recovery_call s pc (set_locals ls(dec_clock s))).
{ eapply reached_child;[apply reached_root|].
eapply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ E)]]. }
change(extra.OPT_MMAP(eval s)[Var Local(strlit "tx");sender_cid_operand;Var Local(strlit "sender")]=Some vs)in Args.
cbn [extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "sender"))=Some(ValWord sender))in Send;rewrite Send in Args.
destruct(eval s(Var Local(strlit "tx")))as[v|];[|discriminate];destruct(eval s sender_cid_operand)as[c|];[|discriminate];injection Args as <-.
rewrite C in Look;destruct(sender_call_parameters v c sender _ _ _ Look)as(-> & tx & cid & Tx & Id & Out).
exists (set_locals ls(dec_clock s)),mid,rv,tx,cid;split;[exact R|split;[exact Body|repeat split;first[assumption|reflexivity]]].
Qed.
End Qz1818.

Module Qz1819.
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
Import Qzd Qzf Qz1d0 Qzff3 Qz248 Qz2ef Qz1e Qzaf Qz7cd Qz7ca Qz5d5 Qz2be Qz96 Qz9b0 Qz1e2 Qz1e3 Qz15.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz3d6.
Definition generic_encoder_mark(p:prog 64):=match p with DecCall k _ f _ (DecCall l _ g _ _)=>
bool_decide(k=strlit "bound") && bool_decide(f=strlit "tx_encode_bound") && bool_decide(l=strlit "buf") && bool_decide(g=strlit "alloc")|_=>false end.
Import Qz7d2 Qz7b4 Qz5d6 Qz5d4 Qz1818 Qz427 Qz1816 Qz7d9 ProtectedGlobal Qz102e.
Example generic_encoder_outside_writers:forallb(excluded_entry generic_encoder_mark Qz5d5.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example sender_call_floor_check:output_tail_floor_check sender_recovery_call=true.
Proof. vm_compute;reflexivity. Qed.



Import Qz1a0 Qz9b.

Theorem reached_sender_encoder_regions_at_word {F}(start s t pk:state 64 F)lower hp a:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start sender_body s ->
evaluate(sender_recovery_call,s)=(None,t) ->lower<=clock t ->
heap_ptr_at s hp ->w2n a+8<=w2n hp ->w2n hp<=w2n heap_limit ->
reached sender_recovery_call s public_key_routine pk ->recovery_encoder_regions pk a.
Proof.
intros Map Base Releases Saved Recovery Run Time Heap Below Limit Visit u AtEncoding.
pose proof(reached_trans _ _ _ _ _ _ Visit AtEncoding)as Here.
assert(Call:reached Qz15.entry_call start sender_recovery_call s).
{ rewrite sender_call_layout in Recovery;eapply reached_child;[exact Recovery|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ Call Here)as At.
pose proof(reached_exit_clock _ _ _ _ Here)as End;rewrite Run in End;cbn[snd]in End.
assert(Arenas:guest_arenas u).
{ eapply(paired_source_arena generic_encoder_mark start u encoding_program lower);try eassumption;try reflexivity;
try solve[lia|vm_compute;reflexivity|intros tag;destruct tag;reflexivity|intros tag tail;destruct tag;reflexivity]. }
assert(Floor:pointer_property(above_floor(w2n a+8))s)by(exists hp;exact(conj Heap(conj Below Limit))).
destruct(observed_output_floor generic_encoder_mark sender_recovery_call s u encoding_program (w2n a+8)
generic_encoder_outside_writers (proj1(path_mapped _ _ _ _ Map Recovery)) sender_call_floor_check Floor Here eq_refl)
as(next & Ptr & Bound).
destruct Arenas as(cap & fp & sp & Pointers & Order).
rewrite(proj1 Pointers)in Ptr;injection Ptr as <-.
exists cap,fp,sp;exact(conj Pointers(conj Order(proj1 Bound))).
Qed.
End Qz1819.

Module Qz181a.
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
Import Qz15 Qz1d0 Qz248 Qz459 Qz1e Qz5ef Qz45e Qz45d Qz428 Qz462 Qz45c Qz45a Qz16e4 Qz102e Qz16e5 Qz351 Qz509 Qzb Qzf Qzd Qzb0 Qz9b Qz2e9 Qzc7 Qz2ef.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz427 Qz1d6.
Import Qz11 Qz1dd Qz33f Qz310 Qz1814 Qz1818 Qz1816 Qz96 Qz1e3.
Definition sponge_entry_mark(p:prog 64):=match p with
|Dec k One (Var Global g) (Seq(panLang.Call _ f _)(Dec i _ _ _))=>bool_decide(k=strlit "stp") && bool_decide(g=strlit "keccak_st") &&bool_decide(f=strlit "memzero")&&bool_decide(i=strlit "i")
|_=>false end.
Definition calls_keccak_name(f:funname):=bool_decide(f=strlit "keccak256").
Example checked_sponge_entry:origins_checked sponge_entry_mark no_origin calls_keccak_name /\sponge_entry_mark hash_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma sponge_entry_arguments (vs:list(panSem.v 64)) pc ls sh:
lookup_code guest_table(strlit "keccak256")vs=Some(pc,(ls,sh)) ->
exists n out,FLOOKUP ls(strlit "n")=Some(ValWord n) /\FLOOKUP ls(strlit "out")=Some(ValWord out).
Proof.
assert(D:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_&&_)%bool eqn:Check;[|discriminate].
intros[= _ <- _];apply Bool.andb_true_iff in Check as[_ Shapes];apply bool_decide_spec in Shapes.
destruct vs as[|v vs];inversion Shapes as[|x y xs ys V T];subst.
destruct vs as[|n vs];inversion T as[|x y xs ys N R];subst.
destruct vs as[|out vs];inversion R as[|x y xs ys O End];subst;inversion End;subst.
destruct(shaped_one n(eq_sym N))as[len ->];destruct(shaped_one out(eq_sym O))as[dst ->];exists len,dst;split;reflexivity.
Qed.
Theorem sender_hash_arguments {F}(s u:state 64 F):
code s=guest_table ->reached sender_recovery_call s hash_body u ->
exists dst n,has_word u(strlit "out")dst /\has_word u(strlit "n")n.
Proof.
intros C At;destruct checked_sponge_entry as((D & P) & Hit).
destruct(reached_incoming sponge_entry_mark no_origin calls_keccak_name D P sender_recovery_call s u hash_body C eq_refl eq_refl At Hit)
as(p & v & Seen & _ & [No|(f & args & ls & rt & Fn & _ & (vs & A & Look & _) & ->)]);[discriminate|].
unfold calls_keccak_name in Fn;apply bool_decide_spec in Fn;subst f;rewrite(path_code _ _ C _ _ Seen)in Look.
destruct(sponge_entry_arguments _ _ _ _ Look)as(n & out & N & O);exists out,n;exact(conj O N).
Qed.
Import Qz7ca.
End Qz181a.

Module Qz181b.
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
Import Qz15 Qz1d0 Qz248 Qz459 Qz1dd Qzf Qzd Qz9b Qzb0 Qzc7 Qzb Qz2ef Qz1ee Qz3d4 Qz1e2 Qz2e9 Qz427 Qz11 Qz509.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Lemma binding_before_observer {F} mark allow k sh f args b target (s dest:state 64 F):
forallb(excluded_entry mark allow)(functions guestAst)=true ->code s=guest_table ->
mark(DecCall k sh f args b)=false ->allow f=true ->mark target=true ->
reached(DecCall k sh f args b)s target dest ->
exists pc ls rt v z,Qz1d0.entry_call s f args pc ls rt /\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
let bound:=set_var k v(set_locals(locals s)z)in
child_run(DecCall k sh f args b)s b bound /\reached b bound target dest.
Proof.
intros Closed C Off Safe Hit Path;destruct(reach_first _ _ _ _ Path)as[(<- & <-)|(q & u & Edge & Tail)];[congruence|].
inversion Edge;subst.
- match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>
pose proof(excluded_body _ _ Closed _ _ _ _ _ _ C E Safe)as X;
pose proof(excluded_reach mark allow Closed _ _ _ _ (path_code _ _ C _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge)) X Tail)as No;congruence end.
- do 5 eexists;split;[eassumption|split;[eassumption|split;[exact Edge|exact Tail]]].
Qed.
Definition mark_alloc_calls(f:funname):=existsb(fun k=>bool_decide(f=strlit k))["heap_mark";"alloc";"trap_with"].
Theorem marked_buffer_before_observer {F} mark target key size tail (s dest:state 64 F) hp:
forallb(excluded_entry mark mark_alloc_calls)(functions guestAst)=true ->
mark(marked_buffer key size tail)=false ->mark(DecCall key One(strlit "alloc")[Const(n2w size)]tail)=false ->
mark target=true ->size<dimword 64 ->code s=guest_table ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
reached(marked_buffer key size tail)s target dest ->
exists u,reached(marked_buffer key size tail)s tail u /\reached tail u target dest /\
has_word u key hp /\w2n hp+size<=w2n(heap_next hp(n2w size))<=w2n heap_limit.
Proof.
intros Closed Off1 Off2 Hit Fit C Hp Top Path.
destruct(binding_before_observer _ _ _ _ _ _ _ _ _ _ Closed C Off1 eq_refl Hit Path)
as(pc & ls & rt & val & z & (args & A & L & _) & Run & Edge & Tail).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ C heap_mark_entry L)as ->.
destruct(encoding_return (set_locals ls(dec_clock s)) z (Var Global(strlit "heap_ptr")) hp val Hp Run)as(-> & ->).
lazymatch type of Tail with reached _ ?st _ _=>set(bound:=st)in * end.
destruct(binding_before_observer _ _ _ _ _ _ _ _ _ _ Closed (C:code bound=guest_table) Off2 eq_refl Hit Tail)
as(pc2 & ls2 & rt2 & v & mid & (vs & Args & Look & _) & Body & Edge2 & After).
change(Some[ValWord(n2w size)]=Some vs)in Args;injection Args as <-.
change(code s)with(code bound)in C;rewrite C in Look.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Look)as(w & V & Arg & ->);injection V as <-.
destruct(heap_alloc_return (set_locals ls2(dec_clock bound)) mid (n2w size) v C Arg Body)as(h & Name & Room & Cap & -> & Mem & G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord h))in Name;rewrite Hp in Name;injection Name as <-.
specialize(Room Top);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
eexists;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Edge]|exact Edge2]|split;[exact After|split;[|auto]]].
unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
Qed.
End Qz181b.

Module Qz181c.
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
Import Qz15 Qz1d0 Qz248 Qz459 Qz1e Qz5ef Qz45e Qz45d Qz428 Qz462 Qz45c Qz45a Qz16e4 Qz102e Qz16e5 Qz351 Qz509 Qzb Qzf Qzd Qzb0 Qz9b Qz2e9 Qzc7 Qz2ef.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz427 Qz1d6.
Import Qz11 Qz1dd Qz33f Qz310 Qz1814 Qz1818 Qz1816 Qz1e3.
Import Qz1e2 Qz3d4 Qz459 Qz248 Qz1ee Qz3da Qz96.
Import Qz181a Qz181b.
Definition nonhash_recovery_calls(f:funname):=existsb(fun k=>bool_decide(f=strlit k))
["access_list_payload_len";"alloc";"auth_list_payload_len";"auth_payload_len";"bit_length64";"bswap64";"digits_divmod";
"digits_len";"digits_to_u256";"div64by32";"divmnu";"ec_add_affine";"ec_double";"ec_is_infinity";
"ec_mul2";"ec_set_affine";"ec_set_infinity";"ec_to_affine";"fn_inv";"fn_mul";"fp_add";
"fp_inv";"fp_mul";"fp_neg";"fp_pow";"fp_reduce";"fp_sqr";"fp_sqrt";
"fp_sub";"heap_mark";"heap_release";"max";"memcpy";"mod_half";"mod_sub";
"modinv_bin";"mul64x64";"nlz32";"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";
"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_word_encoded_len";"rlp_write_header";"secp256k1_decompress_r";"secp256k1_recover";
"st_be32";"st_be64";"trap_with";"tx_encode_bound";"tx_encode_generic";"tx_put_access_list";"tx_put_authorizations";
"tx_put_blob_hashes";"tx_put_to";"tx_put_u256";"tx_u256_encoded_len";"u256_add";"u256_add_carry";"u256_bit";
"u256_bit_length";"u256_byte_length";"u256_divmod";"u256_eq";"u256_fits_word";"u256_from_be";"u256_gt";
"u256_is_zero";"u256_limb";"u256_lt";"u256_mod";"u256_mul_full";"u256_mulmod";"u256_sub";
"u256_to_be32";"u256_to_be_min";"u256_to_digits";"udivmod"].
Example nonhash_recovery_closed:forallb(excluded_entry sponge_entry_mark nonhash_recovery_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition signature_parameters:=function_body guestFn_signature_recovery_parameters.
Definition after_signature_parameters:=match public_key_hash_tail with DecCall _ _ _ _ q=>q|_=>Skip end.
Lemma signature_output_argument (v c:panSem.v 64)(hp:word64) pc ls rt:
lookup_code guest_table(strlit "signature_recovery_parameters")[v;c;ValWord hp]=Some(pc,(ls,rt)) ->
pc=signature_parameters /\FLOOKUP ls(strlit "out_hash")=Some(ValWord hp).
Proof.
assert(D:FLOOKUP guest_table(strlit "signature_recovery_parameters")=Some([(strlit "tx",One);(strlit "chain_id",One);(strlit "out_hash",One)],(signature_parameters,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite D;destruct(_&&_)%bool;[intros[= -> <- _]|discriminate];split;reflexivity.
Qed.
Theorem signing_buffer_origin {F}(en u:state 64 F) hp:
code en=guest_table ->FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n heap_limit ->
reached public_key_routine en hash_body u ->
exists entry,reached public_key_routine en signature_parameters entry /\reached signature_parameters entry hash_body u /\
has_word entry(strlit "out_hash")hp /\w2n hp+32<=w2n(heap_next hp(n2w 32))<=w2n heap_limit.
Proof.
intros C Hp Top At.
destruct(marked_buffer_before_observer sponge_entry_mark hash_body (strlit "h") 32 public_key_hash_tail en u hp
ltac:(vm_compute;reflexivity) eq_refl eq_refl eq_refl eq_refl C Hp Top At)as(s & Seen & Path & H & Fit).
pose proof(path_code _ _ C _ _ Seen)as Cs.
destruct(reach_first _ _ _ _ Path)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
change(child_run(DecCall(strlit "recid")One(strlit "signature_recovery_parameters")
[Var Local(strlit "tx");Var Local(strlit "chain_id");Var Local(strlit "h")]after_signature_parameters)s q t)in Edge.
inversion Edge;subst.
- match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Tick) end.
cbn [extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "h"))=Some(ValWord hp))in H;rewrite H in Args.
destruct(eval s(Var Local(strlit "tx")))as[v|];[|discriminate];destruct(eval s(Var Local(strlit "chain_id")))as[c|];[|discriminate];injection Args as <-.
rewrite Cs in Look;destruct(signature_output_argument v c hp _ _ _ Look)as(-> & Out).
eexists;split;[eapply reached_child;[exact Seen|exact Edge]|split;[exact Tail|exact(conj Out Fit)]].
- exfalso;pose proof(excluded_reach sponge_entry_mark nonhash_recovery_calls nonhash_recovery_closed _ _ _ _
(path_code _ _ Cs _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge))
(eq_refl:excludes_site sponge_entry_mark nonhash_recovery_calls after_signature_parameters=true) Tail)as No;discriminate No.
Qed.
End Qz181c.

Module Qz181d.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz15 Qz1d0 Qz248 Qz459 Qz1e Qz5ef Qz45e Qz45d Qz428 Qz462 Qz45c Qz45a Qz16e4 Qz102e Qz16e5 Qz351 Qz509 Qzb Qzf Qzd Qzb0 Qz9b Qz2e9 Qzc7 Qz2ef.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz427 Qz1d6.
Import Qz11 Qz1dd Qz33f Qz310 Qz1814 Qz1818 Qz1816.
Import Qz1e2 Qz3d4 Qz459 Qz248 Qz1ee Qz3da Qz96.
Import Qz8e Qz1e3 Qz509.
Section Trace.
Variables (target stop:prog 64->bool) (allow:funname->bool) (key:mlstring).
Fixpoint trace_local(p:prog 64):bool:=
if stop p then true else if target p then false else if excludes_site target allow p then true else
match p with
|Seq a b=>trace_local a &&framed key a &&trace_local b
|If _ a b=>trace_local a &&trace_local b
|Dec k _ _ b=>negb(bool_decide(key=k))&&trace_local b
|DecCall k _ f _ b=>allow f &&negb(bool_decide(key=k))&&trace_local b
|_=>false end.
Context {F:Type} (dst:prog 64)(last:state 64 F)(value:v 64).
Hypothesis Closed:forallb(excluded_entry target allow)(functions guestAst)=true.
Hypothesis Hit:target dst=true.
Definition traced_value p s:=exists q u,stop q=true /\reached p s q u /\reached q u dst last /\FLOOKUP(locals u)key=Some value.
Lemma trace_value_lift p s q u:child_run p s q u ->traced_value q u ->traced_value p s.
Proof. intros Edge (b & t & S & At & To & K);exists b,t;split;[exact S|split;[eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact At]|auto]]. Qed.
Lemma trace_value_sound p s:code s=guest_table ->trace_local p=true ->FLOOKUP(locals s)key=Some value ->reached p s dst last ->traced_value p s.
Proof.
revert s;induction p;intros s0 C Check K Path;cbn [trace_local]in Check;
lazymatch type of Path with reached ?src _ _ _=>destruct(stop src)eqn:S;[exists src,s0;split;[exact S|split;[apply reached_root|auto]]|];
destruct(target src)eqn:T;[discriminate Check|];destruct(excludes_site target allow src)eqn:Ex;
[pose proof(excluded_reach _ _ Closed _ _ _ _ C Ex Path);congruence|]end;try discriminate Check.
all:destruct(reach_first _ _ _ _ Path)as[(Eq & _)|(q & u & Edge & Tail)];[rewrite Eq in T;congruence|];
apply(trace_value_lift _ _ _ _ Edge);pose proof(child_code _ _ _ _ C Edge)as Cu.
- apply andb_true_iff in Check as[Diff B];inversion Edge;subst;apply IHp;try assumption.
change(FLOOKUP(locals s0 |+ (m,val))key=Some value);rewrite(slot_update_unequal _ _ _ _ Diff);exact K.
- apply andb_true_iff in Check as[A Right];apply andb_true_iff in A as[Left Fr];inversion Edge;subst.
+ apply IHp1;assumption.
+ apply IHp2;try assumption;erewrite framed_sound;[exact K|exact Fr|eassumption|exact Logic.I].
- apply andb_true_iff in Check as[A B];inversion Edge;subst.
match goal with |- traced_value (if ?cond then _ else _) _=>destruct cond;[apply IHp1|apply IHp2];assumption end.
- apply andb_true_iff in Check as[A B];apply andb_true_iff in A as[Safe Diff];inversion Edge;subst.
+ match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body _ _ Closed _ _ _ _ _ _ C E Safe)as X;
pose proof(excluded_reach _ _ Closed _ _ _ _ Cu X Tail)as No;congruence end.
+ apply IHp;try assumption;change(FLOOKUP(locals s0 |+ (m,val))key=Some value);rewrite(slot_update_unequal _ _ _ _ Diff);exact K.
Qed.
End Trace.

Section WordTrace.
Variables (target stop:prog 64->bool) (allow:funname->bool) (key:mlstring).
Context {F:Type} (dst:prog 64)(last:state 64 F)(w:word64).
Definition traced_local :=traced_value stop key dst last (ValWord w).


Hypothesis Closed:forallb(excluded_entry target allow)(functions guestAst)=true.
Hypothesis Hit:target dst=true.
Lemma trace_local_sound p s:code s=guest_table ->trace_local target stop allow key p=true ->
has_word s key w ->reached p s dst last ->traced_local p s.
Proof. exact(trace_value_sound target stop allow key dst last (ValWord w) Closed Hit p s). Qed.
End WordTrace.
End Qz181d.

Module Qz181e.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz15 Qz1d0 Qz248 Qz459 Qz1e Qz5ef Qz45e Qz45d Qz428 Qz462 Qz45c Qz45a Qz16e4 Qz102e Qz16e5 Qz351 Qz509 Qzb Qzf Qzd Qzb0 Qz9b Qz2e9 Qzc7 Qz2ef.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz427 Qz1d6.
Import Qz11 Qz1dd Qz33f Qz310 Qz1814 Qz1818 Qz1816 Qz1e3.
Import Qz1e2 Qz3d4 Qz459 Qz248 Qz1ee Qz3da Qz96.
Import list.
Lemma evaluated_last_local {F}(s:state 64 F) args k (w:word64) vs:
has_word s k w ->extra.OPT_MMAP(eval s)(args++[Var Local k])=Some vs ->
exists us,vs=us++[ValWord w] /\List.length us=List.length args.
Proof.
intros K;revert vs;induction args as[|a rest IH];intros vs Args;cbn [app extra.OPT_MMAP]in Args.
- change(eval s(Var Local k)=Some(ValWord w))in K;rewrite K in Args;injection Args as <-;exists [];auto.
- destruct(eval s a)as[v|]eqn:A;[|discriminate];destruct(extra.OPT_MMAP(eval s)(rest++[Var Local k]))as[z|]eqn:R;[|discriminate].
injection Args as <-;destruct(IH z eq_refl)as(us & -> & N);exists(v::us);cbn;auto.
Qed.
Lemma last_parameter_lookup (ps:list(varname*shape))(us:list(panSem.v 64)) k sh v fm:
List.length ps=List.length us ->
FLOOKUP(FUPDATE_LIST fm(ZIP(MAP fst(ps++[(k,sh)]),us++[v])))k=Some v.
Proof.
revert us fm;induction ps as[|[n t] ps IH];intros [|u us] fm E;try discriminate E.
- change(FLOOKUP(fm |+ (k,v))k=Some v);rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
- apply(IH us (fm |+ (n,u)));cbn in E;lia.
Qed.
Definition plain_forward (discard:bool) f args:prog 64:=panLang.Call(if discard then Some(None,None)else None)f args.
Lemma last_local_at_callee {F}(s dest:state 64 F) discard f args key (w:word64) target ps k body rt:
code s=guest_table ->has_word s key w ->List.length ps=List.length args ->
FLOOKUP guest_table f=Some(ps++[(k,One)],(body,rt)) ->
plain_forward discard f (args++[Var Local key])<>target ->
reached(plain_forward discard f (args++[Var Local key]))s target dest ->
exists en,reached body en target dest /\has_word en k w /\code en=guest_table.
Proof.
intros C K Len Fn Ne Path;destruct(reach_first _ _ _ _ Path)as[(E & _)|(q & u & Edge & Tail)];[contradiction|].
assert(Ent:exists ls rt',Qz1d0.entry_call s f (args++[Var Local key]) q ls rt' /\u=set_locals ls(dec_clock s)).
{ destruct discard;inversion Edge;subst;eauto. }
destruct Ent as(ls & sh & (vs & Args & Look & _) & ->).
destruct(evaluated_last_local s args key w vs K Args)as(us & -> & N).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate].
eexists;split;[exact Tail|split;[apply last_parameter_lookup;lia|exact C]].
Qed.
End Qz181e.

Module Qz181f.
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
Import Qz15 Qz1d0 Qz248 Qz459 Qz1e Qz5ef Qz45e Qz45d Qz428 Qz462 Qz45c Qz45a Qz16e4 Qz102e Qz16e5 Qz351 Qz509 Qzb Qzf Qzd Qzb0 Qz9b Qz2e9 Qzc7 Qz2ef.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz427 Qz1d6.
Import Qz11 Qz1dd Qz33f Qz310 Qz1814 Qz1818 Qz1816 Qz1e3.
Import Qz1e2 Qz3d4 Qz459 Qz248 Qz1ee Qz3da Qz96.
Import Qz181a Qz181b.
Import Qz181c Qz181d Qz181e Qz8e.
Inductive signing_variant:=Signpre155|Sign155|Sign2930|Sign1559|Sign4844|Sign7702.
Definition signing_variants:=[Signpre155;Sign155;Sign2930;Sign1559;Sign4844;Sign7702].
Definition signing_name k:=strlit(match k with |Signpre155=> "signing_hash_pre155" |Sign155=> "signing_hash_155" |Sign2930=> "signing_hash_2930" |Sign1559=> "signing_hash_1559" |Sign4844=> "signing_hash_4844" |Sign7702=> "signing_hash_7702" end).
Definition signing_body k:=function_body(match k with |Signpre155=>guestFn_signing_hash_pre155 |Sign155=>guestFn_signing_hash_155 |Sign2930=>guestFn_signing_hash_2930 |Sign1559=>guestFn_signing_hash_1559 |Sign4844=>guestFn_signing_hash_4844 |Sign7702=>guestFn_signing_hash_7702 end).
Definition variant_args k:list(exp 64):=match k with Sign155=>[local_arg "tx";local_arg "chain_id"]|_=>[local_arg "tx"]end.
Definition variant_params k:=match k with Sign155=>[(strlit "tx",One);(strlit "chain_id",One)]|_=>[(strlit "tx",One)]end.
Definition signing_call k:=plain_forward true(signing_name k)(variant_args k++[local_arg "out_hash"]).
Definition matches_signing_call (p:prog 64) k:=match p with
|panLang.Call(Some(None,None)) f [Var Local x;Var Local o]=>match k with Sign155=>false|_=>
bool_decide((f,x,o)=(signing_name k,strlit "tx",strlit "out_hash"))end
|panLang.Call(Some(None,None)) f [Var Local x;Var Local c;Var Local o]=>match k with Sign155=>
bool_decide((f,x,c,o)=(signing_name k,strlit "tx",strlit "chain_id",strlit "out_hash"))|_=>false end
|_=>false end.
Definition observes_signing_call(p:prog 64):=existsb(matches_signing_call p)signing_variants.
Definition signing_mode_body:=function_body guestFn_tx_signing_hash_mode.
Definition mode_args k:list(exp 64):=[local_arg "tx";Const(n2w(match k with Sign155=>2|_=>1 end));
match k with Sign155=>local_arg "chain_id"|_=>Const(n2w 0)end].
Definition mode_parameters:=[(strlit "tx",One);(strlit "mode",One);(strlit "chain_id",One)].
Definition hash_args:list(exp 64):=[RField 0(local_arg "e");RField 1(local_arg "e")].
Definition signing_hash_call:=plain_forward true(strlit "keccak256")(hash_args++[local_arg "out"]).
Definition observes_signing_hash(p:prog 64):=match p with
|panLang.Call(Some(None,None)) f [RField i(Var Local x);RField j(Var Local y);Var Local o]=>
bool_decide((f,i,x,j,y,o)=(strlit "keccak256",0,strlit "e",1,strlit "e",strlit "out"))
|_=>false end.
Example signing_argument_routes:
trace_local sponge_entry_mark observes_signing_call nonhash_recovery_calls (strlit "out_hash") signature_parameters=true /\
trace_local sponge_entry_mark observes_signing_hash nonhash_recovery_calls (strlit "out") signing_mode_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma signing_call_selected p:observes_signing_call p=true ->exists k,p=signing_call k.
Proof.
unfold observes_signing_call;intros Found;apply existsb_exists in Found as(k & _ & Found);exists k.
destruct k;unfold matches_signing_call in Found;
repeat match type of Found with context[match ?v with _=>_ end]=>destruct v;try discriminate Found end;
apply bool_decide_spec in Found;inversion Found;subst;reflexivity.
Qed.
Lemma signing_hash_selected p:observes_signing_hash p=true ->p=signing_hash_call.
Proof.
unfold observes_signing_hash;repeat match goal with |-context[match ?v with _=>_ end]=>destruct v;try discriminate end.
intro Found;apply bool_decide_spec in Found;injection Found as -> -> -> -> -> ->;reflexivity.
Qed.
Definition inner_sponge_calls(f:funname):=existsb(fun k=>bool_decide(f=strlit k))["keccak_absorb_block";"keccak_f1600";"memcpy";"memzero"].
Lemma sponge_same_entry {F}(en u:state 64 F):
code en=guest_table ->reached hash_body en hash_body u ->u=en.
Proof.
intros C At;destruct(reach_first _ _ _ _ At)as[(_ & <-)|(q & t & Edge & Tail)];[reflexivity|].
set(rest:=match hash_body with Dec _ _ _ b=>b|_=>Skip end).
change(child_run(Dec(strlit "stp")One(Var Global(strlit "keccak_st"))rest)en q t)in Edge;inversion Edge;subst.
pose proof(excluded_reach sponge_entry_mark inner_sponge_calls ltac:(vm_compute;reflexivity) rest _ hash_body u
(path_code _ _ C _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge)) eq_refl Tail)as No;discriminate No.
Qed.
Theorem signing_hash_uses_buffer {F}(en u:state 64 F) hp:code en=guest_table ->has_word en(strlit "out_hash")hp ->
reached signature_parameters en hash_body u ->has_word u(strlit "out")hp.
Proof.
intros C Out At;destruct signing_argument_routes as(Variants & Hash).
destruct(trace_local_sound _ _ _ _ _ _ _ nonhash_recovery_closed (eq_refl:sponge_entry_mark hash_body=true) _ _ C Variants Out At)
as(p & caller & Choice & Site & To & Bound);destruct(signing_call_selected p Choice)as(k & ->).
pose proof(path_code _ _ C _ _ Site)as C1.
destruct(last_local_at_callee caller u true(signing_name k)(variant_args k)(strlit "out_hash")hp hash_body
(variant_params k)(strlit "out")(signing_body k)One C1 Bound ltac:(destruct k;reflexivity)
ltac:(destruct k;vm_compute;reflexivity) ltac:(discriminate) To)as(wrapper & W & H & Cw).
assert(Route:signing_body k=plain_forward false(strlit "tx_signing_hash_mode")(mode_args k++[local_arg "out"]))by(destruct k;reflexivity).
rewrite Route in W.
destruct(last_local_at_callee wrapper u false(strlit "tx_signing_hash_mode")(mode_args k)(strlit "out")hp hash_body
mode_parameters(strlit "out")signing_mode_body One Cw H eq_refl ltac:(vm_compute;reflexivity) ltac:(discriminate) W)
as(mode & R & O & Cm).
destruct(trace_local_sound _ _ _ _ _ _ _ nonhash_recovery_closed (eq_refl:sponge_entry_mark hash_body=true) _ _ Cm Hash O R)as(q & call & Mark & Where & Go & V).
apply signing_hash_selected in Mark;subst q.
destruct(last_local_at_callee call u true(strlit "keccak256")hash_args(strlit "out")hp hash_body
[(strlit "p",One);(strlit "n",One)](strlit "out")hash_body One(path_code _ _ Cm _ _ Where) V eq_refl
ltac:(vm_compute;reflexivity) ltac:(discriminate) Go)as(entry & E & Dst & Ce).
rewrite(sponge_same_entry entry u Ce E);exact Dst.
Qed.
End Qz181f.

Module Qz1820.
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
Import Qz15 Qz1d0 Qz248 Qz459 Qz1e Qz5ef Qz45e Qz45d Qz428 Qz462 Qz45c Qz45a Qz16e4 Qz102e Qz16e5 Qz351 Qz509 Qzb Qzf Qzd Qzb0 Qz9b Qz2e9 Qzc7 Qz2ef.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz1d6.
Import Qz1814 Qz1817 Qz1816 Qz1818 Qz7ca Qz7cd Qz96 Qz1e3 Qz427.
Import Qz1819 Qz24e Qz4b6 Qzff3 Qz257 ProtectedGlobal.
Import Qz181f Qz181c Qz181a Qz1dd Qz7d2 Qz7b4 Qz5d6 Qz5d4 Qz5d5 Qz248.
Definition public_buffer_mark(p:prog 64):=match p with DecCall _ _ f [] (DecCall k _ g _ _)=>
bool_decide(f=strlit "heap_mark")&&bool_decide(k=strlit "h")&&bool_decide(g=strlit "alloc")|_=>false end.
Example public_buffer_outside_writers:forallb(excluded_entry public_buffer_mark Qz5d5.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.






Import Qz11 Qz1a0 Qz9b.

Theorem initialized_signing_buffer_at_word {F}(start s pk:state 64 F)hp a:
mapped start ->base_addr start=n2w sourceBase ->
reached Qz15.entry_call start sender_body s ->
heap_ptr_at s hp ->w2n a+8<=w2n hp<=w2n heap_limit ->w2n sponge_frontier<=w2n a ->
reached sender_recovery_call s public_key_routine pk ->recovery_hash_regions pk a.
Proof.
intros Map Base Seen Heap (Below & Limit) Above Public u At.
pose proof(proj1(path_mapped _ _ _ _ Map Seen))as Code.
pose proof(reached_trans _ _ _ _ _ _ Public At)as Here.
destruct(sender_hash_arguments s u Code Here)as(dst & n & Dst & Len).
assert(Floor:pointer_property(above_floor(w2n a+8))s)by(exists hp;exact(conj Heap(conj Below Limit))).
destruct(observed_output_floor public_buffer_mark sender_recovery_call s pk public_key_routine (w2n a+8)
public_buffer_outside_writers Code sender_call_floor_check Floor Public eq_refl)as(buf & Buf & Gap & Fit).
pose proof(path_code _ _ Code _ _ Public)as Cp.
destruct(signing_buffer_origin pk u buf Cp Buf Fit At)as(entry & From & To & Out & Size).
pose proof(signing_hash_uses_buffer entry u buf (path_code _ _ Cp _ _ From)Out To)as Same.
unfold has_word in Dst,Same;rewrite Dst in Same;injection Same as <-.
assert(Layout:keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier).
{ destruct(recover_route _ _ _ _ start s recovery_sender_route (proj1 Map)Seen)
as(alloc & Visit & p & ready & [= <-] & Edge & _ & <-).
eapply(sender_descendant_sponge start alloc u hash_body Map Base Visit);eapply reached_trans;[|exact Here].
eapply reached_child;[eapply reached_child;[apply reached_root|exact Edge]|rewrite sender_call_layout;apply seq_left_run]. }
exists sponge_state_address,sponge_pad_address,sponge_frontier,dst,n;split;[exact Layout|].
split;[exact Above|split;[exact Dst|split;[exact Len|]]].
pose proof(w2n_lt(heap_next dst(n2w 32)));lia.
Qed.
End Qz1820.

Module Qz1821.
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
Import Qz15 Qz1d0 Qz248 Qz459 Qz1dd Qzf Qzd Qz9b Qzb0 Qzc7 Qzb Qz2ef Qz1ee Qz3d4 Qz1e2 Qz2e9 Qz427 Qz11 Qz509 Qz181b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz110d Qz351 Qz16e9 Qz7d2 Qz5d4 Qz5d6 Qz7b4 Qz5d5 Qz1e Qz15.
Theorem reached_allocated_slot {F} root ds mark alloc_mark key size tail goal(start initial last:state 64 F) low:
let site:=DecCall key One(strlit "alloc")[Const(n2w size)]tail in
unique_route(binding_tail::ds)mark site goal ->route_root_checks(binding_tail::ds)mark root=true ->
branch_slot_route key ds tail=true ->alloc_mark site=true ->
forallb(excluded_entry alloc_mark Qz5d5.writer_family)(functions guestAst)=true ->
output_tail_floor_check root=true ->size<dimword 64 ->code start=guest_table ->
reached Qz15.entry_call start root initial ->pointer_property(above_floor low)initial ->reached root initial goal last ->
exists b,has_word last key b /\low<=w2n b /\w2n b+size<=w2n heap_limit.
Proof.
intros site U Safe Slot Sel Closed Check Fit C Begin Floor At.
destruct(recover_relative_route _ _ _ _ _ _ _ _ U Safe C Begin At)as(s & Seen & q & u & D & E & Tail).
change(Some tail=Some q)in D;injection D as <-.
pose proof(path_code _ _ C _ _ Begin)as Ci;pose proof(path_code _ _ Ci _ _ Seen)as Cs.
destruct(observed_output_floor alloc_mark root initial s site low Closed Ci Check Floor Seen Sel)as(b & Hp & Low & High).
destruct(installed_binding_edge _ _ _ _ _ _ _ _ _ _ U Cs E)as(pc & ls & rt & val & t & (vs & Args & Look & _) & Run & En).
change(Some[ValWord(n2w size)]=Some vs)in Args;injection Args as <-.
rewrite Cs in Look;destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields Look)as(w & V & Arg & ->);injection V as <-.
destruct(heap_alloc_return (set_locals ls(dec_clock s)) t (n2w size) val Cs Arg Run)as(h & Name & Room & Cap & -> & Mem & G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord h))in Name;rewrite Hp in Name;injection Name as <-.
specialize(Room High);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
exists b;split;[|lia]. unfold has_word;rewrite(branch_lexical_slot _ _ _ _ _ _ _ (proj2 U) Slot (child_code _ _ _ _ Cs E) Tail),En.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
Qed.
End Qz1821.

Module Qz1822.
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
Import Qz15 Qz1d0 Qz248 Qz459 Qz1dd Qzf Qzd Qz9b Qzb0 Qzc7 Qzb Qz2ef Qz1ee Qz3d4 Qz1e2 Qz2e9 Qz427 Qz11 Qz509 Qz181b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz110d Qz351 Qz16e9 Qz7d2 Qz5d4 Qz5d6 Qz7b4 Qz5d5 Qz1e Qz15.
Import Qz1821 Qz1818 Qz16e0 Qz34e Qz310 Qz30f Qz342 Qz1e3 Qzcc5 Qz1d4.
Import Qz16eb Qz8d0 Qz16df.
Inductive point_use:=multiply_out|normalize_out|normalize_sum.
Definition point_key(k:point_use):=strlit(match k with normalize_sum=>"sum"|_=>"pq" end).
Definition point_input(k:point_use):=strlit(match k with multiply_out=>"out"|_=>"pt" end).
Definition point_target(k:point_use):=strlit(match k with multiply_out=>"ec_mul2"|_=>"ec_to_affine" end).
Definition point_root(k:point_use):=match k with normalize_sum=>function_body guestFn_ec_mul2|_=>curve_recovery end.
Definition point_alloc_tail k:=match find_binding(point_key k)(point_root k) with Some(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition point_use_mark k(p:prog 64):=match p with
|panLang.Call _ f(Var Local x::_ )|DecCall _ _ f(Var Local x::_) _=>bool_decide(f=point_target k /\x=point_key k)|_=>false end.
Definition point_alloc_mark k(p:prog 64):=match p with DecCall x _ f _ _=>bool_decide(f=strlit "alloc" /\x=point_key k)|_=>false end.
Definition point_use_route k:=List.hd [](lexical_paths(point_use_mark k)(point_alloc_tail k)).
Definition point_use_site k:=lexical_at(point_use_route k)(point_alloc_tail k).
Example point_use_routes k:
unique_route(binding_tail::point_use_route k)(point_use_mark k)(DecCall(point_key k) One(strlit "alloc")[Const(n2w 96)](point_alloc_tail k))(point_use_site k) /\
route_root_checks(binding_tail::point_use_route k)(point_use_mark k)sender_recovery_call=true /\
branch_slot_route(point_key k)(point_use_route k)(point_alloc_tail k)=true /\
forallb(excluded_entry(point_alloc_mark k)Qz5d5.writer_family)(functions guestAst)=true.
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Theorem reached_point_pointer {F} k(start s u:state 64 F) low:code start=guest_table ->
reached Qz15.entry_call start sender_recovery_call s ->pointer_property(above_floor low)s ->
reached sender_recovery_call s(point_use_site k)u ->exists b,has_word u(point_key k)b /\low<=w2n b /\w2n b+96<=w2n heap_limit.
Proof.
intros C Root Floor At;destruct(point_use_routes k)as(U & Safe & Slot & Closed).
eapply(reached_allocated_slot sender_recovery_call (point_use_route k)(point_use_mark k)(point_alloc_mark k)(point_key k)
96(point_alloc_tail k)(point_use_site k)start s u low U Safe Slot);try eassumption;try reflexivity.
- destruct k;reflexivity.
Qed.
End Qz1822.

Module Qz1823.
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
Import Qz15 Qz1d0 Qz248 Qz459 Qz1dd Qzf Qzd Qz9b Qzb0 Qzc7 Qzb Qz2ef Qz1ee Qz3d4 Qz1e2 Qz2e9 Qz427 Qz11 Qz509 Qz181b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz110d Qz351 Qz16e9 Qz7d2 Qz5d4 Qz5d6 Qz7b4 Qz5d5 Qz1e Qz15.
Import Qz1821 Qz1818 Qz16e0 Qz34e Qz310 Qz30f Qz342 Qz1e3 Qzcc5 Qz1d4.
Import Qz16eb Qz8d0 Qz16df.
Import Qz1822.
Import list.
Lemma later_parameters_frame (names:list varname)(args:list(panSem.v 64)) tab k:
forallb(fun x=>negb(bool_decide(x=k)))names=true ->FLOOKUP(tab |++ ZIP(names,args))k=FLOOKUP tab k.
Proof.
revert args tab;induction names as[|x names IH];intros [|v vs] tab Good;try reflexivity.
apply andb_true_iff in Good as[Diff Rest];change(FLOOKUP((tab |+ (x,v)) |++ ZIP(names,vs))k=FLOOKUP tab k).
rewrite(IH vs _ Rest),FLOOKUP_UPDATE;destruct(decide(x=k))as[E|E];[assert(B:bool_decide(x=k)=true)by(apply bool_decide_spec;exact E);rewrite B in Diff;discriminate|reflexivity].
Qed.
Lemma forwarded_first_word {F}(s:state 64 F) f arg rest k (b:word64) ps sh body rt pc ls r:
code s=guest_table ->eval s arg=Some(ValWord b) ->forallb(fun x=>negb(bool_decide(x=k)))(List.map fst ps)=true ->
FLOOKUP guest_table f=Some((k,sh)::ps,(body,rt)) ->Qz1d0.entry_call s f(arg::rest)pc ls r ->
has_word(set_locals ls(dec_clock s))k b.
Proof.
intros C V Fresh D (vs & A & L & _);cbn[OPT_MMAP]in A;rewrite V in A;destruct(OPT_MMAP(eval s)rest)as[vals|];[injection A as <-|discriminate].
rewrite C in L;destruct(point_dispatch _ _ _ _ D _ _ _ _ L)as(_ & ->);unfold has_word.
change(FLOOKUP((FEMPTY |+ (k,ValWord b)) |++ ZIP(List.map fst ps,vals))k=Some(ValWord b));rewrite later_parameters_frame by exact Fresh;rewrite FLOOKUP_UPDATE;destruct(decide(k=k));congruence.
Qed.
Definition point_body wide:=if wide:bool then function_body guestFn_ec_mul2 else function_body guestFn_ec_to_affine.
Definition point_formal wide:=strlit(if wide:bool then "out" else "pt").
Definition point_name wide:=strlit(if wide:bool then "ec_mul2" else "ec_to_affine").
Definition point_header wide(p:prog 64):=if wide:bool then match p with
|Seq(panLang.Call _ f [Var Local k])(DecCall d _ g _ _)=>bool_decide(f=strlit "ec_set_infinity" /\k=strlit "out" /\d=strlit "len1" /\g=strlit "u256_bit_length")|_=>false end
else match p with Dec k _(panLang.Load _ (Op asm.Add[Var Local n;Const w]))(DecCall d _ g _ (Seq _ (DecCall _ _ inv _ _)))=>bool_decide(inv=strlit "fp_inv" /\k=strlit "z" /\n=strlit "pt" /\w=n2w 64 /\d=strlit "zz" /\g=strlit "u256_is_zero")|_=>false end.
Definition point_decl_mark wide(p:prog 64):=point_header wide p.
Definition calls_point wide(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=point_name wide)|_=>false end.
Example point_body_origins wide:
forallb(declaration_origin(point_decl_mark wide)(fun f=>bool_decide(f=point_name wide)))(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent(point_decl_mark wide)(fun _=>false))(fun _=>true))(functions guestAst)=true /\
guest_sites(calls_point wide)sender_recovery_call=(if wide then [point_use_site multiply_out] else [point_use_site normalize_sum;point_use_site normalize_out]).
Proof. destruct wide;vm_compute;repeat split;reflexivity. Qed.
Definition multiparameters:=[(strlit "k1",Comb[One;One;One;One]);(strlit "ax",Comb[One;One;One;One]);(strlit "ay",Comb[One;One;One;One]);
(strlit "k2",Comb[One;One;One;One]);(strlit "bx",Comb[One;One;One;One]);(strlit "by",Comb[One;One;One;One])].
Lemma entered_point_pointer {F} k(s:state 64 F)args ls rt b:
code s=guest_table ->has_word s(point_key k)b ->calls_here(point_use_site k)(point_target k)args ->
Qz1d0.entry_call s(point_target k)args(point_body(match k with multiply_out=>true|_=>false end))ls rt ->
has_word(set_locals ls(dec_clock s))(point_input k)b.
Proof.
intros C H Call Ent;destruct k;destruct Call as[_ <-].
- eapply(forwarded_first_word s (strlit "ec_mul2")(Var Local(strlit "pq")) _ _ _ multiparameters One (function_body guestFn_ec_mul2) One);[exact C|exact H|reflexivity|vm_compute;reflexivity|exact Ent].
- eapply(forwarded_first_word s (strlit "ec_to_affine")(Var Local(strlit "pq")) _ _ _ [] One (function_body guestFn_ec_to_affine) One);[exact C|exact H|reflexivity|vm_compute;reflexivity|exact Ent].
- eapply(forwarded_first_word s (strlit "ec_to_affine")(Var Local(strlit "sum")) _ _ _ [] One (function_body guestFn_ec_to_affine) One);[exact C|exact H|reflexivity|vm_compute;reflexivity|exact Ent].
Qed.
Theorem point_entry_region {F}wide(start s u:state 64 F)low:code start=guest_table ->
reached Qz15.entry_call start sender_recovery_call s ->pointer_property(above_floor low)s ->
reached sender_recovery_call s(point_body wide)u ->
exists b,has_word u(point_formal wide)b /\low<=w2n b /\w2n b+96<=w2n heap_limit.
Proof.
intros C Root Floor At;pose proof(path_code _ _ C _ _ Root)as Cs;destruct(point_body_origins wide)as(D & Parents & Sites).
destruct(reached_incoming(point_decl_mark wide)(fun _=>false)(fun f=>bool_decide(f=point_name wide))D Parents sender_recovery_call s u (point_body wide) Cs
ltac:(destruct wide;reflexivity) ltac:(destruct wide;reflexivity) At ltac:(destruct wide;vm_compute;reflexivity))
as(p & st & Site & _ & [Bad|(f & args & ls & rt & Name & Call & Ent & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;assert(Mk:calls_point wide p=true).
{ destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];cbn[calls_point];apply bool_decide_spec;reflexivity. }
pose proof(reached_selected _ _ _ _ _ Cs Site Mk)as In;rewrite Sites in In;destruct wide;[destruct In as[<-|[]]|destruct In as[<-|[<-|[]]]].
all:lazymatch type of Site with reached _ _ (point_use_site ?k) _=>
destruct(reached_point_pointer k start s st low C Root Floor Site)as(b & Hb & L & H);
exists b;split;[exact(entered_point_pointer k st args ls rt b (path_code _ _ Cs _ _ Site) Hb Call Ent)|auto]end.
Qed.
End Qz1823.

Module Qz1824.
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
Import Qz15 Qz1d0 Qz248 Qz459 Qz1dd Qzf Qzd Qz9b Qzb0 Qzc7 Qzb Qz2ef Qz1ee Qz3d4 Qz1e2 Qz2e9 Qz427 Qz11 Qz509 Qz181b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz110d Qz351 Qz16e9 Qz7d2 Qz5d4 Qz5d6 Qz7b4 Qz5d5 Qz1e Qz15.
Import Qz1821 Qz1818 Qz16e0 Qz34e Qz310 Qz30f Qz342 Qz1e3 Qzcc5 Qz1d4.
Definition decompress_call:=match find_binding(strlit "okr")curve_recovery with Some b=>b|None=>Skip end.
Definition decompress_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "secp256k1_decompress_r")|_=>false end.
Definition pr_alloc_mark(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "pr" /\f=strlit "alloc")|_=>false end.
Definition decompressor_entry(p:prog 64):=match p with Dec k _ (Var Local x) _=>bool_decide(k=strlit "x" /\x=strlit "r")|_=>false end.
Definition decompress_name(f:funname):=bool_decide(f=strlit "secp256k1_decompress_r").
Example decompressor_sites:
unique_route[binding_tail]decompress_mark(DecCall(strlit "pr")One(strlit "alloc")[Const(n2w 96)]decompress_call)decompress_call /\
forallb(excluded_entry pr_alloc_mark Qz5d5.writer_family)(functions guestAst)=true /\
forallb(declaration_origin decompressor_entry decompress_name)(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent decompressor_entry(fun _=>false))(fun _=>true))(functions guestAst)=true /\
guest_sites decompress_mark sender_recovery_call=[decompress_call].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition decompress_caller(p:prog 64):=match p with DecCall _ _ f _ _|panLang.Call _ f _=>decompress_name f|_=>false end.
Example all_decompress_callers:guest_sites decompress_caller sender_recovery_call=[decompress_call].
Proof. vm_compute;reflexivity. Qed.
Lemma decompressor_out {F}(s:state 64 F) args ls rt b:
code s=guest_table ->has_word s(strlit "pr")b ->calls_here decompress_call(strlit "secp256k1_decompress_r")args ->
Qz1d0.entry_call s(strlit "secp256k1_decompress_r")args(function_body guestFn_secp256k1_decompress_r)ls rt ->
has_word(set_locals ls(dec_clock s))(strlit "out")b.
Proof.
intros C P Call (vs & Args & Look & _).
change(strlit "secp256k1_decompress_r"=strlit "secp256k1_decompress_r" /\[Var Local(strlit "r");Var Local(strlit "recid");Var Local(strlit "pr")]=args)in Call.
destruct Call as[_ <-];cbn[OPT_MMAP eval]in Args;unfold has_word in P;rewrite P in Args.
destruct(FLOOKUP(locals s)(strlit "r"));[|discriminate Args];destruct(FLOOKUP(locals s)(strlit "recid"));[injection Args as <-|discriminate Args].
assert(D:FLOOKUP guest_table(strlit "secp256k1_decompress_r")=Some([(strlit "r",Comb[One;One;One;One]);(strlit "recid",One);(strlit "out",One)],(function_body guestFn_secp256k1_decompress_r,One)))by(vm_compute;reflexivity).
rewrite C in Look;destruct(point_dispatch _ _ _ _ D _ _ _ _ Look)as(_ & ->);reflexivity.
Qed.
Theorem reached_decompression_output {F}(start s u:state 64 F) low:code start=guest_table ->
reached Qz15.entry_call start sender_recovery_call s ->pointer_property(above_floor low)s ->
reached sender_recovery_call s(function_body guestFn_secp256k1_decompress_r)u ->
exists b,has_word u(strlit "out")b /\low<=w2n b /\w2n b+96<=w2n heap_limit.
Proof.
intros C Root Floor At;pose proof(path_code _ _ C _ _ Root)as Cs.
destruct decompressor_sites as(U & Written & Decl & Parents & _).
destruct(reached_incoming decompressor_entry(fun _=>false)decompress_name Decl Parents sender_recovery_call s u (function_body guestFn_secp256k1_decompress_r) Cs eq_refl eq_refl At eq_refl)
as(p & st & Site & _ & [Bad|(f & args & ls & rt & Name & Call & Ent & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(Mk:decompress_caller p=true)by(destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];reflexivity).
pose proof(reached_selected _ _ _ _ _ Cs Site Mk)as In;rewrite all_decompress_callers in In;destruct In as[<-|[]].
destruct(reached_allocated_slot sender_recovery_call [] decompress_mark pr_alloc_mark (strlit "pr") 96 decompress_call decompress_call
start s st low U eq_refl eq_refl eq_refl Written ltac:(vm_compute;reflexivity) eq_refl C Root Floor Site)as(b & Hb & L & H).
exists b;split;[exact(decompressor_out st args ls rt b (path_code _ _ Cs _ _ Site) Hb Call Ent)|auto].
Qed.
End Qz1824.

Module Qz1825.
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
Import Qz15 Qz1d0 Qz248 Qz459 Qz1e Qz5ef Qz45e Qz45d Qz428 Qz462 Qz45c Qz45a Qz16e4 Qz102e Qz16e5 Qz351 Qz509 Qzb Qzf Qzd Qzb0 Qz9b Qz2e9 Qzc7 Qz2ef.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz11 Qz7a5 Qz7a6 Qz8a6 Qz2be Qzff8 Qz432 Qz633 Qz30f Qz5d7 Qz306 Qz26 Qz45f Qz257 Qz1dd Qz1e3 Qza1 Qz348 Qz30c.
Import Qz10d5 Qz16e6 Qz7cd Qz7ca Qzff3 Qz1a0 ProtectedGlobal Qz9b0.
Import Qz16ee Qz16e7 Qz16e0 Qz1816 Qz1818 Qz16dd Qz427 Qz96 Qz7b2 Qz7f7.
Import Qz1824 Qz1823 Qz1031 Qz16df Qz16de Qz7d2 Qz5d6 Qz5d4 Qz1819 Qz5d5 Qz248.
Example multiplication_entry_observed:forallb(excluded_entry(point_decl_mark true)Qz5d5.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End Qz1825.

Module Qz1826.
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
Import Qz15 Qz1d0 Qz248 Qz459 Qz1dd Qzf Qzd Qz9b Qzb0 Qzc7 Qzb Qz2ef Qz1ee Qz3d4 Qz1e2 Qz2e9 Qz427 Qz11 Qz509 Qz181b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz110d Qz351 Qz16e9 Qz7d2 Qz5d4 Qz5d6 Qz7b4 Qz5d5 Qz1e Qz15.
Import Qz1821 Qz1818 Qz16e0 Qz34e Qz310 Qz30f Qz342 Qz1e3 Qzcc5 Qz1d4.
Import Qz16eb Qz8d0 Qz16df.
Import Qz1824 Qz16dd Qz1031.
Inductive emission_link:=sender_key|public_curve|emit_x|emit_y.
Definition link_owner k:=match k with sender_key=>recovery_routine|public_curve=>public_key_routine|_=>curve_recovery end.
Definition link_scope k:=match k with sender_key=>match find_binding(strlit "pk")recovery_routine with Some(DecCall _ _ _ _ b)=>b|_=>Skip end|_=>link_owner k end.
Definition source_slot k:=strlit(match k with sender_key=>"pk"|public_curve=>"out64"|_=>"out" end).
Definition link_func k:=strlit(match k with sender_key=>"recover_transaction_public_key"|public_curve=>"secp256k1_recover"|_=>"u256_to_be32" end).
Definition link_mark k(p:prog 64):=match k,p with
|sender_key,panLang.Call _ f [Var Local tx;Var Local cid;_]=>bool_decide(f=link_func k /\tx=strlit "tx" /\cid=strlit "chain_id")
|public_curve,DecCall _ _ f [_;_;_;_;Var Local o] _=>bool_decide(f=link_func k /\o=strlit "out64")
|emit_x,panLang.Call _ f [Var Local x;_]|emit_y,panLang.Call _ f [Var Local x;_]=>bool_decide(f=link_func k /\x=strlit(match k with emit_y=>"qy"|_=>"qx" end))
|_,_=>false end.
Definition link_route k:=List.hd [](lexical_paths(link_mark k)(link_scope k)).
Definition link_site k:=lexical_at(link_route k)(link_scope k).
Definition pk_alloc_mark(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "pk" /\f=strlit "alloc")|_=>false end.
Example key_buffer_routes:
unique_route(binding_tail::link_route sender_key)(link_mark sender_key)
(DecCall(strlit "pk")One(strlit "alloc")[Const(n2w 72)](link_scope sender_key))(link_site sender_key) /\
route_root_checks(binding_tail::link_route sender_key)(link_mark sender_key)sender_recovery_call=true /\
branch_slot_route(strlit "pk")(link_route sender_key)(link_scope sender_key)=true /\
forallb(excluded_entry pk_alloc_mark Qz5d5.writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example carried_buffer_routes k:
unique_route(link_route k)(link_mark k)(link_scope k)(link_site k) /\
route_root_checks(link_route k)(link_mark k)sender_recovery_call=true /\branch_slot_route(source_slot k)(link_route k)(link_scope k)=true.
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Theorem key_buffer_at_call {F}(start s t:state 64 F)low:code start=guest_table ->
reached Qz15.entry_call start sender_recovery_call s ->pointer_property(above_floor low)s ->
reached sender_recovery_call s(link_site sender_key)t ->exists b,has_word t(strlit "pk")b /\low<=w2n b /\w2n b+72<=w2n heap_limit.
Proof.
intros C R H P;destruct key_buffer_routes as(U & S & K & Cl).
exact(reached_allocated_slot sender_recovery_call _ _ _ (strlit "pk")72 _ _ start s t low U S K eq_refl Cl ltac:(vm_compute;reflexivity) eq_refl C R H P).
Qed.
Theorem link_preserves_output {F} k(start s t:state 64 F):code start=guest_table ->
reached Qz15.entry_call start sender_recovery_call s ->reached sender_recovery_call s(link_site k)t ->
exists en,reached sender_recovery_call s(link_scope k)en /\FLOOKUP(locals t)(source_slot k)=FLOOKUP(locals en)(source_slot k).
Proof.
intros C R P;destruct(carried_buffer_routes k)as(U & Safe & Slot).
destruct(recover_relative_route _ _ _ _ _ _ _ _ U Safe C R P)as(en & From & Way);exists en;split;[exact From|].
exact(branch_lexical_slot _ _ _ _ _ _ _ U Slot (path_code _ _ (path_code _ _ C _ _ R) _ _ From) Way).
Qed.
End Qz1826.

Module Qz1827.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz1d0 Qz15 Qzd Qzf Qzb Qzcc5 Qz181e.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import list.
Lemma evaluated_last_expression {F}(s:state 64 F) args e (w:word64) vs:
eval s e=Some(ValWord w) ->extra.OPT_MMAP(eval s)(args++[e])=Some vs ->
exists us,vs=us++[ValWord w] /\List.length us=List.length args.
Proof.
intros K;revert vs;induction args as[|a rest IH];intros vs Args;cbn [app extra.OPT_MMAP]in Args.
- rewrite K in Args;injection Args as <-;exists [];auto.
- destruct(eval s a)as[v|]eqn:A;[|discriminate];destruct(extra.OPT_MMAP(eval s)(rest++[e]))as[z|]eqn:R;[|discriminate].
injection Args as <-;destruct(IH z eq_refl)as(us & -> & N);exists(v::us);cbn;auto.
Qed.
Lemma passed_last_expression {F}(s:state 64 F) f args e (b:word64) ps k body rt pc ls sh:
code s=guest_table ->eval s e=Some(ValWord b) ->List.length ps=List.length args ->
FLOOKUP guest_table f=Some(ps++[(k,One)],(body,rt)) ->Qz1d0.entry_call s f(args++[e])pc ls sh ->
has_word(set_locals ls(dec_clock s))k b.
Proof.
intros C V Len D (vs & A & Look & _);destruct(evaluated_last_expression s args e b vs V A)as(us & -> & N).
rewrite C in Look;destruct(point_dispatch _ _ _ _ D _ _ _ _ Look)as(_ & ->);apply last_parameter_lookup;lia.
Qed.
End Qz1827.

Module Qz1828.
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
Import Qz15 Qz1d0 Qz248 Qz459 Qz1dd Qzf Qzd Qz9b Qzb0 Qzc7 Qzb Qz2ef Qz1ee Qz3d4 Qz1e2 Qz2e9 Qz427 Qz11 Qz509 Qz181b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz110d Qz351 Qz16e9 Qz7d2 Qz5d4 Qz5d6 Qz7b4 Qz5d5 Qz1e Qz15.
Import Qz1821 Qz1818 Qz16e0 Qz34e Qz310 Qz30f Qz342 Qz1e3 Qzcc5 Qz1d4.
Import Qz16eb Qz8d0 Qz16df.
Import Qz1824 Qz16dd.
Import Qz1826 Qz1827 Qz1031.
Definition link_arguments k:=match link_site k with panLang.Call _ _ args|DecCall _ _ _ args _=>args|_=>[] end.
Definition link_args k:=List.removelast(link_arguments k).
Definition link_offset k:=match k with sender_key=>1|emit_y=>32|_=>0 end.
Definition link_value k:exp 64:=match k with sender_key|emit_y=>Op asm.Add[Var Local(source_slot k);Const(n2w(link_offset k))]|_=>Var Local(source_slot k)end.
Definition link_word k(b:word64):=match k with sender_key|emit_y=>(b+n2w(link_offset k))%w|_=>b end.
Definition link_result k:=match k with sender_key=>public_key_routine|public_curve=>curve_recovery|_=>be32_emitter end.
Definition link_param k:=strlit(match k with sender_key=>"out64"|_=>"out" end).
Definition prior_params k:=let word4:=Comb[One;One;One;One]in match k with sender_key=>[(strlit "tx",One);(strlit "chain_id",One)]
|public_curve=>[(strlit "msg_hash",One);(strlit "r",word4);(strlit "s",word4);(strlit "recid",One)]
|_=>[(strlit "a",word4)]end.
Example link_dispatch k:
link_arguments k=link_args k++[link_value k] /\List.length(prior_params k)=List.length(link_args k) /\
FLOOKUP guest_table(link_func k)=Some(prior_params k++[(link_param k,One)],(link_result k,One)).
Proof. destruct k;vm_compute;repeat split;reflexivity. Qed.
Lemma forwarded_output {F} k(s:state 64 F) args ls rt b:code s=guest_table ->has_word s(source_slot k)b ->
calls_here(link_site k)(link_func k)args ->Qz1d0.entry_call s(link_func k)args(link_result k)ls rt ->
has_word(set_locals ls(dec_clock s))(link_param k)(link_word k b).
Proof.
intros C H Call Ent;destruct(link_dispatch k)as(A & L & Fn).
assert(Args:link_arguments k=args)by(destruct k;exact(proj2 Call)).
rewrite <-Args,A in Ent;refine(passed_last_expression s (link_func k)(link_args k)(link_value k) _ (prior_params k) _ _ _ _ _ _ C _ L Fn Ent).
destruct k;cbn[link_value link_word link_offset eval OPT_MMAP];unfold has_word in H;rewrite H;reflexivity.
Qed.
End Qz1828.

Module Qz1829.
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
Import Qz15 Qz1d0 Qz248 Qz459 Qz1dd Qzf Qzd Qz9b Qzb0 Qzc7 Qzb Qz2ef Qz1ee Qz3d4 Qz1e2 Qz2e9 Qz427 Qz11 Qz509 Qz181b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz110d Qz351 Qz16e9 Qz7d2 Qz5d4 Qz5d6 Qz7b4 Qz5d5 Qz1e Qz15.
Import Qz1821 Qz1818 Qz16e0 Qz34e Qz310 Qz30f Qz342 Qz1e3 Qzcc5 Qz1d4.
Import Qz16eb Qz8d0 Qz16df.
Import Qz1824 Qz16dd.
Import Qz1826 Qz1828 Qz1031.
Inductive link_stage:=public_stage|curve_stage|emitter_stage.
Definition first_link stage:=match stage with public_stage=>sender_key|curve_stage=>public_curve|emitter_stage=>emit_x end.
Definition stage_root stage:=match stage with emitter_stage=>curve_recovery|_=>sender_recovery_call end.
Definition stage_links stage:=match stage with emitter_stage=>[emit_x;emit_y]|_=>[first_link stage]end.
Definition stage_entry stage (p:prog 64):=match stage,p with
|public_stage,DecCall _ _ f [] (DecCall k _ g _ (DecCall d _ fn _ _))=>bool_decide(f=strlit "heap_mark" /\k=strlit "h" /\g=strlit "alloc" /\d=strlit "recid" /\fn=strlit "signature_recovery_parameters")
|curve_stage,DecCall k _ f _ (Seq _ (DecCall d _ g [_;panLang.RStruct(Const w::_)] _))=>bool_decide(w=n2w 13822214165235122497 /\k=strlit "rz" /\f=strlit "u256_is_zero" /\d=strlit "rlt" /\g=strlit "u256_lt")
|emitter_stage,Seq(If _ (DecCall k _ f [RField i(Var Local x)] _) _) _=>bool_decide(k=strlit "w" /\f=strlit "bswap64" /\i=3 /\x=strlit "a")
|_,_=>false end.
Definition stage_callees stage(f:funname):=existsb(fun k=>bool_decide(f=strlit k))
(match stage with emitter_stage=>["alloc";"bit_length64";"bswap64";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"ec_add_affine";"ec_double";"ec_is_infinity";"ec_mul2";"ec_set_affine";"ec_set_infinity";"ec_to_affine";"fn_inv";"fn_mul";"fp_add";"fp_inv";"fp_mul";"fp_neg";"fp_pow";"fp_reduce";"fp_sqr";"fp_sqrt";"fp_sub";"heap_mark";"heap_release";"max";"mod_half";"mod_sub";"modinv_bin";"mul64x64";"nlz32";"secp256k1_decompress_r";"secp256k1_recover";"st_be32";"st_be64";"trap_with";"u256_add";"u256_add_carry";"u256_bit";"u256_bit_length";"u256_divmod";"u256_eq";"u256_from_be";"u256_is_zero";"u256_limb";"u256_lt";"u256_mod";"u256_mul_full";"u256_mulmod";"u256_sub";"u256_to_be32";"u256_to_digits";"udivmod"]|_=>["access_list_payload_len";"alloc";"auth_list_payload_len";"auth_payload_len";"bit_length64";"bswap64";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"ec_add_affine";"ec_double";"ec_is_infinity";"ec_mul2";"ec_set_affine";"ec_set_infinity";"ec_to_affine";"fn_inv";"fn_mul";"fp_add";"fp_inv";"fp_mul";"fp_neg";"fp_pow";"fp_reduce";"fp_sqr";"fp_sqrt";"fp_sub";"heap_mark";"heap_release";"keccak256";"keccak_absorb_block";"keccak_f1600";"max";"memcpy";"memzero";"mod_half";"mod_sub";"modinv_bin";"mul64x64";"nlz32";"recover_sender_with_chain_id";"recover_transaction_public_key";"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_word_encoded_len";"rlp_write_header";"secp256k1_decompress_r";"secp256k1_recover";"sender_address_from_public_key";"signature_recovery_parameters";"signing_hash_155";"signing_hash_1559";"signing_hash_2930";"signing_hash_4844";"signing_hash_7702";"signing_hash_pre155";"st_be32";"st_be64";"trap_with";"tx_encode_bound";"tx_encode_generic";"tx_put_access_list";"tx_put_authorizations";"tx_put_blob_hashes";"tx_put_to";"tx_put_u256";"tx_signing_hash_mode";"tx_u256_encoded_len";"u256_add";"u256_add_carry";"u256_bit";"u256_bit_length";"u256_byte_length";"u256_divmod";"u256_eq";"u256_fits_word";"u256_from_be";"u256_gt";"u256_is_zero";"u256_limb";"u256_lt";"u256_mod";"u256_mul_full";"u256_mulmod";"u256_sub";"u256_to_be32";"u256_to_be_min";"u256_to_digits";"udivmod"]end).
Definition invalid_link stage(p:prog 64):=match p with
|DecCall _ _ f _ _|panLang.Call _ f _=>bool_decide(f=link_func(first_link stage))&&negb(existsb(fun k=>link_mark k p)(stage_links stage))
|_=>false end.
Example stage_origins stage:let entry:=stage_entry stage in let name:=link_func(first_link stage)in
forallb(declaration_origin entry(fun f=>bool_decide(f=name)))(functions guestAst)=true /\
forallb(excluded_entry(disallowed_parent entry(fun _=>false))(fun _=>true))(functions guestAst)=true /\
forallb(excluded_entry(invalid_link stage)(stage_callees stage))(functions guestAst)=true /\
excludes_site(invalid_link stage)(stage_callees stage)(stage_root stage)=true.
Proof. destruct stage;vm_compute;repeat split;reflexivity. Qed.
Example link_site_unique k:guest_sites(link_mark k)Qz15.entry_call=[link_site k].
Proof. destruct k;vm_compute;reflexivity. Qed.
Theorem reached_link {F} stage(start r u:state 64 F):
code start=guest_table ->reached Qz15.entry_call start(stage_root stage)r ->
reached(stage_root stage)r(link_result(first_link stage))u ->
exists k t args ls rt,List.In k(stage_links stage) /\reached(stage_root stage)r(link_site k)t /\
calls_here(link_site k)(link_func k)args /\Qz1d0.entry_call t(link_func k)args(link_result k)ls rt /\u=set_locals ls(dec_clock t).
Proof.
intros C Root R;pose proof(path_code _ _ C _ _ Root)as Cr.
destruct(stage_origins stage)as(D & Parents & Closed & Safe).
destruct(reached_incoming(stage_entry stage)(fun _=>false)(fun f=>bool_decide(f=link_func(first_link stage)))D Parents
(stage_root stage) r u (link_result(first_link stage)) Cr ltac:(destruct stage;reflexivity) ltac:(destruct stage;reflexivity)
R ltac:(destruct stage;reflexivity))as(p & t & At & _ & [Bad|(f & args & ls & rt & Name & Call & Ent & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;pose proof(excluded_reach _ _ Closed _ _ _ _ Cr Safe At)as Good.
assert(Valid:existsb(fun k=>link_mark k p)(stage_links stage)=true).
{ destruct p;cbn[calls_here]in Call;try contradiction;destruct Call as[-> _];cbn[invalid_link]in Good;
assert(E:bool_decide(link_func(first_link stage)=link_func(first_link stage))=true)by(apply bool_decide_spec;reflexivity);
rewrite E in Good;apply negb_false_iff in Good;exact Good. }
apply existsb_exists in Valid as(k & K & Tag).
pose proof(reached_selected _ _ _ _ _ C (reached_trans _ _ _ _ _ _ Root At) Tag)as I;rewrite link_site_unique in I;destruct I as[<-|[]].
exists k,t,args,ls,rt;split;[exact K|split;[exact At|]];destruct stage;cbn[stage_links first_link]in K;repeat destruct K as[<-|K];auto;contradiction.
Qed.
End Qz1829.

Module Qz182a.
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
Import Qz15 Qz1d0 Qz248 Qz459 Qz1dd Qzf Qzd Qz9b Qzb0 Qzc7 Qzb Qz2ef Qz1ee Qz3d4 Qz1e2 Qz2e9 Qz427 Qz11 Qz509 Qz181b.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz110d Qz351 Qz16e9 Qz7d2 Qz5d4 Qz5d6 Qz7b4 Qz5d5 Qz1e Qz15.
Import Qz1821 Qz1818 Qz16e0 Qz34e Qz310 Qz30f Qz342 Qz1e3 Qzcc5 Qz1d4.
Import Qz16eb Qz8d0 Qz16df.
Import Qz1824 Qz16dd.
Import Qz1826 Qz1827 Qz1031.
Import Qz1828 Qz1829 Qz96.
Definition buffer_region {F}(s:state 64 F) key low size:=exists b,has_word s key b /\low<=w2n b /\w2n b+size<=w2n heap_limit.
Lemma recovered_public_buffer {F}(start s u:state 64 F)low:code start=guest_table ->
reached Qz15.entry_call start sender_recovery_call s ->pointer_property(above_floor low)s ->
reached sender_recovery_call s public_key_routine u ->buffer_region u(strlit "out64")low 64.
Proof.
intros C Root Floor At;destruct(reached_link public_stage start s u C Root At)as(k & st & args & ls & rt & [<-|[]] & Site & Call & Ent & ->).
destruct(key_buffer_at_call start s st low C Root Floor Site)as(b & Hb & Lo & Hi).
pose proof(forwarded_output sender_key st args ls rt b (path_code _ _ (path_code _ _ C _ _ Root) _ _ Site) Hb Call Ent)as Out.
exists(b+n2w 1)%w;split;[exact Out|rewrite frame_slot_offset by(pose proof(w2n_lt heap_limit);lia);lia].
Qed.
Lemma recovered_curve_buffer {F}(start s u:state 64 F)low:code start=guest_table ->
reached Qz15.entry_call start sender_recovery_call s ->pointer_property(above_floor low)s ->
reached sender_recovery_call s curve_recovery u ->buffer_region u(strlit "out")low 64.
Proof.
intros C Root Floor At;destruct(reached_link curve_stage start s u C Root At)as(k & st & args & ls & rt & [<-|[]] & Site & Call & Ent & ->).
destruct(link_preserves_output public_curve start s st C Root Site)as(pk & P & Same).
destruct(recovered_public_buffer start s pk low C Root Floor P)as(b & Hb & Lo & Hi).
assert(H:has_word st(source_slot public_curve)b)by(unfold has_word;rewrite Same;exact Hb).
exists b;split;[exact(forwarded_output public_curve st args ls rt b (path_code _ _ (path_code _ _ C _ _ Root) _ _ Site) H Call Ent)|auto].
Qed.
Theorem emitted_curve_buffer {F}(start s en u:state 64 F)low:code start=guest_table ->
reached Qz15.entry_call start sender_recovery_call s ->pointer_property(above_floor low)s ->
reached sender_recovery_call s curve_recovery en ->reached curve_recovery en be32_emitter u ->buffer_region u(strlit "out")low 32.
Proof.
intros C Root Floor Curve At;pose proof(reached_trans _ _ _ _ _ _ Root Curve)as Full.
destruct(reached_link emitter_stage start en u C Full At)as(k & st & args & ls & rt & K & Site & Call & Ent & ->).
pose proof(reached_trans _ _ _ _ _ _ Curve Site)as Caller;destruct(link_preserves_output k start s st C Root Caller)as(orig & O & Same).
destruct K as[<-|[<-|[]]];destruct(recovered_curve_buffer start s orig low C Root Floor O)as(b & Hb & Lo & Hi).
all:assert(H:has_word st(strlit "out")b)by(unfold has_word;change(FLOOKUP(locals st)(strlit "out")=FLOOKUP(locals orig)(strlit "out"))in Same;rewrite Same;exact Hb).
- exists b;split;[exact(forwarded_output emit_x st args ls rt b (path_code _ _ (path_code _ _ C _ _ Full) _ _ Site) H Call Ent)|lia].
- exists(b+n2w 32)%w;split;[exact(forwarded_output emit_y st args ls rt b (path_code _ _ (path_code _ _ C _ _ Full) _ _ Site) H Call Ent)|rewrite frame_slot_offset by(pose proof(w2n_lt heap_limit);lia);lia].
Qed.
End Qz182a.

Module Qz182b.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qzd Qzb Qz1823 Qz16e0 Qz1824 Qz7a5 Qz16df Qz5d6 Qz5d4 Qz1825 Qz1e Qz7b2 Qz16de Qz7b4 Qz2ef Qz1816 Qz1dd Qz1d0 Qz16ee Qz182a Qz427 Qz1031 Qz1e3 Qz16e7 Qz1818 Qz1819 Qz15 Qz7d2 Qz1a0 Qz102e Qz9b.

Open Scope N_scope.

Theorem recovery_curve_at_older_word {F}(start s pk:state 64 F)hp a ws:
mapped start ->reached Qz15.entry_call start sender_body s ->
heap_ptr_at s hp ->w2n a+8<=w2n hp<=w2n heap_limit ->w2n ws+640<=w2n a ->
(forall p v,reached sender_body s p v ->FLOOKUP(globals v)workspace_key=Some(ValWord ws)) ->
reached sender_recovery_call s public_key_routine pk ->recovery_curve_regions pk a.
Proof.
intros Map Seen Heap (Below & Limit) Workspace Stable Public en t rv At Run.
assert(Call:reached Qz15.entry_call start sender_recovery_call s).
{ eapply reached_child;[exact Seen|rewrite sender_call_layout;apply seq_left_run]. }
pose proof(path_code _ _ (proj1 Map) _ _ Call)as Code.
assert(Floor:pointer_property(above_floor(w2n a+8))s)by(exists hp;exact(conj Heap(conj Below Limit))).
pose proof(reached_trans _ _ _ _ _ _ Public At)as Curve.
assert(From:reached sender_body s curve_recovery en).
{ rewrite sender_call_layout;eapply reached_trans;[eapply reached_child;[apply reached_root|apply seq_left_run]|exact Curve]. }
pose proof(reached_trans _ _ _ _ _ _ Seen From)as Full.
apply(curve_recovery_from_product en t a rv (path_mapped _ _ _ _ Map Full));[| |exact Run].
- intros f vs pc ls rt Ok Look v z res Site Body;apply bool_decide_spec in Ok;subst f.
lookup_merge_table_body Look (function_body guestFn_fn_mul).
exact(reached_scalar_product_word start v z ws a res Map
(reached_trans _ _ _ _ _ _ Full Site)(Stable _ _ (reached_trans _ _ _ _ _ _ From Site))Workspace Body).
- pose proof(w2n_lt heap_limit)as Fit.
split;[|split;[|split]];intros e E.
+ destruct(reached_decompression_output start s e (w2n a+8)(proj1 Map)Call Floor
(reached_trans _ _ _ _ _ _ Curve E))as(dst & Out & Low & High).
exists dst;split;[exact Out|split;lia].
+ pose proof(reached_trans _ _ _ _ _ _ Curve E)as Path.
destruct(point_entry_region true start s e (w2n a+8)(proj1 Map)Call Floor Path)
as(dst & Out & Low & High).
destruct(observed_output_floor (point_decl_mark true) sender_recovery_call s e mul2 (w2n a+8)
multiplication_entry_observed Code sender_call_floor_check Floor Path ltac:(vm_compute;reflexivity))
as(cap & Ptr & Gap & Top).
exists cap,dst;split;[exact Ptr|split;[exact Top|split;[exact Out|]]].
repeat split;lia.
+ destruct(point_entry_region false start s e (w2n a+8)(proj1 Map)Call Floor
(reached_trans _ _ _ _ _ _ Curve E))as(dst & Out & Low & High).
exists dst;split;[exact Out|split;lia].
+ destruct(emitted_curve_buffer start s en e (w2n a+8)(proj1 Map)Call Floor Curve E)
as(dst & Out & Low & High).
exists dst;split;[exact Out|split;lia].
Qed.
End Qz182b.

Module Qz182c.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qzb Qz7a5 Qz45e Qz1820 Qz428 Qz1e Qz2ef Qz7ca Qz1816 Qz1d0 Qz427 Qz182b Qz1e3 Qz1814 Qz1818 Qz1819 Qz1817 Qz15 Qz1a0 Qz102e Qz9b.

Open Scope N_scope.

Theorem returning_initialized_sender_keeps_older_word {F}(start s t:state 64 F)lower hp sender a ws:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start sender_body s ->
evaluate(sender_recovery_call,s)=(None,t) ->lower<=clock t ->
has_word s(strlit "sender")sender ->heap_ptr_at s hp ->
w2n sender+20<=w2n hp<=w2n heap_limit ->
w2n sponge_frontier<=w2n a ->w2n a+8<=w2n sender ->w2n ws+640<=w2n a ->
(forall p v,reached sender_body s p v ->FLOOKUP(globals v)workspace_key=Some(ValWord ws)) ->
heap_ptr_at t hp /\memory t a=memory s a.
Proof.
intros Map Base Releases Saved Seen Run Time Sender Heap (Room & Limit) Above Below Workspace Stable.
pose proof(path_mapped _ _ _ _ Map Seen)as Ms.
destruct(returning_sender_call_frames s t sender(proj1 Ms)Sender Run)
as(en & last & rv & tx & cid & At & Body & Tx & Id & Out & EnterG & EnterM & ExitM & ExitG).
pose proof(sender_body_sponge start s Map Base Seen)as Layout.
assert(EnLayout:keccak_scratch_layout en sponge_state_address sponge_pad_address sponge_frontier).
{ unfold keccak_scratch_layout in *;rewrite EnterG;exact Layout. }
assert(EnHeap:heap_ptr_at en hp)by(unfold heap_ptr_at;rewrite EnterG;exact Heap).
assert(Older:w2n a+8<=w2n hp<=w2n heap_limit)by lia.
assert(Regions:forall pk,reached recovery_routine en public_key_routine pk ->
recovery_encoder_regions pk a /\recovery_hash_regions pk a /\recovery_curve_regions pk a).
{ intros pk Visit.
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Public.
split.
+ exact(reached_sender_encoder_regions_at_word start s t pk lower hp a Map Base Releases Saved Seen
Run Time Heap (proj1 Older)Limit Public).
+ split.
* exact(initialized_signing_buffer_at_word start s pk hp a Map Base Seen Heap Older Above Public).
* exact(recovery_curve_at_older_word start s pk hp a ws Map Seen Heap Older Workspace Stable Public). }
destruct(sender_recovery_word en last tx cid hp sender _ _ _ a rv
(path_mapped _ _ _ _ Ms At)EnHeap Limit EnLayout Tx Id Out Room Above Below
(fun pk Visit _ _ _=>Regions pk Visit)Body)as(HeapLast & Cell).
split.
- unfold heap_ptr_at;rewrite ExitG;exact HeapLast.
- rewrite ExitM,<-EnterM;exact Cell.
Qed.
End Qz182c.

Module Qz182d.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qz257 Qzb Qz7a5 Qz342 Qz9af Qzcbd Qz9b0 Qz1e Qz2ef Qz9fa Qz1dd Qz1d0 Qz16e5 Qz1e3 Qzf Qz15 Qz102e.

Open Scope N_scope.

Local Example sender_after_state_init:
forallb(cut_entry tail_marker recovery_prefix_mark safe_before_init)(functions guestAst)=true /\
before_cut tail_marker recovery_prefix_mark safe_before_init Qz15.entry_call=true /\
before_cut tail_marker recovery_prefix_mark safe_before_init sender_body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem initialized_sender_workspace_before_block input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached Qz15.entry_call start sender_body s ->
exists bs ws,FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\w2n ws+640<=w2n bs /\
forall p v,reached sender_body s p v ->FLOOKUP(globals v)workspace_key=Some(ValWord ws).
Proof.
intros D start At.
assert(Code:code start=guest_table)by exact(evaluate_decls_functions _ _ _ D).
destruct sender_after_state_init as(Closed & Scan & Target).
destruct(reached_cut _ _ _ Closed _ _ _ _ Code Scan Target At)as(q & st & Marker & Visit & Tail).
pose proof(reached_selected tail_marker _ _ _ _ Code Visit Marker)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(initialized_block_after_digits input ctxt s0 k st D Visit)as(bs & ws & Block & Workspace & Floor).
pose proof(path_code _ _ Code _ _ Visit)as Ct.
exists bs,ws;split.
- rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ st _ s Ct
(proj2 block_pointer_after_init)Tail));exact Block.
- split;[exact Floor|].
intros p v Path.
exact(eq_trans(proj2(reached_keeps_key _ _ workspace_table_checked initialized_attempt_tail st p v Ct
eq_refl (reached_trans _ _ _ _ _ _ Tail Path)))Workspace).
Qed.
End Qz182d.

Module Qz182e.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import Qz14fe Qz14fd Qz1531 Qz14eb Qz13fc Qz1532 Qz156d.

Import Qz1567 Qz1566 Qza0c.
Lemma scan_catalog_above_block_parts {F}(en last:state 64 F)bs pl rows n bo arr tx log buf directory floor hp top segments records zones:
let builder:=BuilderKeyBuffer buf in
mapped en ->active_block_transaction_tables en bs pl rows n bo arr tx log builder ->
catalog_directory en hp directory segments records zones ->
catalog_table_snapshot en hp bs pl rows n bo arr tx log builder segments records zones ->
separated_builder_index en bs pl rows n bo arr tx log builder buf segments records zones ->
catalog_address_floor directory records zones floor ->
w2n bs<=floor ->heap_ptr_at en hp ->heap_ptr_at last top ->aligned 3 top ->
w2n hp<=w2n top<=w2n heap_limit ->memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals last)k=FLOOKUP(globals en)k) ->
catalog_directory last top directory segments records zones /\
catalog_table_snapshot last top bs pl rows n bo arr tx log builder segments records zones /\
separated_builder_index last bs pl rows n bo arr tx log builder buf segments records zones /\
forall b len,directory_read_piece en hp directory segments records zones b len ->
forall a,contained_word b len a ->memory last a=memory en a.
Proof.
intros builder M Group Dir Snap Ix Floor
Below OldHp Top A Span Dom Byte Keep Names.
pose proof Group as(h0 & _ & _ & H & _ & _ & BsTx & TxEnd & _).
unfold heap_ptr_at in H;rewrite(proj1 Dir)in H;injection H as Eh;subst h0.
assert(Pieces:forall b len,directory_read_piece en hp directory segments records zones b len ->
forall a,contained_word b len a ->memory last a=memory en a).
{ intros b len Piece a [Lo Hi].
pose proof(catalog_read_piece_floor en hp directory segments records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Floor b len Piece).
pose proof(directory_piece_bounds en hp directory segments records zones Dir b len Piece);apply Keep;lia. }
split.
- exact(catalog_directory_piece_frame en last hp top directory segments segments records zones Dir M Dom Byte Top
(proj1 Span)(or_introl eq_refl) (Names _ (or_intror(or_intror(or_introl eq_refl)))) Pieces).
- split.
+ refine(proj1(catalog_snapshot_after_growth en last hp top bs pl rows n bo arr tx log builder segments records zones segments records zones
Snap (directory_growth_refl _ _ _ _) (proj1 Span) ltac:(pose proof(w2n_lt hp);lia) ltac:(pose proof(w2n_lt hp);lia) Dom Byte _ _ _)).
* split;[exact Dom|intros a Cell;unfold contained_word in Cell;apply Keep;lia].
* split;[exact Dom|intros a Cell;unfold contained_word in Cell;apply Keep;lia].
* intros xs ys X Y All r b len a In Seg Cell;destruct(proj1 All r In)as(Ready & Apart).
destruct(instance_span en hp r b len Ready Seg)as(Lo & End).
assert(Prefix:segment_apart(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Seg]. }
unfold segment_apart in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
unfold contained_word in Cell;destruct Prefix;apply Keep;try lia.
all:destruct Ready as(Base & _);unfold sourceBase in Base;lia.
+ split.
* exact(separated_index_older_frame en last bs pl rows n bo arr tx log builder hp top buf segments records zones
Group (proj1 Dir) Top A Span (Names _ (or_introl eq_refl))(Names _ (or_intror(or_introl eq_refl)))
Dom Byte Keep (Names _ (or_intror(or_intror(or_intror(or_introl eq_refl))))) Ix).
* exact Pieces.
Qed.

Lemma scan_catalog_above_block {F}(en last:state 64 F)bs pl rows n bo arr tx log buf cell directory floor hp top:
let builder:=BuilderKeyBuffer buf in
mapped en ->active_block_transaction_tables en bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->
w2n bs<=floor ->heap_ptr_at en hp ->heap_ptr_at last top ->aligned 3 top ->
w2n hp<=w2n top<=w2n heap_limit ->memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals last)k=FLOOKUP(globals en)k) ->
withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M Group (h & seg & rec & zones & Dir & Snap & Ix & Floor & Bound & Regions) Below H T A Span Dom Byte Keep Names.
pose proof(eq_trans(eq_sym(proj1 Dir))H)as E;injection E as <-.
destruct(scan_catalog_above_block_parts en last bs pl rows n bo arr tx log buf directory floor h top seg rec zones
M Group Dir Snap Ix Floor Below (proj1 Dir) T A Span Dom Byte Keep Names)as(D & S & I & _).
exists top,seg,rec,zones;exact(conj D(conj S(conj I(conj Floor(conj (N.le_trans _ _ _ Bound (proj1 Span)) Regions))))).
Qed.

Lemma bounded_catalog_above_block {F}(en last:state 64 F)bs pl rows n bo arr tx log buf cell directory floor hp top ceiling:
let builder:=BuilderKeyBuffer buf in
mapped en ->active_block_transaction_tables en bs pl rows n bo arr tx log builder ->
withdrawal_catalog_before en bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n bs<=w2n arr+128 ->
w2n bs<=floor ->heap_ptr_at en hp ->heap_ptr_at last top ->aligned 3 top ->
w2n hp<=w2n top<=w2n heap_limit ->memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals last)k=FLOOKUP(globals en)k) ->
withdrawal_catalog_before last bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder M Group (h & seg & rec & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
Order Below H T A Span Dom Byte Keep Names.
pose proof(eq_trans(eq_sym(proj1 Dir))H)as E;injection E as <-.
destruct(scan_catalog_above_block_parts en last bs pl rows n bo arr tx log buf directory floor h top seg rec zones
M Group Dir Snap Ix Floor Below (proj1 Dir) T A Span Dom Byte Keep Names)as(D & S & I & Pieces).
exists top,seg,rec,zones;split;[exact D|split;[exact S|split;[exact I|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]].
destruct Snap as(os & fs & Block & Tx & Full & _).
destruct(Ix h os fs (proj1 Dir) Block Tx Full)as(index & Global & _ & Low & Ready & _).
apply(catalog_reads_before_frame en last h top directory seg seg rec zones ceiling index
Dir Reads Pieces Global (Names _ (or_intror(or_intror(or_intror(or_introl eq_refl))))) Ready).
destruct Ready as(Base & Width & Wide & Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(table_contents_frame en last h top _ _ _ (table_lanes index) _ Content (proj1 Span) Width eq_refl Dom Byte).
intros b len a Seg [Lo End];pose proof(instance_span en h index b len (conj Base(conj Width(conj Wide Content))) Seg).
apply Keep;lia.
Qed.
End Qz182e.

Module Qz182f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qzf Qz469 Qz464 Qz7cd Qzaf Qz7ca Qz15 Qz1d0 Qz1e Qz1dd Qz248 Qz7aa Qz7ad Qz45c Qz87e Qz1a0 Qz9b.
Open Scope N_scope.
Local Opaque guest_table.
Import Qz102e.
Definition sender_alloc_mark(p:prog 64):=match p with
|DecCall k One f [Const w] _=>bool_decide(k=strlit "sender") &&bool_decide(f=strlit "alloc") &&bool_decide(w=n2w 24)
|_=>false end.
Local Example sender_alloc_closed:
forallb(excluded_entry sender_alloc_mark arena_family)(functions guestAst)=true /\
forallb(excluded_entry sender_alloc_mark init_only)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem sender_allocation_heap {F}(start alloc:state 64 F)lower hp:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->reached Qz15.entry_call start sender_allocation alloc ->
lower<=clock alloc ->heap_ptr_at alloc hp ->aligned 3 hp /\w2n hp<=w2n heap_limit.
Proof.
intros M B U P At Cut Ptr.
destruct sender_alloc_closed as(C & I).
assert(A:guest_arenas alloc).
{ refine(paired_source_arena sender_alloc_mark start alloc sender_allocation lower C I eq_refl eq_refl _ _ _ M B U P eq_refl At Cut).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(h & fp & sp & (H & _) & _ & Lim & _ & _ & _ & Al & _).
unfold heap_ptr_at in Ptr;rewrite Ptr in H;injection H as <-;exact(conj Al Lim).
Qed.
End Qz182f.

Module Qz1830.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz258 ProtectedGlobal Qz7a5 Qz45f Qz182e Qz13fc Qz182f Qzdfc Qze0d Qz80b Qzd.
Definition sender_regions (extra:word 64->N->Prop) (key:word 64) b len :=
extra b len \/(b=key /\ len=24).
Lemma allocated_sender_query extra key:
aligned 3 key ->w2n key+24<=dimword 64 ->query_owned(sender_regions extra key)key.
Proof.
intros Al Fit;split;[lia|intros a (j & J & ->);exists key,24;split;[right;auto|]].
unfold contained_word;rewrite(query_cell_address key 20 j)by lia.
apply aligned_iff in Al;change(w2n key mod 8=0)in Al;lia.
Qed.
Local Example sender_directory_globals:
globals_check(strlit "bal_accounts")(preserves_key(strlit "bal_accounts")24)sender_recovery_call=true /\
globals_check(builder_index_name false)(preserves_key(builder_index_name false)24)sender_recovery_call=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example sender_globals:
globals_check(strlit "bs")(preserves_key(strlit "bs")24)sender_recovery_call=true /\
globals_check(strlit "ts")(preserves_key(strlit "ts")24)sender_recovery_call=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem ordinary_recovery_from_binding input ctxt s0 k alloc key hp s t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
reached Qz15.entry_call start sender_body s ->evaluate(sender_recovery_call,s)=(None,t) ->lower<=clock t ->
reached Qz15.entry_call start sender_allocation alloc ->
heap_ptr_at alloc key ->heap_ptr_at s hp ->has_word s(strlit "sender")key ->
aligned 3 key ->aligned 3 hp ->w2n key+24<=w2n hp<=w2n heap_limit ->
memory s=memory alloc ->globals s=globals alloc |+ (strlit "heap_ptr",ValWord hp) ->
forall bs pl rows n bo arr tx log buf extra,w2n sponge_frontier<=w2n bs ->
ordinary_mark_layout bs pl rows n bo arr tx log buf extra alloc ->
query_owned(sender_regions extra key)key /\
ordinary_mark_layout bs pl rows n bo arr tx log buf (sender_regions extra key) t /\
w2n bs+80<=w2n key /\
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n key ->memory t a=memory alloc a) /\
forall cell directory floor,w2n bs<=floor ->
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf cell directory floor ->
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros D start U P At Run Cut Before Hkey Hptr Sender Al Ahead (Space & Limit) Mem G.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
pose proof(declaration_base _ _ _ D)as Base.
pose proof(path_mapped _ _ _ _ M At)as Ms.
intros bs pl rows n bo arr tx log buf extra Sponge Layout.
pose proof Layout as(Group & _).
pose proof Group as(h & old & fresh & Ptr & _ & _ & BsTx & TxKey & Bs & Ts & _).
unfold heap_ptr_at in Ptr;rewrite Hkey in Ptr;injection Ptr as <-.
destruct(initialized_sender_workspace_before_block input ctxt s0 k s D At)as(bs' & ws & Name & Low & Stable).
rewrite G,FLOOKUP_UPDATE in Name;change(FLOOKUP(globals alloc)(strlit "bs")=Some(ValWord bs'))in Name.
rewrite Bs in Name;injection Name as <-.
assert(Keep:forall a,w2n bs<=w2n a ->w2n a+8<=w2n key ->heap_ptr_at t hp /\memory t a=memory alloc a).
{ intros a L E;destruct(returning_initialized_sender_keeps_older_word start s t lower hp key a ws
M Base U P At Run Cut Sender Hptr ltac:(lia) ltac:(lia) E ltac:(lia) Stable)as(End & W).
split;[exact End|rewrite W,Mem;reflexivity]. }
pose proof(proj1(Keep bs ltac:(lia)ltac:(lia)))as End.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
assert(Dom:memaddrs t=memaddrs alloc)by(rewrite Domain,(proj2 Ms);symmetry;exact(proj2(path_mapped _ _ _ _ M Before))).
assert(Be:be t=be alloc)by(rewrite Byte,(Qze0d.reached_byte_order _ _ _ _ At);symmetry;exact(Qze0d.reached_byte_order _ _ _ _ Before)).
assert(Names:forall name,List.In name [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)name=FLOOKUP(globals alloc)name).
{ intros name [<-|[<-|[<-|[<-|[]]]]];
first [rewrite(globals_check_sound _ _ (preserves_key_sound _ 24) _ (proj1 sender_globals)s t None(proj1 Ms)Run)
|rewrite(globals_check_sound _ _ (preserves_key_sound _ 24) _ (proj2 sender_globals)s t None(proj1 Ms)Run)
|rewrite(globals_check_sound _ _ (preserves_key_sound _ 24) _ (proj1 sender_directory_globals)s t None(proj1 Ms)Run)
|rewrite(globals_check_sound _ _ (preserves_key_sound _ 24) _ (proj2 sender_directory_globals)s t None(proj1 Ms)Run)];
rewrite G,FLOOKUP_UPDATE;reflexivity. }
assert(Active:active_block_transaction_tables t bs pl rows n bo arr tx log (BuilderKeyBuffer buf)).
{ refine(active_table_frame alloc t bs pl rows n bo arr tx log (BuilderKeyBuffer buf) key hp Group Hkey End Ahead
ltac:(lia) _ _ Dom Be (fun a L E=>proj2(Keep a L E))).
- exact(Names _ (or_introl eq_refl)).
- exact(Names _ (or_intror(or_introl eq_refl))). }
split;[exact(allocated_sender_query extra key Al ltac:(pose proof(w2n_lt hp);lia))|].
split.
- refine(ordinary_mark_layout_extend alloc t bs pl rows n bo arr tx log buf extra (sender_regions extra key) key hp
Layout Active Hkey End ltac:(lia) Dom Be (fun a L E=>proj2(Keep a L E)) _).
intros b len [Old|[-> ->]];[now left|right;change(w2n sponge_frontier)with 2701132496 in Sponge;lia].
- split;[lia|split;[exact(fun a L E=>proj2(Keep a L E))|]].
intros cell directory floor Below Scan.
exact(scan_catalog_above_block alloc t bs pl rows n bo arr tx log buf cell directory floor key hp
(path_mapped _ _ _ _ M Before) Group Scan Below Hkey End Ahead ltac:(lia) Dom Be (fun a L E=>proj2(Keep a L E)) Names).
Qed.
End Qz1830.

Module Qz1831.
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
Import Qzffd Qz7da Qz7d9 Qz7b1 Qz7b3.
Import Qz12c Qz950 Qz87a Qzffc Qz8e Qz339 Qz33b Qz25e.
Import alignment.
Import Qz1d1 Qz2e3 Qz505 Qza1 Qz489 Qz78e Qz785 Qz30f Qz487 Qz256 Qz255.
Import Qz2ef Qz1e2 Qzfff Qz1000 Qz7d2 Qz7b4 Qz5d4 Qz5d8 Qz5d7 Qz5d6 Qz432 Qz7da.
Import Qz1001.
Import Qz1003 Qz1c6.
Import Qz10ae.
Import Qz10af Qz157b Qz24e Qz1db Qzbfd Qz33f Qz310 Qzb2e Qz10ad Qz7ad Qz1d6 Qzffe Qz248.
Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Import Qz180d Qz3d5 Qzbfc.
Section Path.
Context {F:Type}(mark:prog 64->bool) (goal:prog 64) (last:state 64 F).
Lemma seq_prefix_step a b s:caller_path mark goal last(Seq a b)s ->mark(Seq a b)=false ->
exists mid,evaluate(a,s)=(None,mid) /\caller_path mark goal last b mid.
Proof. intros Path Off;inversion Path;subst;try congruence;eauto. Qed.
Lemma binding_prefix_step k sh f args b s:caller_path mark goal last(DecCall k sh f args b)s ->
mark(DecCall k sh f args b)=false ->
exists pc ls rt v mid,Qz1d0.entry_call s f args pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\ shape_of v=sh /\
caller_path mark goal last b(set_var k v(set_locals(locals s)mid)).
Proof. intros Path Off;inversion Path;subst;try congruence;eauto 9. Qed.
Lemma marked_sequence_stop a b s:caller_path mark goal last(Seq a b)s ->mark(Seq a b)=true ->goal=Seq a b /\last=s.
Proof. intros Path On;inversion Path;subst;auto;congruence. Qed.
End Path.
End Qz1831.

Module Qz1832.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qz1d0 Qz1d1 Qz509 Qz34e Qz248 Qzf Qzd Qz3bc Qz459.
Section Spine.
Variables (mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_binding_spine(p:prog 64):bool:=
if mark p then match p with DecCall _ _ f _ b=>allowed f &&excludes_site mark allowed b|_=>false end else
match p with Seq a b=>excludes_site mark allowed a &&checked_binding_spine b
|Dec _ _ _ b=>checked_binding_spine b|DecCall _ _ f _ b=>allowed f &&checked_binding_spine b|_=>false end.
Hypothesis closed:forallb(excluded_entry mark allowed)(functions guestAst)=true.
Lemma binding_spine_path {F} p:checked_binding_spine p=true ->forall(s t:state 64 F) goal,
code s=guest_table ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;
destruct(reach_first _ _ _ _ Reach)as[(<- & <-)|(q & u & Edge & Tail)];try solve[apply at_mark;exact Mark];
pose proof(child_code _ _ _ _ C Edge)as Cu;
cbn[checked_binding_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+ pose proof(excluded_reach mark allowed closed _ _ _ _ Cu L Tail);congruence.
+ eapply after_seq;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst;exfalso.
+ match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(excluded_reach mark allowed closed _ _ _ _ Cu No Tail);congruence.
+ pose proof(excluded_reach mark allowed closed _ _ _ _ Cu R Tail);congruence.
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+ match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>pose proof(excluded_body mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(excluded_reach mark allowed closed _ _ _ _ Cu No Tail);congruence.
+ eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
End Spine.
End Qz1832.

Module Qz1833.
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
Import Qzffd Qz7da Qz7d9 Qz7b1 Qz7b3.
Import Qz12c Qz950 Qz87a Qzffc Qz8e Qz339 Qz33b Qz25e.
Import alignment.
Import Qz248 Qzffe Qz1db Qzb2e Qz1d1 Qz2e3 Qz24e Qz505 Qza1 Qz489 Qz78e Qz785 Qz30f Qz487 Qz256 Qz255.
Import Qz2ef Qz1e2 Qzfff Qz1000 Qz7d2 Qz7b4 Qz5d4 Qz5d8 Qz5d7 Qz5d6 Qz432 Qz7da.
Import Qz310 Qz33f Qz1001.
Import Qz1003 Qz1c6.
Import Qz10ad Qz10ae Qz1d6.
Import Qz10af Qz10b4 Qz10b0 Qz9b0 Qz342 Qz4b6 Qz2ec Qz509 Qz1832.
Definition indexed_payload high:=if high:bool then receipt_second else receipt_first.
Example receipt_index_checks:
forallb(excluded_entry transaction_route_mark outside_transaction_entry)(functions guestAst)=true /\
checked_binding_spine transaction_route_mark outside_transaction_entry tx_body=true /\
incoming_slot transaction_route_mark(strlit "index")tx_body=true /\
forall high,incoming_slot(payload_parent(indexed_payload high))(strlit "index")receipt_prefix=true.
Proof. repeat split;try (vm_compute;reflexivity);destruct high;vm_compute;reflexivity. Qed.
Lemma reached_receipt_index {F} high (s u:state 64 F):
code s=guest_table ->reached receipt_prefix s (Store(receipt_field_address high)(receipt_field_source high))u ->
FLOOKUP(locals u)(strlit "index")=FLOOKUP(locals s)(strlit "index").
Proof.
intros C At;set(k:=indexed_payload high).
assert(K:payload_mark k(Store(receipt_field_address high)(receipt_field_source high))=true)by(destruct high;reflexivity).
destruct(receipt_payload_sites k)as(Origin & Closed & Check & _).
destruct(receipt_parent _ _ _ _ _ Origin C At K)as(p & x & Parent & Edge & Seen).
pose proof(spine_caller_path _ _ Closed _ Check _ _ _ C Parent Seen)as Way.
pose proof(incoming_slot_sound _ _ _ _ _ _ Way (proj2(proj2(proj2 receipt_index_checks))high))as Name.
destruct p;try discriminate Seen;cbn [payload_parent]in Seen;apply andb_true_iff in Seen as(L & R).
apply negb_true_iff in R;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E ->]|[E _]];subst;congruence.
Qed.
End Qz1833.

Module Qz1834.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd.

Import Qz248 Qz34e.
Import Qz10f9 Qz342.
Import Qz1149 Qz15 Qzcf9 Qzcf0 Qz9b0.
Import Qz10fa.
Import Qz10dc Qzc93.
Example receipt_allocation_unique_check:
forallb(excluded_entry receipt_alloc_mark outside_beacon)(functions guestAst)=true /\
guest_sites(fun p=>negb(separated receipt_alloc_mark outside_beacon p)) Qz15.entry_call=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem unique_receipt_allocation {F}(start s t:state 64 F):
code start=guest_table ->reached Qz15.entry_call start receipt_alloc s ->reached Qz15.entry_call start receipt_alloc t ->s=t.
Proof.
intros C A B;destruct receipt_allocation_unique_check as(Closed & Static).
exact(unique_marked_state _ _ Closed Qz15.entry_call start receipt_alloc s t C Static eq_refl A B).
Qed.
End Qz1834.

Module Qz1835.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc8e Qzc8f Qzc91 Qz208 Qz209 Qzc93 Qz351 Qz34e Qz76 Qz30c Qz70 Qzc92 Qzc Qz3ce.
Open Scope N_scope.
Import Qzc94 Qz509.
Import Qzb0 Qz1a0 Qz1833 Qz10b4 Qz10b0 Qz10af Qz4b6 Qz30f Qz1832 Qz2ec Qz342 Qz9b0 Qzc93 Qzc95 Qzffe Qz1003 Qz1db Qzfff Qz50f Qz197 Qz1e3.
Import extra.
Import Qz180d Qz7ad Qz1834 Qzbfd Qzbfc Qzbfe Qz16e3.
Definition encoded_parent_route(high:bool):=
[seq_second;seq_second;binding_tail]++(if high then [seq_second] else []).
Definition encoded_parent_node(high:bool):=if high then Seq(descriptor_write true)descriptor_tail else after_transaction_encoding.
Example encoded_parent_checks:forall high,
sole_parent(encoded_store_mark high)(encoded_parent_node high) /\
unique_route(encoded_parent_route high)(path_mark [seq_first](encoded_store_mark high))tx_body(encoded_parent_node high) /\
slot_route(strlit "index")(encoded_parent_route high)tx_body=true.
Proof. destruct high;vm_compute;repeat split;reflexivity. Qed.

Theorem descriptor_store_ordinal {F} high(start u pub:state 64 F)count:
mapped start ->reached Qz15.entry_call start receipt_alloc pub ->has_word pub(strlit "ntx")count ->
reached Qz15.entry_call start(descriptor_write high)u ->
exists j,has_word u(strlit "index")(n2w j) /\ j<w2n count.
Proof.
intros M Pub Count At;destruct(encoded_parent_checks high)as(Parent & Route & Slot).
assert(On:encoded_store_mark high(descriptor_write high)=true)by(destruct high;reflexivity).
destruct(recover_sole_parent _ _ _ _ _ Parent (proj1 M) At On)as(x & Seen & Edge).
destruct(recover_route _ _ _ _ start x Route (proj1 M) Seen)as(en & Entry & Path).
pose proof(lexical_slot _ _ _ _ _ _ _ Route Slot (proj1(path_mapped _ _ _ _ M Entry))Path)as Keep.
assert(U:u=x).
{ destruct high;destruct(seq_child_cases _ _ _ _ _ Edge)as[[E Ex]|[E _]];try discriminate E;exact Ex. }
subst u.
destruct(reached_transaction_history start en M Entry)as(init & head & j & ls & rv & last & Visit & Past & Guard & Id & Cap & Rest).
destruct(count_publication_origin start init M Visit)as(pub2 & Pub2 & _ & Same).
pose proof(unique_receipt_allocation start pub2 pub(proj1 M)Pub2 Pub)as ->.
exists(N.of_nat j);split;[unfold has_word;rewrite Keep;exact Id|].
apply(active_prefix_ordinal start init head j count M Visit Past);[unfold has_word;rewrite Same;exact Count|exact Guard].
Qed.
End Qz1835.

Module Qz1836.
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
Import Qzffd Qz7da Qz7d9 Qz7b1 Qz7b3.
Import Qz12c Qz950 Qz87a Qzffc Qz8e Qz339 Qz33b Qz25e.
Import alignment.
Import Qz1d1 Qz2e3 Qz505 Qza1 Qz489 Qz78e Qz785 Qz30f Qz487 Qz256 Qz255.
Import Qz2ef Qz1e2 Qzfff Qz1000 Qz7d2 Qz7b4 Qz5d4 Qz5d8 Qz5d7 Qz5d6 Qz432 Qz7da.
Import Qz1001.
Import Qz1003 Qz1c6.
Import Qz10ae.
Import Qz10af Qz157b Qz24e Qz1db Qzbfd Qz33f Qz310 Qzb2e Qz10ad Qz7ad Qz1d6 Qzffe Qz248.
Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Import Qz180d Qz3d5.
Import Qz1831 Qz1835 Qzaf Qz10fd Qzbfe Qzb5 Qz180e Qzbfa Qz1e3 Qzbfc Qz16e3.
Lemma balance_index_frame {F}(m enc:state 64 F):
evaluate(set_balance_index,m)=(None,enc) ->memory enc=memory m /\
forall x,x<>strlit "bal_index" ->FLOOKUP(globals enc)x=FLOOKUP(globals m)x.
Proof.
intros Run;unfold set_balance_index in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval m _)as[v|];[|discriminate Run];destruct(is_valid_value _ _ _ _);[injection Run as <-|discriminate Run].
split;[reflexivity|intros x Other;cbn[set_kvar set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence].
Qed.
End Qz1836.

Module Qz1837.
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
Import Qz1d1.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate.
Section FirstCut.
Variables early late:prog 64->bool.
Fixpoint first_before(p:prog 64):option(prog 64):=
if early p then Some p else if late p then None else match p with
|Dec _ _ _ q|DecCall _ _ _ _ q|Seq _ q=>first_before q|_=>None end.
Lemma first_before_marked p:late p=true ->first_before p=if early p then Some p else None.
Proof. destruct p;intro H;cbn [first_before];rewrite H;reflexivity. Qed.
Theorem split_caller_path {F} target(last:state 64 F) p s q:
caller_path late target last p s ->first_before p=Some q ->
exists u,caller_path early q u p s /\caller_path late target last q u.
Proof.
intros Path;induction Path;cbn [first_before];intro Found.
- rewrite(first_before_marked target H)in Found;destruct(early target)eqn:Hit.
+ injection Found as <-;eexists;split;apply at_mark;assumption.
+ discriminate Found.
- destruct(early(Dec k sh e b))eqn:Hit.
+ injection Found as <-;exists s;split;[apply at_mark;exact Hit|eapply after_dec;eassumption].
+ rewrite H in Found;destruct(IHPath Found)as(mid & Left & Right);exists mid;split;[eapply after_dec;eassumption|exact Right].
- destruct(early(Seq a b))eqn:Hit.
+ injection Found as <-;exists s;split;[apply at_mark;exact Hit|eapply after_seq;eassumption].
+ rewrite H in Found;destruct(IHPath Found)as(st & Left & Right);exists st;split;[eapply after_seq;eassumption|exact Right].
- destruct(early(DecCall k sh f args q0))eqn:Hit.
+ injection Found as <-;exists s;split;[apply at_mark;exact Hit|eapply after_bind;eassumption].
+ rewrite H in Found;destruct(IHPath Found)as(st & Left & Right);exists st;split;[eapply after_bind;eassumption|exact Right].
Qed.
End FirstCut.
Import Qz1d0.
Lemma cut_binding_edge {F} mark target(u s:state 64 F) key sh f args tail:
mark(DecCall key sh f args tail)=false ->caller_path mark target u (DecCall key sh f args tail)s ->
exists pc ls rt val z,Qz1d0.entry_call s f args pc ls rt /\evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
let bound:=set_var key val(set_locals(locals s)z)in
child_run(DecCall key sh f args tail)s tail bound /\caller_path mark target u tail bound.
Proof. intros No Path;inversion Path;subst;try congruence;eexists _,_,_,_,_;split;[eassumption|split;[eassumption|split;[eapply continuation_run;first[eassumption|reflexivity]|eassumption]]]. Qed.
End Qz1837.

Module Qz1838.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz14d4 Qz13fc Qz14fe Qz14fd Qz14ff Qz150a Qz150b Qz1459 Qzd71 Qzc9d Qzca8 Qz3ce Qz1d0 Qz1a0 Qz96 Qz45f Qz30c Qz7ca Qza0 Qz9d9 Qz9d Qz45e Qz1e Qz15 Qzf Qzd Qz1dd Qz2ef Qz7cd Qz9b Qzaf Qz957 Qz257 Qz84f Qzd39 Qz432 Qzd16 Qza07 Qzd0b.
Open Scope N_scope.

Import Qz819 Qzc4 Qz12c Qz150d Qz17f6 Qz17f7.

Import Qz17f8 Qz1d4 Qz1006 Qz1755 Qz17fa Qzfff Qz78e.

Import Qz17fc Qzd16 Qza07 Qzd6a.
Import Qz17fb Qzc42 Qza0c Qza12 Qz1457 Qz1448 Qzd78 Qzd7e Qz848 Qzc45 Qz84d Qz1509 Qz13fc.
Import Qz17fd Qzd7b Qz145a Qzf0f Qz14ff.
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
Import Qza01.
Import Qz180e Qzd73 Qzc44 Qzc45 Qz145a Qzd78.
Lemma initial_block_instances_end {F}(s:state 64 F)hp bs pl rows n bo arr dst:
sourceBase<=w2n bs ->initial_block_tables s bs ->w2n(block_key_address bs)<=w2n dst ->misses_block_instances s hp bs pl rows n bo arr dst.
Proof.
intros Base(Start & End & Records) Bound log buf items Group Rows q In b len Seg [Lo Hi].
destruct(record_instances s bs (block_key_address bs)(block_rows++[account_index_table])(heap_next bs(n2w 80))
ltac:(lia) block_row_compatible Records)as(initial & Bind & Ordered).
assert(Eq:items=initial).
{ apply(bound_instance_list_unique s hp (block_key_address bs)bs _ items initial Rows Bind).
- intros item Member;exact(proj1(proj1 Group item Member)).
- intros item Member;destruct(ordered_instance_range s _ _ _ item Ordered Member)as(stop & _ & Max & Ready).
exact(instance_grow_floor s stop _ item Ready Max). }
subst items;destruct(ordered_instance_range s _ _ _ q Ordered In)as(stop & _ & Max & Ready).
destruct(instance_span s stop q b len Ready Seg);lia.
Qed.
End Qz1838.

Module Qz1839.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qz1449 Qza12 Qzd7a Qz81c Qz803 Qz7fc Qza0c Qz819 Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qz1a0 Qzd Qzf.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Local Abbreviation setter := (function_body guestFn_htab_set).
Import Qz144a Qz180e Qz145a Qzc45 Qzc42 Qz84d Qzd78 Qz1448 Qzc44 Qz1838 Qza01 Qz1d6 Qz96.
Import Parameters.
Definition receipt_region_size (bo req:word 64):=w2n req+128-w2n bo.
Definition with_receipt_region owns (bo req b:word 64)(bytes:N):Prop:=
owns b bytes \/(b=bo /\bytes=receipt_region_size bo req).
Definition receipt_separated_items (bo req:word 64)(items:list table_instance):=
forall q,List.In q items ->forall b bytes,instance_segments q b bytes ->
segment_apart bo(receipt_region_size bo req)b bytes.
Lemma extend_receipt_group {F}(s:state 64 F)hp owns items bo req:
instance_group s hp owns items ->receipt_separated_items bo req items ->
instance_group s hp (with_receipt_region owns bo req)items.
Proof.
intros(G & Peers) Gap;split;[|exact Peers].
intros q In;destruct(G q In)as(R & Apart);split;[exact R|].
intros base len b n [Old|[-> ->]] Seg;[exact(Apart base len b n Old Seg)|exact(Gap q In b n Seg)].
Qed.





Import Qz848 Qzd7e Qz150a.
Lemma ordered_receipt_gap {F}(s:state 64 F)lo hi items bo req:
ordered_instances s lo hi items ->
w2n hi<=w2n bo \/ (w2n bo<=w2n req /\w2n req+128<=w2n lo) ->
receipt_separated_items bo req items.
Proof.
intros Ordered Side q In b len Seg.
destruct(ordered_instance_range s hi items lo q Ordered In)as(stop & Min & Max & Ready).
destruct(instance_span s stop q b len Ready Seg).
unfold segment_apart,receipt_region_size;destruct Side as[Before|[Order After]];[right|left];lia.
Qed.


Lemma combine_receipt_gap bo req old fresh:
receipt_separated_items bo req old ->receipt_separated_items bo req fresh ->
receipt_separated_items bo req(old++fresh).
Proof.
intros Old Fresh q In;apply in_app_or in In as[O|N];[exact(Old q O)|exact(Fresh q N)].
Qed.
End Qz1839.

Module Qz183a.
Import Qzd77.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qz144a Qzd7a Qza12 Qzc42 Qza0c Qz819 Qz1bd Qz1a0 Qz96 Qzd79 Qzd78 Qz89e Qzc45 Qz84b Qzd7b Qz848 Qz84d Qzd8b Qzd7f Qz12c Qz1e Qz15 Qz1d0 Qz1dd Qz1e3 Qza0 Qz2ef Qzb Qz9b Qzd Qzf Qz257 Qz957 Qz9a7.
Open Scope N_scope.
Local Abbreviation union_body := (function_body guestFn_htab_union_into).
Import Qz15d5 Qz1839 Qz145a.
Definition active_receipt_gap {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=
forall hp old fresh,
List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row s tx)tx_rows fresh ->
instance_group s hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
receipt_separated_items bo arr(old++fresh).



Import Qz180e Qz1509.
End Qz183a.

Module Qz183b.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.

Import Qz14fe Qz14fd Qz1531 Qz14eb Qz13fc Qz1532 Qz156d.

Import Qz183a Qz1839 Qz150a Qza0c.

Theorem descriptor_gap_scan_layout {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
let builder:=BuilderKeyBuffer buf in
mapped s ->active_block_transaction_tables s bs pl rows n bo arr tx log builder ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
active_receipt_gap s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n bo ->w2n arr<=w2n tx ->w2n arr<=floor ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory t a=memory s a) ->
active_block_transaction_tables t bs pl rows n bo arr tx log builder /\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor /\
active_receipt_gap t bs pl rows n bo arr tx log builder /\
forall extra,ordinary_mark_layout bs pl rows n bo arr tx log buf extra s ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra t.
Proof.
intros builder M Group (hp & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions)
Gap Before After FloorHi Gl Dom Byte Keep.
destruct Group as(h & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & Unique & Gr & Range).
unfold heap_ptr_at in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
set(owns:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)in *.
pose proof(Gap hp old fresh Bl Tr Gr)as Sep.
assert(Top:heap_ptr_at t hp)by(unfold heap_ptr_at;rewrite Gl;exact(proj1 Dir)).
assert(Bl':List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Bl].
intros r I;apply in_app_or in I as[I|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tr':List.Forall2(represents_block_row t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x [L E];apply Keep;lia]|exact Tr].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Gr':instance_group t hp owns(old++fresh)).
{ apply(group_data_frame s t hp hp _ _ Gr (N.le_refl _) Dom Byte).
intros r b len a I Seg [Lo End];pose proof(Sep r I b len Seg).
unfold segment_apart,receipt_region_size in *;apply Keep;lia. }
assert(Agree:forall top os fs,List.Forall2(represents_block_row t bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row t tx)tx_rows fs ->instance_group t top owns(os++fs) ->old=os /\fresh=fs).
{ intros top os fs B T G;exact(record_groups_agree t hp top bs tx _ _ old fresh os fs owns owns Bl' Tr' Gr' B T G). }
assert(Gt:active_block_transaction_tables t bs pl rows n bo arr tx log builder).
{ exists hp,old,fresh;rewrite Gl;exact(conj Top(conj A(conj Limit(conj BsEnd(conj TxEnd(conj Bs(conj Ts(conj Bl'(conj Tr'(conj Unique(conj Gr' Range))))))))))).
}
split;[exact Gt|split;[|split]].
2:{ intros top os fs B T G;destruct(Agree top os fs B T G)as(<- & <-);exact Sep. }
2:{ intros extra (_ & Size & Apart);split;[exact Gt|split].
- intros top H;apply Size;unfold heap_ptr_at in H|-*;rewrite Gl in H;exact H.
- intros top os fs H B T G;destruct(Agree top os fs B T G)as(<- & <-);exact(Apart hp old fresh (proj1 Dir) Bl Tr Gr). }
exists hp,parts,records,zones;split.
+ refine(catalog_directory_piece_frame s t hp hp directory parts parts records zones Dir M Dom Byte Top
(N.le_refl _)(or_introl eq_refl) ltac:(rewrite Gl;reflexivity) _).
intros b len Piece a [Lo End];pose proof(catalog_read_piece_floor s hp directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Floor b len Piece);apply Keep;lia.
+ split.
* destruct Snap as(os & fs & B & T & G & OldSep).
destruct(record_groups_agree s hp hp bs tx _ _ old fresh os fs owns owns Bl Tr Gr B T G)as(<- & <-).
exists old,fresh;exact(conj Bl'(conj Tr'(conj Gr' OldSep))).
* split;[|exact(conj Floor(conj Bound Regions))].
intros top os fs H B T G;unfold heap_ptr_at in H;rewrite Top in H;injection H as <-.
destruct(Agree hp os fs B T G)as(<- & <-).
destruct(Ix hp old fresh(proj1 Dir)Bl Tr Gr)as(r & Name & Width & Start & Ready & Apart & Scratch & Safe).
exists r;rewrite Gl;split;[exact Name|split;[exact Width|split;[exact Start|split;[|exact(conj Apart(conj Scratch Safe))]]]].
pose proof Ready as(Base & W & Wide & Content);split;[exact Base|split;[exact W|split;[exact Wide|]]].
refine(table_contents_frame s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _) W eq_refl Dom Byte _).
intros b len a Seg [Lo End];pose proof(instance_segment_after_header s hp r Ready b len Seg);apply Keep;lia.
Qed.
End Qz183b.

Module Qz183c.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz2e3 Qz33f.
Local Abbreviation mark:=(binding_name "sender").
Theorem descriptor_path_to_sender_layout {F}(start st alloc pub:state 64 F)count txs bs pl rows n bo arr tx log buf cell directory floor:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start after_transaction_encoding st ->
caller_path mark sender_allocation alloc after_transaction_encoding st ->
reached Qz15.entry_call start receipt_alloc pub ->has_word pub(strlit "ntx")count ->
w2n bo+88<=w2n txs ->w2n txs+w2n count*16+16<=w2n arr ->
FLOOKUP(globals st)(strlit "bo")=Some(ValWord bo) ->memaddrs st(bo+n2w 24)%w ->gas_cell st bo 24=Word txs ->
w2n bs+80<=w2n bo ->w2n arr<=w2n tx ->w2n arr<=floor ->
active_receipt_gap st bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_block_transaction_tables st bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog st bs pl rows n bo arr tx log buf cell directory floor ->
active_block_transaction_tables alloc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog alloc bs pl rows n bo arr tx log buf cell directory floor /\
(forall a,(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory alloc a=memory st a) /\
forall extra,ordinary_mark_layout bs pl rows n bo arr tx log buf extra st ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra alloc.
Proof.
intros M B At Path Pub Count Lo Hi Bo Dom Slot Bs Tx Floor Gap Group C.
change after_transaction_encoding with(Seq(descriptor_write false)(Seq(descriptor_write true)descriptor_tail))in Path.
destruct(seq_prefix_step _ _ _ _ _ _ Path eq_refl)as(mid & First & Rest).
destruct(seq_prefix_step _ _ _ _ _ _ Rest eq_refl)as(v & Second & Tail).
assert(Root:reached Qz15.entry_call start(descriptor_write false)st)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(descriptor_store_ordinal false start st pub count M Pub Count Root)as(j & Index & J).
destruct(proj2(reached_encoded_record start st M B At))as(bytes & len & Enc).
assert(L:w2n(slice_address txs(n2w j))=w2n txs+j*16)
by(rewrite(proj1(descriptor_offset txs j 8));apply frame_slot_offset;pose proof(w2n_lt arr);lia).
assert(H:w2n(slice_address txs(n2w j)+n2w 8)%w=w2n txs+(j*16+8))
by(rewrite(proj2(descriptor_offset txs j 8));apply frame_slot_offset;pose proof(w2n_lt arr);lia).
assert(Ne:(bo+n2w 24)%w<>slice_address txs(n2w j)).
{ intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(w2n_lt txs);lia);lia. }
destruct(descriptor_stores_frame st mid v bo txs j bytes len Bo Dom Slot Index Ne Enc First Second)as(Gv & Dv & Bv & Keep).
assert(AtV:reached Qz15.entry_call start descriptor_tail v).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact First]|apply seq_right_run;exact Second]. }
pose proof(cut_path_reaches _ _ _ _ _ Tail)as Reach.
pose proof(reached_trans _ _ _ _ _ _ AtV Reach)as AtA.
pose proof(path_mapped _ _ _ _ M AtV)as Mv.
pose proof(path_mapped _ _ _ _ M AtA)as Ma.
pose proof(arithmetic_prefix_data _ _ _ _ _ Tail chain_id_prefix_read_only (proj1 Mv))as Data.
assert(Frame:forall a,(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory alloc a=memory st a).
{ intros a Region;rewrite(f_equal fst Data:memory alloc=memory v);apply Keep;intro Eq;subst a;lia. }
destruct(descriptor_gap_scan_layout st alloc bs pl rows n bo arr tx log buf cell directory floor (path_mapped _ _ _ _ M At)
Group C Gap Bs Tx Floor (eq_trans(f_equal snd Data)Gv)
ltac:(rewrite(proj2 Ma),<-(proj2 Mv);exact Dv)
ltac:(rewrite(Qze0d.reached_byte_order _ _ _ _ AtA),<-(Qze0d.reached_byte_order _ _ _ _ AtV);exact Bv)
Frame)as(Ga & Ca & _ & Regions).
exact(conj Ga(conj Ca(conj Frame Regions))).
Qed.
End Qz183c.

Module Qz183d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Local Abbreviation body:=(transaction_after_fresh false).
Local Abbreviation mark:=(binding_name "sender").
Local Abbreviation encoder:=(function_body guestFn_encode_transaction).
Definition lookup_globals:=[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false;strlit "bo"].
Local Example encode_keeps_globals:forallb(fun key=>call_global_check key(preserves_key key 24)encoder)lookup_globals=true.
Proof. vm_compute;reflexivity. Qed.
Local Example encode_decl:FLOOKUP guest_table(strlit "encode_transaction")=
Some([(strlit "tx",One)],(encoder,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.

Theorem ordinary_encoder_to_descriptors {F}(start m alloc:state 64 F)lower:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->reached Qz15.entry_call start body m ->
lower<=clock m ->caller_path mark sender_allocation alloc body m ->
exists st,caller_path mark sender_allocation alloc after_transaction_encoding st /\
reached Qz15.entry_call start after_transaction_encoding st /\
mapped st /\ FLOOKUP(globals st)(strlit "bo")=FLOOKUP(globals m)(strlit "bo") /\
forall hp,heap_ptr_at m hp ->
(forall a,w2n a+8<=w2n hp ->memory st a=memory m a) /\
forall bs pl rows n bo arr tx log buf cell directory floor,
active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
withdrawal_scan_catalog m bs pl rows n bo arr tx log buf cell directory floor ->
active_block_transaction_tables st bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog st bs pl rows n bo arr tx log buf cell directory floor /\
forall extra,ordinary_mark_layout bs pl rows n bo arr tx log buf extra m ->ordinary_mark_layout bs pl rows n bo arr tx log buf extra st.
Proof.
intros M B U P At Cut Path.
change body with(Seq set_balance_index from_encoding)in Path.
destruct(seq_prefix_step _ _ _ _ _ _ Path eq_refl)as(enc & Index & Tail).
change from_encoding with(DecCall(strlit "enc")(Comb[One;One])(strlit "encode_transaction")
[Var Local(strlit "tx")]after_transaction_encoding)in Tail.
destruct(cut_binding_edge mark sender_allocation alloc enc (strlit "enc")(Comb[One;One])(strlit "encode_transaction")[Var Local(strlit "tx")] after_transaction_encoding eq_refl Tail)as(pc & ls & rt & v & last & Enter & Run & Edge & Way).
pose proof(path_mapped _ _ _ _ M At)as Mm.
pose proof(mapped_preserved _ _ _ _ Index Mm)as Me.
destruct Enter as(vs & Args & Look & Tick);rewrite(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Me) encode_decl Look)in Run.
set(st:=set_var(strlit "enc")v(set_locals(locals enc)last)).
assert(Names:forall key,List.In key lookup_globals ->FLOOKUP(globals st)key=FLOOKUP(globals m)key).
{ intros key In;pose proof encode_keeps_globals as All;rewrite forallb_forall in All.
change(FLOOKUP(globals last)key=FLOOKUP(globals m)key).
rewrite(full_globals_sound key _ (preserves_key_sound key 24) encoder (All key In)
(set_locals ls(dec_clock enc)) last _ (proj1 Me) Run).
apply(proj2(balance_index_frame m enc Index));destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate. }
exists st;split;[exact Way|split].
- eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;exact Index]|exact Edge].
- split;[exact(mapped_preserved _ _ _ _ Run Me)|split;[apply Names;cbn[lookup_globals List.In];tauto|]].

intros hp Hp.
destruct(ordinary_prefix_arenas start m lower M B U P At Cut)as(h & fp & sp & Ap & O).
pose proof(proj1 Ap)as H;unfold heap_ptr_at in Hp;rewrite Hp in H;injection H as <-.
destruct(balance_index_frame m enc Index)as(Mem & Gl).
assert(Ae:arena_pointers enc hp fp sp).
{ destruct Ap as(A & Fp & Sp);unfold arena_pointers;rewrite !Gl by discriminate;auto. }
destruct(wrapper_encoding_frame (set_locals ls(dec_clock enc))last hp fp sp v Me Ae O Run)as(top & Post & Ord & Grow & Low).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory st a=memory m a).
{ intros a End;change(memory last a=memory m a);rewrite(Low a End);exact(f_equal(fun x=>x a)Mem). }
split;[exact Keep|].
intros bs pl rows n bo arr tx log buf cell directory floor Group C.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
destruct(evaluate_invariants _ _ _ _ Index)as(Di & _ & Bi & _).
pose proof Ord as(_ & Limit & _ & _ & _ & Al & _).
destruct(active_catalog_older_frame m st hp top bs pl rows n bo arr tx log buf cell directory floor Mm Group C Hp (proj1 Post)
Al (conj Grow Limit)(eq_trans D Di)(eq_trans Byte Bi)(fun a _ H=>Keep a H)
ltac:(intros key In;apply Names;cbn[lookup_globals List.In]in *;tauto))as(Gt & Ct).
split;[exact Gt|split;[exact Ct|]];intros extra L.
exact(ordinary_mark_layout_older m st bs pl rows n bo arr tx log buf extra hp top L Gt Hp (proj1 Post)
Grow(eq_trans D Di)(eq_trans Byte Bi)(fun a _ H=>Keep a H)).
Qed.
End Qz183d.

Module Qz183e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15ac Qz150d Qzd71 Qzd5b Qz15 Qzcf9 Qzcf0 Qz1db Qzcfb Qz112f Qz9d1 Qz9d3 Qzd1a Qzd02 Qzd04 Qz9af Qz257 Qz1e Qz26 Qz1dd Qz1d0 Qzf Qzd Qz2ef Qza0 Qz1e3 Qzb Qz45f Qz7ca Qz45e Qza01 Qzd6c Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz114a Qz131b Qz1301 Qzebb.
Import Qz8a6 Qz9f8 Qz12f8 Qz1319 Qz130e.
Theorem beacon_witness_scratch_order input ctxt s0 k b sys lower ws bs:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start beacon_call_site b ->
reached Qz15.entry_call start(function_body guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
FLOOKUP(globals b)(strlit "ws")=Some(ValWord ws) ->
FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->
w2n sponge_frontier<=w2n ws /\ w2n ws+8<=w2n bs /\
exists nib,FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib) /\
w2n nib+64<=w2n ws.
Proof.
intros D start B Sys Cut U P Ws Bs.
destruct(initialized_ordered_replay_block input ctxt s0 k sys lower D Sys Cut U P)
as(first & hp & owner & lo & hi & base & row & Site & _ & _ & Layout & Order).
pose proof(unique_beacon_call_state start b first (evaluate_decls_functions _ guestAst s0 D) B Site)as <-.
destruct Layout as(_ & _ & Front & Earlier & _ & W & Registered & G & _).
rewrite Ws in W;injection W as <-. rewrite Bs in G;injection G as <-.
destruct Registered as(_ & _ & _ & Scratch & _).
split;[lia|split;[exact(proj1 Order)|]].
destruct(initialized_beacon_witness_cache_with_registry input ctxt s0 k sys lower D Sys Cut U P)
as(b0 & hp0 & ws0 & bs0 & bo & item & Site0 & Path & H & Limit & Bs0 & Older & Work & Cache & Rest).
destruct Work as(_ & _ & _ & nib & Nib & _).
exists nib;split;[exact Nib|specialize(Scratch nib Nib);lia].
Qed.
End Qz183e.

Module Qz183f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzc81 Qzc7f Qza37 Qzc82 Qz9b0 Qz9af Qz9b1 Qz1e3 Qz1d0 Qz1dd Qz30f Qz248 Qz342 Qz15 Qz9f9 Qz8e Qza2 Qza1 Qzd Qzf Qzb Qz2c0 Qz459 Qz2fc Qz12c Qz1d4 Qz9fa.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz351 Qzd55.
Import SourceSemantics.
Import Qzc7e Qz9fb Qza02 Qz45e Qz1a0 Qz9b Qzba4 Qzb67 Qzba5 Qzc80 Qz26 Qzbe5.
Import Qz96 Qz1064 Qzc07 Qzc08.
Theorem initialized_header_transaction_spans input ctxt s0 k h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start header_binding h ->
exists hdr si pl arr n,
heap_ptr_at h hdr /\w2n hdr<=w2n heap_limit /\sponge_block_table h hdr /\has_word h(strlit "si")si /\
memory h si=Word pl /\w2n sponge_frontier<=w2n pl /\w2n pl+48<=w2n hdr /\
memory h(pl+n2w 32)%w=Word arr /\memory h(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) /\w2n arr+16*n<=w2n hdr /\indexed_descriptor_values h arr hdr n /\Qzc07.descriptors_below_payload h arr n pl /\
w2n si+96<=w2n pl /\w2n pl+136<=w2n hdr /\descriptor_order start hdr (pl+n2w 32)%w /\w2n sponge_frontier<=w2n si /\descriptor_order start hdr si /\(0<n ->w2n pl+136<=w2n arr).
Proof.
intros D start Root;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C Root)as(st & Reach & Route).
destruct(initialized_empty_sponge_table input ctxt s0 k st D Reach)as(hdr & H & Hi & Layout).
destruct(initialized_setup_descriptors_with_witness input ctxt s0 k st D Reach)
as(si & pl & fin & key & Si & Pl & Obj & Gap & Key & Front & Room & (hp & Hp & Floor & _) & (Size & arr & n & Arr & Num & Bound & Order & Fits & [Raw Ranges]) & Witness).
unfold heap_ptr_at in H;rewrite H in Hp;injection Hp as <-.
destruct(header_binding_scan_data st h pl arr n (path_code _ _ C _ _ Reach) Pl Arr Num ltac:(lia) Route)
as(Pos & Mem & Gl & Dom & Byte & Loc).
exists hdr,si,pl,arr,n;split;[unfold heap_ptr_at;rewrite Gl;exact H|split;[exact Hi|]].
split;[apply(sponge_block_table_frame st h hdr hdr Layout (N.le_refl _));[rewrite Gl;reflexivity|exact Dom|intros;rewrite Mem;reflexivity]|].
split;[unfold has_word;rewrite Loc;exact Si|];rewrite Mem;split;[exact Obj|split;[lia|split;[lia|split;[exact Arr|split;[exact Num|split;[lia|]]]]]].
split.
- intro Nonempty;specialize(Order Nonempty);split;[lia|right;intros k' K';unfold start in K';rewrite Key in K';injection K' as <-;lia].
- split;[lia|split].
+ apply(validate_scanned_descriptors st h arr fin hdr n Raw Pos);[lia|lia|intros;rewrite Mem;auto].
+ split;[unfold Qzc07.descriptors_below_payload;rewrite Mem;exact Ranges|].
split;[exact Gap|split;[lia|split]].
* right;intros k' K';unfold start in K';rewrite Key in K';injection K' as <-;rewrite frame_slot_offset by(pose proof(w2n_lt hdr);lia);lia.
* split;[lia|split;[right;intros k' K';unfold start in K';rewrite Key in K';injection K' as <-;lia|exact Order]].
Qed.
End Qz183f.

Module Qz1840.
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
Import Qza16 Qza1e Qza1f Qza20 Qza29 Qz45e Qza17.
Import Qzb2d.
Import Qzb4a Qzb2f.
Import Qza2a Qz7ca Qz2bf Qzb49 Qzb62 Qzb5e Qzb65 Qzc84 Qzc85 Qzc86 Qzc88 Qzc89 Qzb2e Qz311 Qza14 Qz936 Qz1d1.
Import Qzb67 Qzba4 Qzd48 Qzd49 Qzd4b Qzd43 Qzd44 Qzd53.
Import Qzd54 Qzc07 Qz6a7.
Theorem returning_header_spans input ctxt s0 k en fin hdr si pl arr n ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start payload_header_body en ->heap_ptr_at en hdr ->w2n hdr<=w2n heap_limit ->sponge_block_table en hdr ->
has_word en(strlit "si")si ->memory en si=Word pl ->w2n sponge_frontier<=w2n pl ->w2n pl+48<=w2n hdr ->
memory en(pl+n2w 32)%w=Word arr ->memory en(pl+n2w 40)%w=Word(n2w n) ->n<=2^32 ->
(0<n ->w2n sponge_frontier<=w2n arr /\descriptor_order start hdr arr) ->w2n arr+16*n<=w2n hdr ->
indexed_descriptor_values en arr hdr n ->descriptors_below_payload en arr n pl ->
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->
descriptors_below_payload fin arr n pl.
Proof.
intros D start Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Order Room V Rows Prior Saved Run Time j J.
destruct(Rows j J)as(ptr & len & P & L & R).
set(slot:=(arr+n2w(16*j))%w).
assert(S:w2n slot=w2n arr+16*j)by(unfold slot;apply frame_slot_offset;pose proof(w2n_lt hdr);lia).
assert(Len:(slot+n2w 8)%w=tx_length_cell arr j)by(unfold tx_length_cell,slot;rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
destruct(Order ltac:(lia))as(Floor & O).
assert(Ord:descriptor_order start hdr slot)by(destruct O as[Low|Keys];[left;lia|right;intros key H;specialize(Keys key H);lia]).
destruct(returning_header_pair input ctxt s0 k en fin hdr si pl arr n ret lower slot ptr len D Site Hp Cap Table Si Obj PlLo PlHi Arr Count Bound Order Room V (conj P (eq_ind_r (fun a=>memory en a=Word len) L Len)) ltac:(lia) ltac:(lia) Ord Prior Saved Run Time)as(P2 & L2).
exists ptr,len;rewrite Len in L2;auto.
Qed.
End Qz1840.

Module Qz1841.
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
Import Qzf Qzd Qzb Qz96 Qzc0 Qz1d1 Qz1d5 Qz197 Qz8e Qzc4 Qz1d0 Qz1e Qz9b Qz505 Qz163 Qz5fc Qz5fd Qz5fe Qz5ff Qz5e5 Qz76 Qz5cd Qzb1 Qz22 Qz8b Qz343 Qz351 Qz1db Qz614 Qz15.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import Qz610 Qza1 Qz627 Qz626 Qz628 Qz1d1 Qzd6 Qzc7 Qz99 Qz8a.
Import Qzb0 Qz611 Qz612 Qz2ef Qz2c1 Qz163 Qz61d Qz9b Qz9d Qz1a0.
Import Qz2c0 Qz12c Qz613 Qz60e Qz60c Qz1dd Qz96 Qz202 Qz604 Qz603.
Import Qzb1 Qz614.
Import Qz639 Qz8f3 Qz658 Qz638 Qz6bf Qz905 Qz904.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qz906 Qz62c Qz615 Qz139 Qz19 Qz62b Qz61d Qz1e0.
Import Qz907 Qz62f Qz62e Qz62d Qz1c5 Qz20f Qz14 Qz20e Qz13 Qzd2.
Import Qzbea Qz65c Qz635 Qz636 Qz634 Qz631 Qz632 Qz26 Qz45f Qz21b Qz246 Qz247 Qz459 Qz661 Qz660 Qz257 Qz258 Qz22.
Import Qzbeb Qzbec Qz675 Qz5f0 Qz904 Qz6b2 Qz68a Qz673 Qzed Qz432.
Local Opaque guestAst evaluate_decls.
Import Qzbed Qz65f Qz65e Qz65d.
Import Qzbf0 Qz428 Qz45e Qzaf.
Import Qzbf5 Qz8a5 Qz257 Qz2c1.
Import Qzc0e Qzc08 Qzc0f Qzc10 Qz9b0 Qz8a6 Qz63d.
Import Qzc2e Qzc32 Qzc31 Qzc3b Qzc3c Qzc3d Qz9c8 Qz9af Qz9bb Qzc2b Qzc7d Qzc29 Qzc7b Qzc54 Qz8af Qzc53 Qzc77.
Import Qzc7e Qzd45 Qzc07 Qz1064 Qzd55 Qzc81.
Theorem setup_transaction_spans_before_block input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start initialized_attempt_tail u ->
exists si pl bs,has_word u(strlit "si")si /\memory u si=Word pl /\has_word u(strlit "pl")pl /\FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\allocated_through(w2n bs)(globals u) /\decoded_tx_spans u pl bs.
Proof.
intros D start Path.
assert(M:mapped start) by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(declaration_domain _ _ _ D)]).
assert(Mk:tail_marker initialized_attempt_tail=true) by reflexivity.
destruct(reach_first _ _ _ _ Path) as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Site:reached Qz15.entry_call start q en) by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L] end.
destruct(main_setup_crosses_decoder HostMemory _ start _ u _ M Site Tail Mk) as(d & c & At & Run & Suffix).
destruct(setup_attempt_descriptors input ctxt s0 k d c _ u D At Run Suffix Mk)
as(si & pl & fin & key & b & Reach & Mb & F & Si & Obj & Gap & Key & Front & Room & Desc & Arena & (St & Pad & As & Ap & SL & PL) & (out & Out & OutStart & OutRoom) & (n & m & N0 & BoundN & M0 & BoundM) & SiSpan & DigitFit & (lo & arr & count & Lo & Rows & Extent)).
destruct(setup_reads_payload b u _ si pl Reach Mk Si Obj)as(R & Pv & Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b) in *.
assert(W:database_workspace v (w2n fin) sponge_state_address sponge_pad_address out)by(unfold database_workspace;change(database_workspace b (w2n fin) sponge_state_address sponge_pad_address out);unfold database_workspace;auto 8).
pose proof(proj1 Desc) as Size.
destruct(setup_header_workspace v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia) ltac:(lia) ltac:(lia) R Mk)
as(h & Rh & Mh & Wh & Sh & Ph & Kh).
destruct(setup_after_headers_database h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)
as(db & Rdb & Mdb & Wdb & Sdb & Pdb & Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64) by apply w2n_lt.
assert(Ndb:gas_cell db si 48=Word(n2w n)) by(unfold gas_cell;rewrite Slots;[exact N0| |];rewrite frame_slot_offset by lia;lia).
assert(Cdb:gas_cell db si 64=Word(n2w m)) by(unfold gas_cell;rewrite Slots;[exact M0| |];rewrite frame_slot_offset by lia;lia).
assert(Base:sourceBase<=w2n si)by(assert(A:sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate || reflexivity);lia).
destruct(setup_database_pair_frame db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Fit Rdb Mk)
as(z & Rz & Mz & (Az & Fz & _) & Kz & Lz).
destruct(setup_block_above_floor z u _ Mz Fz Rz)as(bs & Block & Before).
destruct(setup_state_init_layout z u _ _ Mz Az Fz Rz Mk) as(last & Rest & Ml & Ll & Al & Fl & Kl).
pose proof(setup_tail_state last u (proj1 Ml) Rest) as ->.
assert(Keep:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory u a=memory b a).
{ intros a A B;rewrite Kl by lia;rewrite Kz by lia;apply Slots;lia. }
exists si,pl,bs;split;[unfold has_word;rewrite Ll,Lz by discriminate;exact Sdb|split;[rewrite Keep by lia;exact Obj|]].
split;[unfold has_word;rewrite Ll,Lz by discriminate;exact Pdb|split;[exact Block|split]].
- destruct(initialized_setup_descriptors_with_witness input ctxt s0 k u D Path)as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & lo' & ws' & other & _ & H & A & _).
rewrite Block in H;injection H as <-;exact A.
- apply(transport_decoded_spans b u pl fin bs);[|exact Before|intros;apply Keep;lia].
destruct Desc as(FitPl & rows & cnt & P & C & B & G & Top & [V Ranges]).
split;[exact FitPl|exists rows,cnt;exact(conj P(conj C(conj B(conj G(conj Top Ranges))))) ].
Qed.
Import Qzc81 Qz1e3 Qz9f9 Qz351 Qzd55 Qz1064.
Theorem header_transaction_spans_before_block input ctxt s0 k h si pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start header_binding h ->has_word h(strlit "si")si ->memory h si=Word pl ->
exists bs,FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) /\allocated_through(w2n bs)(globals h) /\decoded_tx_spans h pl bs.
Proof.
intros D start Root S Obj;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C Root)as(st & At & Path).
destruct(setup_transaction_spans_before_block input ctxt s0 k st D At)as(i & payload & bs & Si & O & P & B & Fl & Rows).
pose proof Rows as(_ & arr & n & Arr & Count & Bound & _).
destruct(header_binding_scan_data st h payload arr n (path_code _ _ C _ _ At) P Arr Count ltac:(lia) Path)as(_ & Mem & G & _ & _ & Loc).
unfold has_word in S,Si;rewrite Loc,Si in S;injection S as <-;rewrite Mem,O in Obj;injection Obj as <-.
exists bs;split;[rewrite G;exact B|split;[rewrite G;exact Fl|]].
apply(transport_decoded_spans st h payload bs bs Rows (N.le_refl _));intros;rewrite Mem;reflexivity.
Qed.
End Qz1841.

Module Qz1842.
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
Import Qza16 Qza1e Qza1f Qza20 Qza29 Qz45e Qza17.
Import Qzb2d.
Import Qzb4a Qzb2f.
Import Qza2a Qz7ca Qz2bf Qzb49 Qzb62 Qzb5e Qzb65 Qzc84 Qzc85 Qzc86 Qzc88 Qzc89 Qzb2e Qz311 Qza14 Qz936 Qz1d1.
Import Qzb67 Qzba4 Qzd48 Qzd49 Qzd4b Qzd43 Qzd44 Qzd53.
Import Qzd54 Qzc07 Qz6a7.
Import Qzc8c.
Import extra.
Import Qz183f Qz1840 Qzc07.
Local Lemma header_parameter {F}(s:state 64 F) f body params sh pc rt p:
code s=guest_table ->FLOOKUP guest_table f=Some([(strlit "si",One)],(body,sh)) ->
lookup_code(code s)f[ValWord p]=Some(pc,(params,rt)) ->
has_word(set_locals params(dec_clock s))(strlit "si")p.
Proof. intros C Fn L;unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-;reflexivity|discriminate]. Qed.
Import Qz1841 Qzc81 Qz257.
Theorem returned_initialized_spans input ctxt s0 k h bindings rt fin ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock fin ->reached Qz15.entry_call start header_binding h ->
Qz1d0.entry_call h(strlit "payload_header")[Var Local(strlit "si")]payload_header_body bindings rt ->let en:=set_locals bindings(dec_clock h)in
evaluate(payload_header_body,en)=(Some(panSem.Return ret),fin) ->
exists si pl hdr,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord hdr) /\has_word h(strlit "si")si /\has_word en(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory fin si=Word pl /\allocated_through(w2n hdr)(globals fin) /\decoded_tx_spans fin pl hdr.
Proof.
intros D start Prior Saved Time To Act en Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
assert(At:reached Qz15.entry_call start payload_header_body en)by(eapply reached_child;[exact To|eapply bound_run;exact Act]).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(initialized_header_transaction_spans input ctxt s0 k h D To)
as(hdr & si & pl & arr & n & Ptr & Cap & Table & Si & Obj & Low & Room & Arr & Count & Bound & Ord & Size & Values & Rows & Gap & Fit & PlOrder & Front & SiOrder & After).
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct Act as(vs & Args & Lookup & _);rewrite A in Args;injection Args as <-.
assert(Param:has_word en(strlit "si")si)by(exact(header_parameter h _ _ _ _ _ _ si (proj1(path_mapped _ _ _ _ M To)) Fn Lookup)).
destruct(header_transaction_spans_before_block input ctxt s0 k h si pl D To Si Obj)as(bs & Block & Bfloor & FitB & row & cnt & Arow & Lcnt & Small & _ & Ext & _).
rewrite Arr in Arow;injection Arow as <-;rewrite Count in Lcnt;injection Lcnt as Len.
assert(cnt=n)by(change(dimword 64)with 18446744073709551616 in Len;rewrite !N.mod_small in Len by lia;lia);subst cnt.
exists si,pl,bs;split;[rewrite(run_keeps_key _ _ (proj1 Qzc81.block_pointer_after_init)(payload_header_body,en)(proj1 Me) eq_refl _ _ Run);exact Block|].
split;[exact Si|split;[exact Param|split;[exact Front|split;[exact Gap|split]]]].
- destruct(memory h(si+n2w 8)%w)as[other]eqn:Other.
exact(proj1(returning_header_pair input ctxt s0 k _ fin hdr si pl arr n ret lower si pl other D At Ptr Cap Table Param Obj Low Room Arr Count ltac:(lia) Ord Size Values (conj Obj Other) Front ltac:(lia) SiOrder Prior Saved Run Time)).
- split;[eapply returning_payload_header_floor;[exact(proj1 Me)|exact Bfloor|exact Run]|].
split;[exact FitB|exists arr,n].
assert(Off:((pl+n2w 32)+n2w 8)%w=(pl+n2w 40)%w)by(rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
assert(Slot:w2n(pl+n2w 32)%w=w2n pl+32)by(apply frame_slot_offset;pose proof(w2n_lt hdr);lia).
destruct(returning_header_pair input ctxt s0 k _ fin hdr si pl arr n ret lower (pl+n2w 32)%w arr (n2w n) D At Ptr Cap Table Param Obj Low Room Arr Count ltac:(lia) Ord Size Values (conj Arr (eq_ind_r (fun a=>memory h a=Word(n2w n)) Count Off)) ltac:(lia) ltac:(lia) PlOrder Prior Saved Run Time)as(P & L).
rewrite Off in L;split;[exact P|split;[exact L|split;[exact Bound|split;[exact After|split;[exact Ext|]]]]].
exact(returning_header_spans input ctxt s0 k _ fin hdr si pl arr n ret lower D At Ptr Cap Table Param Obj Low Room Arr Count ltac:(lia) Ord Size Values Rows Prior Saved Run Time).
Qed.
End Qz1842.

Module Qz1843.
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
Import Qza16 Qza1e Qza1f Qza20 Qza29 Qz45e Qza17.
Import Qzb2d.
Import Qzb4a Qzb2f.
Import Qza2a Qz7ca Qz2bf Qzb49 Qzb62 Qzb5e Qzb65 Qzc84 Qzc85 Qzc86 Qzc88 Qzc89 Qzb2e Qz311 Qza14 Qz936 Qz1d1.
Import Qzb67 Qzba4 Qzd48 Qzd49 Qzd4b Qzd43 Qzd44 Qzd53.
Import Qzd54 Qzc07 Qz6a7.
Import Qzc8c.
Import extra.
Import Qz183f Qz1840 Qzc07.
Import Qz1842 Qzcad Qzcae Qz351 Qz509.
Example header_hash_binding_route:unique_route[binding_tail;seq_second]header_buffer_mark header_binding block_hash_allocation.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qzc81 Qz257.
Theorem initialized_hash_input_spans input ctxt s0 k site lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock site ->
reached Qz15.entry_call start block_hash_allocation site ->
exists si pl hdr,FLOOKUP(globals site)(strlit "bs")=Some(ValWord hdr) /\has_word site(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory site si=Word pl /\allocated_through(w2n hdr)(globals site) /\decoded_tx_spans site pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(recover_route _ _ _ _ _ _ header_hash_binding_route (proj1 M) Root)as(h & To & q & b & [= <-] & Bind & q2 & u & [= <-] & Sk & _ & <-).
assert(E:evaluate(panLang.Skip,b)=(None,u))by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in E;injection E as <-.
destruct(installed_binding_edge [seq_second] header_buffer_mark _ _ _ _ _ block_hash_allocation h b header_hash_binding_route (proj1(path_mapped _ _ _ _ M To)) Bind)
as(pc & ls & rt & rv & fin & Act & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "payload_header")=Some([(strlit "si",One)],(payload_header_body,One)))by(vm_compute;reflexivity).
destruct Act as(vs & Args & Look & Tick);pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1(path_mapped _ _ _ _ M To)) Fn Look)as ->.
destruct(returned_initialized_spans input ctxt s0 k h ls rt fin rv lower D Prior Saved Cut To (ex_intro _ vs (conj Args(conj Look Tick))) Run)as(si & pl & hdr & Block & Si & En & Front & Gap & Obj & Cap & Rows).
exists si,pl,hdr;split;[exact Block|].
split;[unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|exact(conj Front(conj Gap(conj Obj(conj Cap Rows))))].
Qed.
End Qz1843.

Module Qz1844.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc8e Qzc8f Qzc91 Qz208 Qz209 Qzc93 Qz351 Qz34e Qz76 Qz30c Qz70 Qzc92 Qzc Qz3ce.
Open Scope N_scope.
Import Qzc94 Qz4b6 Qz509.
Import Qzc95 Qzc97 Qz87e Qz3c6 Qz432 Qz96 Qzb5 Qz9b.
Import Qz2be Qz3b0 Qz2c0.
Import Qz2c1 Qzc98 Qzc99 Qzc9a Qz2e3 Qz50a Qz24e.
Import Qzc9b Qzca7 Qzc9c Qz6b2.
Import Qz22 Qz1d4 Qz1d1 Qz311 Qza1 Qza2 Qz351 Qz1db Qzb.
Import Qz1d5 Qz258 Qz11 Qzcaa Qzcab Qz428 Qzca9 Qzd7 Qz2e9 Qz2ef Qzed.
Import extra.
Import Qz9af Qzcac Qz1e3 ProtectedGlobal Qz45e Qzcad Qzcae Qzcaf Qza02 Qz7ca Qz7cc Qz30c Qzcb6.
Import Qz26 Qz45f Qz1843 Qzc07.
Import Qzc81 Qz257.
Theorem initialized_versioned_input_spans input ctxt s0 k t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock t ->
reached Qz15.entry_call start vvh_site t ->
guest_arenas t /\exists si pl hdr,FLOOKUP(globals t)(strlit "bs")=Some(ValWord hdr) /\has_word t(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory t si=Word pl /\allocated_through(w2n hdr)(globals t) /\decoded_tx_spans t pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(Qz45f.declaration_base _ _ _ D)as Base.
destruct(recover_route _ _ _ _ _ _ (proj1 allocated_hash_route)(proj1 M) Root)as(s & At & Path);pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(To:reached block_hash_allocation s vvh_site t).
{ destruct Path as(q1 & t1 & _ & E1 & q2 & t2 & _ & E2 & q3 & t3 & _ & E3 & q4 & t4 & _ & E4 & q5 & t5 & _ & E5 & Eq & Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]|exact E5]. }
destruct(initialized_hash_input_spans input ctxt s0 k s lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ To);lia) At)
as(si & pl & hdr & Block & Input & Front & Gap & Obj & (floor & Ptr & Low & Cap) & Rows).
destruct(header_buffer_arenas start s lower M Base Prior Saved At ltac:(pose proof(path_clock_bound _ _ _ _ To);lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
pose proof(header_buffer_scratch_layout start s M Base At)as Scratch.
destruct allocated_hash_route as(U & Slot & Check & Pure).
pose proof(lexical_slot _ _ _ _ (strlit "si") s t U eq_refl (proj1 Ms) Path)as Si.
destruct Path as(q & b & [= <-] & Al & q2 & u & [= <-] & Ha & Steps).
destruct(installed_binding_edge [seq_second;binding_tail;seq_second;seq_second] versioned_binding_mark _ _ _ _ _ vvh_site s b U (proj1 Ms) Al)
as(pc & ls & rt & ret & mid & (vs & Args & L & _) & Run & ->).
cbn [extra.OPT_MMAP eval] in Args;injection Args as <-;rewrite(proj1 Ms) in L.
destruct(alloc_array_call _ _ _ _ (dec_clock s) mid hp fp sp ret (proj1 Ms) P O L Run) as(-> & Fit & Pm & Om & Mem).
lazymatch type of Ha with child_run _ ?en _ _=>set(b:=en) in * end.
assert(Hash:evaluate(discard "header_hash"[loc "hdr";loc "bh"],b)=(None,u)) by(inversion Ha;subst;assumption).
assert(Mb:mapped b) by(exact(mapped_preserved _ (set_locals ls(dec_clock s)) _ _ Run Ms)).
assert(Sc:keccak_scratch_layout b sponge_state_address sponge_pad_address sponge_frontier).
{ destruct Scratch as(S & Pa & Rest);split;[|split;[|exact Rest]];change(globals b) with(globals mid);
[rewrite(Qz258.preserves_key_sound (strlit "keccak_st") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 Ms) Run);exact S |rewrite(Qz258.preserves_key_sound (strlit "keccak_pad") 2 (strlit "alloc") ltac:(vm_compute;reflexivity) _ _ _ _ L (set_locals ls(dec_clock s)) mid _ (proj1 Ms) Run);exact Pa]. }
assert(Bh:has_word b(strlit "bh")hp) by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(next:=heap_next hp(n2w 32)) in *;change(w2n hp+32<=w2n next) in Fit.
destruct(hash_header_call_frame b u (loc "hdr")(loc "bh")next fp sp sponge_state_address sponge_pad_address sponge_frontier hp Mb Pm Om Sc Bh ltac:(pose proof(w2n_lt next);lia) Hash) as(Pu & Su & W).
assert(Tail:unique_route [binding_tail;seq_second;seq_second] versioned_binding_mark compare_header_hash vvh_site) by(exact(proj2(proj2 U))).
pose proof(mapped_preserved _ _ _ _ Hash Mb) as Mu.
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ Tail Check (proj1 Mu) Steps)) as(end_ & Prefix & Mg).
assert(Same:memory_globals t=memory_globals u) by(rewrite <-Mg;exact(read_only_sound _ version_read_sound _ Pure u end_ _ (proj1 Mu) Prefix)).
pose proof(f_equal fst Same) as Mt;pose proof(f_equal snd Same) as Gt;change(memory t=memory u) in Mt;change(globals t=globals u) in Gt.
assert(Keep:forall a,w2n sponge_frontier<=w2n a ->w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a A B;rewrite Mt,W by lia;change(memory mid a=memory s a);rewrite Mem;reflexivity).
split;[exists next,fp,sp;split;[unfold arena_pointers;rewrite Gt;exact Pu|exact Om]|].
exists si,pl,hdr;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qzc81.block_pointer_after_init) block_hash_allocation _ _ _ (proj1 Ms) eq_refl To));exact Block|].
split;[unfold has_word;rewrite Si;exact Input|split;[exact Front|split;[exact Gap|split]]].
- rewrite Keep;[exact Obj|exact Front|pose proof(proj1 Rows);lia].
- split;[exists next;rewrite Gt;split;[exact(proj1 Pu)|split;[lia|exact(proj1(proj2 Om))]]|].
apply(transport_decoded_spans s t pl hdr hdr Rows (N.le_refl _));intros;apply Keep;lia.
Qed.
End Qz1844.

Module Qz1845.
Import Qz45e Qz509.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc8e Qzc8f Qzc91 Qz208 Qz209 Qzc93 Qz351 Qz34e Qz76 Qz30c Qz70 Qzc92 Qzc Qz3ce.
Open Scope N_scope.
Import Qzc94 Qz4b6 Qz509.
Import Qzc95 Qzc97 Qz87e Qz3c6 Qz432 Qz96 Qzb5 Qz9b.
Import Qz2be Qz3b0 Qz2c0.
Import Qz2c1 Qzc98 Qzc99 Qzc9a Qz2e3 Qz50a Qz24e.
Import Qzc9b Qzca7 Qzc9c Qz6b2.
Import Qz22 Qz1d4 Qz1d1 Qz311 Qza1 Qza2 Qz351 Qz1db Qzb.
Import Qz1d5 Qz258 Qz11 Qzcaa Qzcab Qz428 Qzca9 Qzd7 Qz2e9 Qz2ef Qzed.
Import extra.
Import Qz257 Qz9af Qzcac Qz1e3 ProtectedGlobal Qzcaf Qza02.
Import Qz7ca Qz26 Qz1844 Qzc07.
Import SourceSemantics.
Import Qzd55 Qz1dd Qz1064 Qzd46 Qzd44 Qzc7e Qz9f9 Qzc81 Qz1843 Qzcad Qzcae Qz9b1.
Local Lemma prior_input_slot {F} (start:state 64 F) ds mark base goal t si:
unique_route ds mark base goal ->slot_route(strlit "si")ds base=true ->code start=guest_table ->
reached Qz15.entry_call start goal t ->has_word t(strlit "si")si ->
exists b,reached Qz15.entry_call start base b /\has_word b(strlit "si")si.
Proof.
intros U Frame C Hit Si;destruct(recover_route _ _ _ _ _ _ U C Hit)as(b & R & Steps).
exists b;split;[exact R|];unfold has_word in Si|-*;rewrite <- (lexical_slot _ _ _ _ _ _ _ U Frame (path_code _ _ C _ _ R) Steps);exact Si.
Qed.
Theorem validation_input_digit_order input ctxt s0 k s si:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start validation_site s ->has_word s(strlit "si")si ->digit_workspace_before start si.
Proof.
intros D start R S;assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(prior_input_slot _ _ _ _ _ _ _ (proj1(proj2 count_validation_path)) eq_refl C R S)as(v & V & Sv).
destruct(prior_input_slot _ _ _ _ _ _ _ (proj1 allocated_hash_route) eq_refl C V Sv)as(a & A & Sa).
destruct(prior_input_slot _ _ _ _ _ _ _ header_hash_binding_route eq_refl C A Sa)as(h & H & Sh).
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C H)as(st & Reach & Route).
destruct(initialized_setup_descriptors input ctxt s0 k st D Reach)
as(si0 & p & fin & key & Si0 & Pl & Obj0 & Gap & Key & Front & Room & _ & _ & arr & n & Arr & Num & Bound & _).
destruct(header_binding_scan_data st h p arr n (path_code _ _ C _ _ Reach) Pl Arr Num ltac:(lia) Route)as(_ & _ & _ & _ & _ & Loc).
destruct(initialized_setup_withdrawal_workspace input ctxt s0 k st D Reach)as(ptr & pl & last & bs & Digit & Ptr & Rest).
unfold has_word in Sh,Ptr;rewrite Loc,Ptr in Sh;injection Sh as <-;exact Digit.
Qed.
End Qz1845.

Module Qz1846.
Import Qz45e Qz509.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc8e Qzc8f Qzc91 Qz208 Qz209 Qzc93 Qz351 Qz34e Qz76 Qz30c Qz70 Qzc92 Qzc Qz3ce.
Open Scope N_scope.
Import Qzc94 Qz4b6 Qz509.
Import Qzc95 Qzc97 Qz87e Qz3c6 Qz432 Qz96 Qzb5 Qz9b.
Import Qz2be Qz3b0 Qz2c0.
Import Qz2c1 Qzc98 Qzc99 Qzc9a Qz2e3 Qz50a Qz24e.
Import Qzc9b Qzca7 Qzc9c Qz6b2.
Import Qz22 Qz1d4 Qz1d1 Qz311 Qza1 Qza2 Qz351 Qz1db Qzb.
Import Qz1d5 Qz258 Qz11 Qzcaa Qzcab Qz428 Qzca9 Qzd7 Qz2e9 Qz2ef Qzed.
Import extra.
Import Qz257 Qz9af Qzcac Qz1e3 ProtectedGlobal Qzcaf Qza02.
Import Qz7ca Qz26 Qz1844 Qzc07.
Import SourceSemantics.
Import Qzc81 Qz257.
Theorem initialized_validation_input_spans input ctxt s0 k s lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock s ->
reached Qz15.entry_call start validation_site s ->
guest_arenas s /\exists si pl hdr,FLOOKUP(globals s)(strlit "bs")=Some(ValWord hdr) /\has_word s(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory s si=Word pl /\allocated_through(w2n hdr)(globals s) /\decoded_tx_spans s pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct count_validation_path as(_ & U & Slot & Spine & Pure).
destruct(recover_route _ _ _ _ _ _ U (proj1 M) Root)as(b & V & Steps);pose proof(path_mapped _ _ _ _ M V)as Mb.
assert(To:reached vvh_site b validation_site s).
{ destruct Steps as(q1 & t1 & _ & E1 & q2 & t2 & _ & E2 & q3 & t3 & _ & E3 & q4 & t4 & _ & E4 & Eq & Final);subst.
eapply reached_child;[eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]|exact E3]|exact E4]. }
destruct(initialized_versioned_input_spans input ctxt s0 k b lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ To);lia) V)
as((hp & fp & sp & Ptr & Order) & si & pl & hdr & Block & Input & Front & Gap & Obj & (floor & Hp & Low & High) & Rows).
rewrite(proj1 Ptr)in Hp;injection Hp as <-.
pose proof(lexical_slot _ _ _ _ (strlit "si") b s U eq_refl (proj1 Mb) Steps)as Si.
destruct Steps as(q & c & [= <-] & Bound & Rest).
destruct(installed_binding_edge [seq_second;seq_second;seq_second] (before_call "validate_header") _ _ _ _ _ validation_site b c U (proj1 Mb) Bound) as(pc & ls & rt & rv & mid & (vs & Args & Look & _) & Run & ->).
assert(Fn:FLOOKUP guest_table(strlit "is_valid_versioned_hashes")=Some([(strlit "si",One)],(function_body guestFn_is_valid_versioned_hashes,One))) by(vm_compute;reflexivity).
pose proof(mapped_body b _ _ _ _ _ _ _ _ (proj1 Mb) Fn Look) as ->.
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Init:prior_heap entry entry hp fp sp)by(split;[exact Mb|exists hp;split;[exact Ptr|split;[exact Order|split;[lia|intros;reflexivity]]]]).
destruct(versioned_prefix entry entry mid hp fp sp _ Init Run Logic.I)as(_ & fin & Pf & Ofn & Gr & Cells).
lazymatch type of Rest with follows_route _ _ ?cont _ _=>set(c:=cont) in * end.
assert(Mc:mapped c) by(exact(mapped_preserved _ (set_locals ls(dec_clock b)) _ _ Run Mb)).
assert(Tail:unique_route [seq_second;seq_second;seq_second] (before_call "validate_header") vvh_cont validation_site) by(exact(proj2 U)).
destruct(before_mark_state _ _ _ _ _ (lexical_prefix _ _ _ _ _ _ _ Tail Spine (proj1 Mc) Rest)) as(last & Prefix & Mg).
assert(Same:memory_globals s=memory_globals mid) by(rewrite <-Mg;exact(read_only_sound no_reads no_reads_sound _ Pure c last _ (proj1 Mc) Prefix)).
pose proof(f_equal fst Same)as Mem;pose proof(f_equal snd Same)as Gl;change(memory s=memory mid)in Mem;change(globals s=globals mid)in Gl.
split;[exists fin,fp,sp;split;[unfold arena_pointers;rewrite Gl;exact Pf|exact Ofn]|].
exists si,pl,hdr;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qzc81.block_pointer_after_init) vvh_site _ _ _ (proj1 Mb) eq_refl To));exact Block|].
split;[unfold has_word;rewrite Si;exact Input|split;[exact Front|split;[exact Gap|split]]].
- rewrite Mem,Cells;[exact Obj|pose proof(proj1 Rows);lia].
- split;[exists fin;rewrite Gl;split;[exact(proj1 Pf)|split;[lia|exact(proj1(proj2 Ofn))]]|].
apply(transport_decoded_spans b s pl hdr hdr Rows (N.le_refl _));intros;rewrite Mem;apply Cells;lia.
Qed.
End Qz1846.

Module Qz1847.
Import Qz45e Qz509.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc8e Qzc8f Qzc91 Qz208 Qz209 Qzc93 Qz351 Qz34e Qz76 Qz30c Qz70 Qzc92 Qzc Qz3ce.
Open Scope N_scope.
Import Qzc94 Qz4b6 Qz509.
Import Qzc95 Qzc97 Qz87e Qz3c6 Qz432 Qz96 Qzb5 Qz9b.
Import Qz2be Qz3b0 Qz2c0.
Import Qz2c1 Qzc98 Qzc99 Qzc9a Qz2e3 Qz50a Qz24e.
Import Qzc9b Qzca7 Qzc9c Qz6b2.
Import Qz22 Qz1d4 Qz1d1 Qz311 Qza1 Qza2 Qz351 Qz1db Qzb.
Import Qz1d5 Qz258 Qz11 Qzcaa Qzcab Qz428 Qzca9 Qzd7 Qz2e9 Qz2ef Qzed.
Import extra.
Import Qz257 Qz9af Qzcac Qz1e3 ProtectedGlobal Qzcaf Qza02.
Import Qz7ca Qz26 Qz1844 Qzc07.
Import SourceSemantics.
Import Qzd55 Qz1dd Qz1064 Qzd46 Qzd44 Qzc7e Qz9f9 Qzc81 Qz1843 Qzcad Qzcae Qz9b1.
Import Qz1845 Qz130e Qz8a6 Qzaff Qz9f8.
Definition input_nibble_order {F}(start:state 64 F)(pl:word 64):=forall nib,FLOOKUP(globals(startup_mpt_state start))nibble_key=Some(ValWord nib) ->w2n nib+64<=w2n pl.
Theorem validation_nibble_before_payload input ctxt s0 k s si pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start validation_site s ->has_word s(strlit "si")si ->w2n si+96<=w2n pl ->input_nibble_order start pl.
Proof.
intros D start Root S Gap.
pose proof(validation_input_digit_order input ctxt s0 k s si D Root S)as Digit.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(recover_route _ _ _ _ _ _ (proj1(proj2 count_validation_path)) C Root)as(v & V & _).
destruct(recover_route _ _ _ _ _ _ (proj1 allocated_hash_route) C V)as(a & A & _).
destruct(recover_route _ _ _ _ _ _ header_hash_binding_route C A)as(h & H & _).
destruct(recover_route _ _ _ _ _ _ (proj1 header_scan_checked) C H)as(st & At & _).
destruct(initialized_attempt_witness_cache input ctxt s0 k st D At)as(hp & ws & bs & item & _ & _ & _ & _ & _ & (_ & _ & (digits & Hp & _) & _) & _ & Order).
intros nib N;pose proof(Order nib digits N Hp);specialize(Digit digits Hp);lia.
Qed.
End Qz1847.

Module Qz1848.
Import Qz45e Qz509.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc8e Qzc8f Qzc91 Qz208 Qz209 Qzc93 Qz351 Qz34e Qz76 Qz30c Qz70 Qzc92 Qzc Qz3ce.
Open Scope N_scope.
Import Qzc94 Qz4b6 Qz509.
Import Qzc95 Qzc97 Qz87e Qz3c6 Qz432 Qz96 Qzb5 Qz9b.
Import Qz2be Qz3b0 Qz2c0.
Import Qz2c1 Qzc98 Qzc99 Qzc9a Qz2e3 Qz50a Qz24e.
Import Qzc9b Qzca7 Qzc9c Qz6b2.
Import Qz22 Qz1d4 Qz1d1 Qz311 Qza1 Qza2 Qz351 Qz1db Qzb.
Import Qz1d5 Qz258 Qz11 Qzcaa Qzcab Qz428 Qzca9 Qzd7 Qz2e9 Qz2ef Qzed.
Import extra.
Import Qz257 Qz9af Qzcac Qz1e3 ProtectedGlobal Qzcaf Qza02.
Import Qz7ca Qz26 Qz1844 Qzc07.
Import SourceSemantics.
Import Qzd46 Qzd44 Qzc7e Qz9f9 Qz1843 Qzcad Qz9b1.
Import Qz1dd Qz9c9 Qz1845 Qz1846 Qzcbf Qzd58 Qzce2 Qzcc0 Qz7a6 Qz45f Qzcae Qz7a5.
Import Qz1847 Qzc81 Qz257.
Theorem initialized_environment_input_spans input ctxt s0 k out lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock out ->
reached Qz15.entry_call start environment_setup out ->
exists si pl hdr,FLOOKUP(globals out)(strlit "bs")=Some(ValWord hdr) /\input_nibble_order start pl /\has_word out(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory out si=Word pl /\allocated_through(w2n hdr)(globals out) /\decoded_tx_spans out pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof(proj1 count_validation_path)as U.
destruct(recover_route _ _ _ _ _ _ U (proj1 M) Root)as(s & Visit & q & t & [= <-] & Edge & _ & <-).
assert(Next:reached validation_site s environment_setup t)by(eapply reached_child;[apply reached_root|exact Edge]).
destruct(initialized_validation_input_spans input ctxt s0 k s lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia) Visit)
as((hp & fp & sp & P & O) & si & pl & hdr & Block & Si & Front & Gap & Obj & (floor & Ptr & Low & High) & Rows).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(reached_validator_workspace start s validation_site M (declaration_base _ _ _ D) (declared_workspace_zero _ _ D) eq_refl Visit)as(ws & HpW & W).
pose proof(validation_input_digit_order input ctxt s0 k s si D Visit Si ws HpW)as Dig.
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(header_validation_scratch_layout start s M(declaration_base _ _ _ D) Visit)as Sc.
assert(Normal:evaluate(validation_call,s)=(None,t))by(inversion Edge;subst;assumption).
destruct(ordinary_call_exit _ _ _ _ _ Normal Logic.I)as(vs & pc & ls & rt & rv & mid & Args & Look & Body & _ & ->).
assert(Fn:FLOOKUP guest_table(strlit "validate_header")=Some([(strlit "parent",One);(strlit "h",One)],(header_body,One)))by(vm_compute;reflexivity).
pose proof(mapped_body _ _ _ _ _ _ _ _ _ (proj1 Ms) Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
assert(At:reached Qz15.entry_call start header_body en).
{ eapply reached_child;[eapply reached_child;[exact Visit|apply seq_left_run]|].
apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|exact(returned_discard_has_clock _ _ _ _ Normal)]]. }
pose proof(validator_division_frame start en ws M At W)as Writes.
destruct(returning_validation_words en mid hdr ws hp fp sp rv Ms P O Low Sc Writes Body)as(Floor & Keep).
exists si,pl,hdr;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qzc81.block_pointer_after_init) validation_site _ _ _ (proj1 Ms) eq_refl Next));exact Block|].
split;[exact(validation_nibble_before_payload input ctxt s0 k s si pl D Visit Si Gap)|].
split;[exact Si|split;[exact Front|split;[exact Gap|split]]].
- change(memory mid si=Word pl);rewrite Keep;[exact Obj|lia|lia|pose proof(proj1 Rows);lia].
- split;[exact Floor|];apply(transport_decoded_spans s _ pl hdr hdr Rows (N.le_refl _));intros;apply Keep;lia.
Qed.
End Qz1848.

Module Qz1849.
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
Import Qza16 Qza1e Qza1f Qza20 Qza17.
Import Qzb2d Qzb2e.
Import Qzb4a Qzb2f.
Import Qzb4b Qzb4c Qzb66 Qzba8 Qzbe5 Qzb67 Qzba5 Qzba4 Qz6a7 Qza29 Qz45e.
Import Qzbe6 Qzbe9.
Import Qz30c Qzc82 Qzc8b Qzc8c.
Import Qzc8d Qzcb7 Qzcb8 Qzcad Qz2c1.
Import Qzcb9 Qzcbf Qzcbd Qzcc0 Qz7a5 Qzc7.
Import Qzce3 Qzce4 Qzcaf Qzc9b Qzc98 Qz24e Qz2e3 Qz50a Qz50f Qzaf.
Import Qz382 Qzff Qz383.
Import Qz2c0 Qzd57 Qzd59.
Import Qzc44 Qza01.
Import Qz1848 Qzc07.
Import Qz1847 Qzc81 Qz257.
Theorem initialized_execute_suffix_spans input ctxt s0 k t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock t ->
reached Qz15.entry_call start execute_suffix t ->
exists si pl hdr,FLOOKUP(globals t)(strlit "bs")=Some(ValWord hdr) /\input_nibble_order start pl /\has_word t(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory t si=Word pl /\allocated_through(w2n hdr)(globals t) /\decoded_tx_spans t pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct execute_from_setup as(_ & U & Ch & SlotCheck).
destruct(recover_route _ _ _ _ _ _ U (proj1 M) Root)as(s & Site & Path).
pose proof(route_reaches _ _ _ _ _ Path)as At.
destruct(initialized_environment_input_spans input ctxt s0 k s lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ At);lia) Site)as(si & pl & hdr & Block & Nibble & Si & Front & Gap & Obj & (floor & Ptr & Low & High) & Rows).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(environment_arenas start s lower M (declaration_base _ _ _ D) Prior Saved Site ltac:(pose proof(path_clock_bound _ _ _ _ At);lia))as(hp & fp & sp & P & O).
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(before_mark_state _ _ _ _ _(lexical_prefix _ _ _ _ _ _ _ U Ch (proj1 Ms) Path))as(last & Run & Mg). assert(SiT:FLOOKUP(locals t)(strlit "si")=FLOOKUP(locals s)(strlit "si")).
{ change(follows_route(seq_second::seq_second::after_alloc_to_execute)environment_setup s execute_suffix t)in Path.
destruct Path as(q & i & [= <-] & Sk & b & j & [= <-] & Al & Rest0).
assert(Sk':evaluate(panLang.Skip,s)=(None,i))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Sk';injection Sk' as <-.
assert(Alloc:evaluate(env_alloc,s)=(None,j))by(inversion Al;subst;assumption).
assert(U':unique_route after_alloc_to_execute (before_call "execute_block")setup_after_alloc execute_suffix)by(exact(proj2(proj2 U))).
rewrite(lexical_slot _ _ _ _ _ _ _ U' SlotCheck (eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 Ms)) Rest0),(global_call_locals _ _ _ _ _ Alloc);reflexivity. }

assert(Keep:forall a,w2n a+8<=w2n hdr ->memory t a=memory s a)by(intros a Size;rewrite <-(f_equal fst Mg:memory last=memory t);apply(before_execute_words s last hp fp sp Ms P O Run);lia).
exists si,pl,hdr;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qzc81.block_pointer_after_init) environment_setup _ _ _ (proj1 Ms) eq_refl At));exact Block|].
split;[exact Nibble|].
split;[unfold has_word;rewrite SiT;exact Si|split;[exact Front|split;[exact Gap|split]]].
- rewrite Keep;[exact Obj|pose proof(proj1 Rows);lia].
- split.
+ rewrite <-(f_equal snd Mg:globals last=globals t);refine(credit_check_sound _ (unrelated_heap_floor _) _ (helper_heap_floor _) (before_mark(before_call "execute_block")environment_setup) _ s last None Ms _ Run Logic.I);[vm_compute;reflexivity|exists hp;exact(conj (proj1 P)(conj Low High))].
+ apply(transport_decoded_spans s t pl hdr hdr Rows (N.le_refl _));intros;apply Keep;lia.
Qed.
End Qz1849.

Module Qz184a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import extra.
Import Qz30f Qz310 Qz248 Qz208 Qzc90 Qz33f Qz1d5.
Import Qz2c1 Qzc97 Qzc93.
Import Qz432 Qz30c Qzc99 Qzc9b Qz1849 Qzc07 Qz351 Qz7ca Qz45e Qz26 Qz45f Qz1e3 Qza14 Qz9af.
Import SourceSemantics.
Local Lemma timed_execute_caller {F}(start en:state 64 F):mapped start ->
reached Qz15.entry_call start block_body en ->
exists u,reached Qz15.entry_call start exec_call u /\
clock en<=clock u /\globals en=globals u /\memory en=memory u /\memaddrs en=memaddrs u /\
FLOOKUP(locals en)(strlit "si")=FLOOKUP(locals u)(strlit "si").
Proof.
intros M Site;destruct execute_entry_origins as(Decl & Parents & Calls).
destruct(reached_incoming execute_body_mark no_origin execute_name Decl Parents Qz15.entry_call start en block_body
(proj1 M) eq_refl eq_refl Site eq_refl) as(p & u & At & Edge & [Impossible|(f & args & ls & rt & Name & Actual & (vs & A & L & _) & ->)]);[discriminate Impossible|].
apply bool_decide_spec in Name;subst f.
pose proof(excluded_reach other_execute_call (fun _=>true) Calls Qz15.entry_call start p u (proj1 M) eq_refl At) as Good.
destruct(only_execute_call p args Actual Good) as(-> & ->).
exists u;split;[exact At|split;[apply (path_clock_bound _ _ _ _ (reached_child _ _ _ _ _ _ (reached_root _ _) Edge))|repeat split;try reflexivity]].
cbn [extra.OPT_MMAP loc eval] in A;destruct(FLOOKUP(locals u)(strlit "si")) as[tx|] eqn:Si in A;[|discriminate A].
destruct(FLOOKUP(locals u)(strlit "hdr")) as[idx|] eqn:Ix in A;[injection A as <-|discriminate A].
assert(Fn:FLOOKUP guest_table(strlit "execute_block")=Some([(strlit "si",One);(strlit "hdr",One)],(block_body,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <-|discriminate L].
cbn [set_locals locals];rewrite Si;reflexivity.
Qed.

Import Qz1847 Qzc81 Qz257.
Theorem initialized_block_entry_spans input ctxt s0 k en lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock en ->
reached Qz15.entry_call start block_body en ->
exists si pl hdr,FLOOKUP(globals en)(strlit "bs")=Some(ValWord hdr) /\input_nibble_order start pl /\has_word en(strlit "si")si /\w2n sponge_frontier<=w2n si /\w2n si+96<=w2n pl /\memory en si=Word pl /\allocated_through(w2n hdr)(globals en) /\decoded_tx_spans en pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(timed_execute_caller start en M Root)as(c & Call & Time & G & Mem & _ & S).
destruct(recover_route _ _ _ _ start c (proj1 execute_from_setup) (proj1 M) Call) as(z & Z & q & y & [= <-] & Edge & _ & ->).
assert(Eq:z=c)by(inversion Edge;subst;reflexivity);subst z.
destruct(initialized_execute_suffix_spans input ctxt s0 k c lower D Prior Saved ltac:(lia) Z)as(si & pl & hdr & Block & Nibble & Si & Front & Gap & Obj & Cap & Rows).
exists si,pl,hdr;split;[rewrite G;exact Block|].
split;[exact Nibble|].
split;[unfold has_word;rewrite S;exact Si|split;[exact Front|split;[exact Gap|split;[rewrite Mem;exact Obj|split;[rewrite G;exact Cap|]]]]].
apply(transport_decoded_spans c en pl hdr hdr Rows (N.le_refl _));intros;rewrite Mem;reflexivity.
Qed.
End Qz184a.

Module Qz184b.
Import Qz45e Qz509.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc8e Qzc8f Qzc91 Qz208 Qz209 Qzc93 Qz351 Qz34e Qz76 Qz30c Qz70 Qzc92 Qzc Qz3ce.
Open Scope N_scope.
Import Qzc94 Qz4b6 Qz509.
Import Qzc95 Qzc97 Qz87e Qz3c6 Qz432 Qz96 Qzb5 Qz9b.
Import Qz2be Qz3b0 Qz2c0.
Import Qz2c1 Qzc98 Qzc99 Qzc9a Qz2e3 Qz50a Qz24e.
Import Qzc9b Qzca7 Qzc9c Qz6b2.
Import Qz22 Qz1d4 Qz1d1 Qz311 Qza1 Qza2 Qz351 Qz1db Qzb.
Import Qz1d5 Qz258 Qz11 Qzcaa Qzcab Qz428 Qzca9 Qzd7 Qz2e9 Qz2ef Qzed.
Import extra.
Import Qz257 Qz9af Qzcac Qz1e3 ProtectedGlobal Qzcaf Qza02.
Import Qz7ca Qz26 Qz1844 Qzc07.
Import SourceSemantics.
Import Qz197 Qz184a Qzc9a Qz9c Qzb66 Qzc7f.
Import Qz1847 Qzc81 Qz257.
Theorem initialized_output_spans input ctxt s0 k out lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock out ->
reached Qz15.entry_call start output_init out ->
exists pl hdr arr n,FLOOKUP(globals out)(strlit "bs")=Some(ValWord hdr) /\input_nibble_order start pl /\w2n sponge_frontier<=w2n pl /\has_word out(strlit "pl")pl /\has_word out(strlit "ntx")(n2w n) /\memory out(pl+n2w 32)%w=Word arr /\memory out(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\allocated_through(w2n hdr)(globals out) /\decoded_tx_spans out pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(C:code start=guest_table)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(recover_route _ _ _ _ _ _ (proj1 count_read_path) C Root)as(en & Entry & a & u & [= <-] & E1 & b & v & [= <-] & E2 & _ & <-).
assert(Path:reached block_body en output_init v)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E1]|exact E2]).
destruct(initialized_block_entry_spans input ctxt s0 k en lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ Path);lia) Entry)as(si & pl & hdr & Block & Nibble & Si & Front & Gap & Obj & Cap & Rows).
pose proof Rows as(_ & arr & n & A & Count & Bound & More).
inversion E1;subst;inversion E2;subst.
lazymatch goal with V:eval en _=Some ?x|-_=>destruct(scalar_load_word _ _ _ V)as(w & ->);destruct(local_field_pointer en(strlit "si")0 w V)as(p & P & W);unfold has_word in P;rewrite Si in P;injection P as <-;unfold gas_cell in W;rewrite(proj1 WORD_ADD_0),Obj in W;injection W as <- end.
lazymatch goal with V:eval(set_var _ _ en)_=Some ?x|-_=>destruct(scalar_load_word _ _ _ V)as(w & ->);destruct(local_field_pointer _ (strlit "pl")40 w V)as(p & P & W);unfold has_word in P;cbn [locals set_var set_locals] in P;rewrite FLOOKUP_UPDATE in P;injection P as <-;change(memory en(pl+n2w 40)%w=Word w)in W;rewrite Count in W;injection W as <- end.
exists pl,hdr,arr,n;split;[exact Block|].
split;[exact Nibble|].
split;[lia|].
split;[apply bind_other;[discriminate|apply bind_same]|split;[apply bind_same|exact(conj A(conj Count(conj Bound(conj Cap Rows))))]].
Qed.
End Qz184b.

Module Qz184c.
Import Qz45e Qz509.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc8e Qzc8f Qzc91 Qz208 Qz209 Qzc93 Qz351 Qz34e Qz76 Qz30c Qz70 Qzc92 Qzc Qz3ce.
Open Scope N_scope.
Import Qzc94 Qz4b6 Qz509.
Import Qzc95 Qzc97 Qz87e Qz3c6 Qz432 Qz96 Qzb5 Qz9b.
Import Qz2be Qz3b0 Qz2c0.
Import Qz2c1 Qzc98 Qzc99 Qzc9a Qz2e3 Qz50a Qz24e.
Import Qzc9b Qzca7 Qzc9c Qz6b2.
Import Qz22 Qz1d4 Qz1d1 Qz311 Qza1 Qza2 Qz351 Qz1db Qzb.
Import Qz1d5 Qz258 Qz11 Qzcaa Qzcab Qz428 Qzca9 Qzd7 Qz2e9 Qz2ef Qzed.
Import extra.
Import Qz257 Qz9af Qzcac Qz1e3 ProtectedGlobal Qzcaf Qza02.
Import Qz7ca Qz26 Qz1844 Qzc07.
Import SourceSemantics.
Import Qz197 Qz184a Qzc9a Qz9c Qzb66 Qzc7f.
Import Qz184b Qzc97 Qz7cd Qz7ca Qz7cc Qz468 Qz313 Qz25e Qzc96 Qzd5e Qz45f Qzd5d.
Definition cleared_output_mark:=path_mark [binding_tail;seq_second] at_receipt_array.
Example cleared_output_route:unique_route [seq_second;seq_second] cleared_output_mark output_init output_tail.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qz1847 Qzc81 Qz257.
Theorem initialized_cleared_spans input ctxt s0 k last lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock last ->
reached Qz15.entry_call start output_tail last ->
exists pl hdr bo n,FLOOKUP(globals last)(strlit "bs")=Some(ValWord hdr) /\input_nibble_order start pl /\w2n sponge_frontier<=w2n pl /\has_word last(strlit "pl")pl /\has_word last(strlit "ntx")(n2w n) /\memory last(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\FLOOKUP(globals last)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\allocated_through(w2n bo+88)(globals last) /\decoded_tx_spans last pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(recover_route _ _ _ _ _ _ cleared_output_route (proj1 M) Root)as(s & Begin & q & a & [= <-] & Ea & q2 & b & [= <-] & Eb & _ & <-).
assert(Path:reached output_init s output_tail b)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact Ea]|exact Eb]).
assert(Time:lower<=clock s)by(pose proof(path_clock_bound _ _ _ _ Path);lia).
destruct(initialized_output_spans input ctxt s0 k s lower D Prior Saved Time Begin)as(pl & hdr & arr & n & Block & Nibble & PlLow & Pl & Ntx & Arr & Count & Bound & (old & Ptr & Low & High) & Rows).
assert(A:guest_arenas s).
{ refine(paired_source_arena alloc_output_mark start s output_init lower output_observer_external output_observer_init eq_refl eq_refl _ _ _ M (declaration_base _ _ _ D) Prior Saved eq_refl Begin Time).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct A as(bo & fp & sp & P & O);rewrite(proj1 P)in Ptr;injection Ptr as <-.
pose proof(path_mapped _ _ _ _ M Begin)as Ms.
assert(Alloc:evaluate(allocate_output,s)=(None,a))by(inversion Ea;subst;assumption).
assert(Clear:evaluate(clear_output,a)=(None,b))by(inversion Eb;subst;assumption).
destruct(allocated_block_frontier s a bo fp sp Ms P O Alloc)as(Bo & Pa & Oa & Space).
pose proof(mapped_preserved _ _ _ _ Alloc Ms)as Ma.
assert(G:globals b=globals a)by(exact(clearing_block_globals a b bo (proj1 Ma) Bo (proj1(proj2(proj2(proj2(proj2(proj2 O)))))) ltac:(pose proof(w2n_lt(heap_next bo(n2w 88)));lia) Clear)).
destruct(initialized_output_prefix_frame s a b hdr bo fp sp Ms P O Low Alloc Clear)as(Pl' & _ & Keep).
assert(Loc:locals b=locals a)by(destruct(ordinary_call_exit _ _ _ _ _ Clear Logic.I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & _ & ->);reflexivity).
exists pl,hdr,bo,n;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qzc81.block_pointer_after_init) output_init _ _ _ (proj1 Ms) eq_refl Path));exact Block|].
split;[exact Nibble|].
split;[exact PlLow|].
split;[unfold has_word;rewrite Pl';exact Pl|split;[unfold has_word;rewrite Loc,(global_call_locals _ _ _ _ _ Alloc);exact Ntx|split]].
- rewrite Keep;[exact Count|rewrite frame_slot_offset;pose proof(proj1 Rows);pose proof(w2n_lt hdr);lia].
- split;[exact Bound|split;[rewrite G;exact Bo|split;[exact Low|split]]].
+ exists(heap_next bo(n2w 88));rewrite G;exact(conj(proj1 Pa)(conj Space(proj1(proj2 Oa)))).
+ apply(transport_decoded_spans s b pl hdr hdr Rows (N.le_refl _));intros;apply Keep;lia.
Qed.
End Qz184c.

Module Qz184d.
Import Qz45e Qz509.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc8e Qzc8f Qzc91 Qz208 Qz209 Qzc93 Qz351 Qz34e Qz76 Qz30c Qz70 Qzc92 Qzc Qz3ce.
Open Scope N_scope.
Import Qzc94 Qz4b6 Qz509.
Import Qzc95 Qzc97 Qz87e Qz3c6 Qz432 Qz96 Qzb5 Qz9b.
Import Qz2be Qz3b0 Qz2c0.
Import Qz2c1 Qzc98 Qzc99 Qzc9a Qz2e3 Qz50a Qz24e.
Import Qzc9b Qzca7 Qzc9c Qz6b2.
Import Qz22 Qz1d4 Qz1d1 Qz311 Qza1 Qza2 Qz351 Qz1db Qzb.
Import Qz1d5 Qz258 Qz11 Qzcaa Qzcab Qz428 Qzca9 Qzd7 Qz2e9 Qz2ef Qzed.
Import extra.
Import Qz257 Qz9af Qzcac Qz1e3 ProtectedGlobal Qzcaf Qza02.
Import Qz7ca Qz26 Qz1844 Qzc07.
Import SourceSemantics.
Import Qz184a Qzc9a Qz9c Qzb66 Qzc7f.
Import Qz184b Qzc97 Qz7cd Qz7ca Qz7cc Qz468 Qz313 Qz25e Qzc96 Qzd5e Qz45f Qzd5d.
Import Qzce8 Qzce6 Qz3c6 Qzce7 Qz9d Qzc0 Qz197.
Definition builder_route:=spine_route(before_call "bal_init")output_tail.
Example reflected_builder_route:unique_route builder_route (before_call "bal_init")output_tail bal_initialization_site.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition factory_frame_path ds p:=forall F(s t:state 64 F)bo frame,
unique_route ds (before_call "bal_init")p bal_initialization_site ->
follows_route ds p s bal_initialization_site t ->
mapped s ->FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->
allocated_through(w2n bo+88)(globals s) ->owned_below frame bo ->holds frame(memory s) ->
FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\allocated_through(w2n bo+88)(globals t) /\holds frame(memory t).

Local Lemma factory_store_path ds q off value:q<>Store(gas_addr(strlit "bo")off)value ->off<88 ->factory_frame_path ds q ->
factory_frame_path(seq_second::ds)(Seq(Store(gas_addr(strlit "bo")off)value)q).
Proof.
intros Diff Small IH F s t bo frame U (b & a & [= <-] & E & Path) M Bo Floor Below Held.
assert(W:evaluate(Store(gas_addr(strlit "bo")off)value,s)=(None,a))by(inversion E;subst;try contradiction;assumption).
destruct(store_keeps_bindings _ _ _ _ W)as(_ & G).
apply(IH F a t bo frame (proj2 U) Path (mapped_preserved _ _ _ _ W M) ltac:(rewrite G;exact Bo) ltac:(rewrite G;exact Floor) Below).
apply(frame_below frame bo (memory s)(memory a));[|exact Below|exact Held].
intros addr H;apply(store_above s a (gas_addr(strlit "bo")off) value (bo+n2w off)%w (w2n bo) M (gas_address_eval _ _ _ _ Bo));[rewrite frame_slot_offset;destruct Floor as(h & _ & Hi & _);pose proof(w2n_lt h);lia|exact W|lia].
Qed.
Local Lemma factory_binding_path ds q key sh args k:factory_frame_path ds q ->
factory_frame_path(binding_tail::ds)(DecCall key sh(block_factory_name k)args q).
Proof.
intros IH F s t bo frame U (b & a & [= <-] & E & Path) M Bo Floor Below Held.
destruct(installed_binding_edge ds (before_call "bal_init") _ _ _ _ _ bal_initialization_site _ _ U (proj1 M) E)as(pc & ls & rt & rv & mid & Call & Run & ->).
destruct(block_factory_frame k _ _ _ _ _ _ _ (w2n bo+88) frame M Call Floor ltac:(intros x H;specialize(Below x H);lia) Held Run)as(Floor' & Held').
pose proof(block_factory_globals k _ _ _ _ _ _ _ (proj1 M) Call Run (strlit "bo")(or_introl eq_refl))as B.
eapply IH;[exact(proj2 U)|exact Path|exact(mapped_preserved _ _ _ _ Run M)|exact(eq_trans B Bo)|exact Floor'|exact Below|exact Held'].
Qed.
Theorem builder_factory_frame_path:factory_frame_path builder_route output_tail.
Proof.
assert(Stop:factory_frame_path [] bal_initialization_site)by(intros F s t bo frame _ (_ & <-) _ B G _ H;auto).
repeat first[exact Stop|apply factory_store_path;[discriminate|vm_compute;reflexivity|]|apply(factory_binding_path _ _ _ _ _ BlockAllocate)|apply(factory_binding_path _ _ _ _ _ BlockList)].
Qed.
End Qz184d.

Module Qz184e.
Import Qz45e Qz509.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import lemmas.
Import Qzc8e Qzc8f Qzc91 Qz208 Qz209 Qzc93 Qz351 Qz34e Qz76 Qz30c Qz70 Qzc92 Qzc Qz3ce.
Open Scope N_scope.
Import Qzc94 Qz4b6 Qz509.
Import Qzc95 Qzc97 Qz87e Qz3c6 Qz432 Qz96 Qzb5 Qz9b.
Import Qz2be Qz3b0 Qz2c0.
Import Qz2c1 Qzc98 Qzc99 Qzc9a Qz2e3 Qz50a Qz24e.
Import Qzc9b Qzca7 Qzc9c Qz6b2.
Import Qz22 Qz1d4 Qz1d1 Qz311 Qza1 Qza2 Qz351 Qz1db Qzb.
Import Qz1d5 Qz258 Qz11 Qzcaa Qzcab Qz428 Qzca9 Qzd7 Qz2e9 Qz2ef Qzed.
Import extra.
Import Qz257 Qz9af Qzcac Qz1e3 ProtectedGlobal Qzcaf Qza02.
Import Qz7ca Qz26 Qz1844 Qzc07.
Import SourceSemantics.
Import Qz184a Qzc9a Qz9c Qzb66 Qzc7f.
Import Qz184b Qzc97 Qz7cd Qz7ca Qz7cc Qz468 Qz313 Qz25e Qzc96 Qzd5e Qz45f Qzd5d.
Import Qzce8 Qzce6 Qz3c6 Qzce7 Qz9d Qzc0 Qz197.
Import Qz184c Qz184d Qz50f Qz10fa Qzcf0 Qzd60.
Import Qzff3 Qz1847 Qzc81 Qz257.
Theorem initialized_builder_spans input ctxt s0 k t lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock t ->
reached Qz15.entry_call start bal_initialization_site t ->
exists pl hdr bo n,FLOOKUP(globals t)(strlit "bs")=Some(ValWord hdr) /\input_nibble_order start pl /\w2n sponge_frontier<=w2n pl /\has_word t(strlit "pl")pl /\has_word t(strlit "ntx")(n2w n) /\memory t(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\FLOOKUP(globals t)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\allocated_through(w2n bo+88)(globals t) /\decoded_tx_spans t pl hdr.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
pose proof reflected_builder_route as U.
destruct(recover_route _ _ _ _ _ _ U (proj1 M) Root)as(s & Visit & Path).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
destruct(initialized_cleared_spans input ctxt s0 k s lower D Prior Saved ltac:(pose proof(path_clock_bound _ _ _ _ (route_reaches _ _ _ _ _ Path));lia) Visit)as(pl & hdr & bo & n & Block & Nibble & PlLow & Pl & Ntx & Count & Bound & Bo & Low & Cap & Rows).
destruct(builder_factory_frame_path _ s t bo (prior_words(w2n hdr)(memory s)) U Path Ms Bo Cap ltac:(intros a Size;change(w2n a+8<=w2n hdr)in Size;lia) ltac:(intros addr H;reflexivity))as(Bt & Fl & Keep).
exists pl,hdr,bo,n;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qzc81.block_pointer_after_init) output_tail _ _ _ (proj1 Ms) eq_refl (route_reaches _ _ _ _ _ Path)));exact Block|].
split;[exact Nibble|].
split;[exact PlLow|].
split;[unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "pl") _ _ U eq_refl (proj1 Ms) Path);exact Pl|split].
- unfold has_word;rewrite(lexical_slot _ _ _ _ (strlit "ntx") _ _ U eq_refl (proj1 Ms) Path);exact Ntx.
- change(forall a,w2n a+8<=w2n hdr -> memory t a=memory s a)in Keep.
split;[rewrite Keep;[exact Count|rewrite frame_slot_offset;pose proof(proj1 Rows);pose proof(w2n_lt hdr);lia]|split;[exact Bound|split;[exact Bt|split;[exact Low|split;[exact Fl|]]]]].
apply(transport_decoded_spans s t pl hdr hdr Rows (N.le_refl _));intros;apply Keep;lia.
Qed.
Example first_beacon_builder_route:unique_route[seq_second;seq_second]beacon_site_mark bal_initialization_site beacon_call_site.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem initialized_beacon_spans input ctxt s0 k site lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
unpaired_releases_from Qz15.entry_call start lower ->saved_pair_words Qz15.entry_call start lower ->lower<=clock site ->
reached Qz15.entry_call start beacon_call_site site ->
exists pl hdr (bo:word 64) n,FLOOKUP(globals site)(strlit "bs")=Some(ValWord hdr) /\input_nibble_order start pl /\w2n sponge_frontier<=w2n pl /\has_word site(strlit "pl")pl /\has_word site(strlit "ntx")(n2w n) /\memory site(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\FLOOKUP(globals site)(strlit "bo")=Some(ValWord bo) /\w2n hdr<=w2n bo /\w2n hdr+88<=dimword 64 /\decoded_tx_spans site pl hdr /\installed_builder_regions site(w2n bo+88).
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(recover_route _ _ _ _ _ _ first_beacon_builder_route (proj1 M) Root)as(s & Visit & q & b & [= <-] & E & q2 & u & [= <-] & Sk & _ & <-).
assert(Skip:evaluate(panLang.Skip,b)=(None,u))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(Path:reached bal_initialization_site s beacon_call_site b)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E]|exact Sk]).
assert(Time:lower<=clock s)by(pose proof(path_clock_bound _ _ _ _ Path);lia).
destruct(initialized_builder_spans input ctxt s0 k s lower D Prior Saved Time Visit)as(pl & hdr & bo & n & Block & Nibble & PlLow & Pl & Ntx & Count & Bound & Bo & Low & Cap & Rows).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
pose proof(bal_site_arenas start s lower M (declaration_base _ _ _ D) Prior Saved Visit Time)as A.
assert(Run:evaluate(bal_call,s)=(None,b))by(inversion E;subst;assumption).
destruct(returning_builder_regions s b (w2n bo+88) Ms A Cap Run)as(Builder & lo & End & Pl' & _ & Keep).
assert(Loc:locals b=locals s)by(destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & _ & ->);reflexivity).
exists pl,hdr,bo,n;split;[rewrite(proj2(reached_keeps_key _ _ (proj1 Qzc81.block_pointer_after_init) bal_initialization_site _ _ _ (proj1 Ms) eq_refl Path));exact Block|].
split;[exact Nibble|].
split;[exact PlLow|].
split;[unfold has_word;rewrite Loc;exact Pl|split;[unfold has_word;rewrite Loc;exact Ntx|split]].
- rewrite Keep;[exact Count|rewrite frame_slot_offset;pose proof(proj1 Rows);pose proof(w2n_lt hdr);lia].
- split;[exact Bound|split;[rewrite(proj2(reached_keeps_key _ _ (proj1 block_output_name_checked) bal_initialization_site _ _ _ (proj1 Ms) eq_refl Path));exact Bo|]].
split;[exact Low|split;[destruct Cap as(hp & _ & Floor & _);pose proof(w2n_lt hp);lia|split;[|exact Builder]]].
apply(transport_decoded_spans s b pl hdr hdr Rows (N.le_refl _));intros;apply Keep;lia.
Qed.
End Qz184e.

Module Qz184f.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz45e Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2c1 Qza16 Qzcad Qz351 Qzcaa.
Import Qzce6 Qzce7 Qzcaf.
Import Qzce8 Qzd35 Qzcf8 Qz2ef Qz9c Qz12c.
Import Qzd3a Qz2be Qzcf0 Qzd39 Qzcf1 Qz848 Qzc4 Qz9b Qz1a0 Qz822.
Import Qz197.
Import Qzd3b Qzc93 Qzc92 Qz10dc.
Import Qz10db Qz1002 Qz10c4.
Import Qz9d Qz3c6.
Definition output_publication_frame {F}(s t:state 64 F) key (bo:word 64) limit:=
(forall j w,key<>j ->has_word s j w ->has_word t j w) /\
(forall a,w2n bo+88<=w2n a ->w2n a+8<=limit ->memory t a=memory s a).

Lemma factory_publication_frame {F} k key args pc ls sh (s fin t:state 64 F)
value bo limit fields off:
let st:=set_var key(ValWord value)(set_locals(locals s)fin)in
mapped s ->output_fields s bo limit fields ->off+8<=88 ->
Qz1d0.entry_call s(block_factory_name k)args pc ls sh ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord value)),fin) ->
evaluate(Store(gas_addr(strlit "bo")off)(Var Local key),st)=(None,t) ->
output_publication_frame s t key bo limit.
Proof.
intros st M L Small Entry Run Store.
destruct L as(Bo & Fit & Floor & Fields).
destruct(block_factory_frame k s fin args pc ls sh (ValWord value) limit
(prior_words limit(memory s)) M Entry Floor ltac:(auto) ltac:(intros a W;reflexivity) Run)as(_ & Earlier).
assert(G:FLOOKUP(globals st)(strlit "bo")=Some(ValWord bo)).
{ change(FLOOKUP(globals fin)(strlit "bo")=Some(ValWord bo)).
rewrite(block_factory_globals k _ _ _ _ _ _ _ (proj1 M) Entry Run)by auto;exact Bo. }
destruct(stored_word st t _ (Var Local key) _ value (gas_address_eval _ _ _ _ G)
ltac:(apply bind_same) Store)as(_ & _ & Other).
split.
- intros j w Ne H;unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Store)).
apply(bind_other _ _ _ _ _ Ne);exact H.
- intros a Above Before;rewrite Other;[apply Earlier;exact Before|].
intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(w2n_lt a);lia);lia.
Qed.
End Qz184f.

Module Qz1850.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz45e Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2c1 Qza16 Qzcad Qz351 Qzcaa.
Import Qzce6 Qzce7 Qzcaf.
Import Qzce8 Qzd35 Qzcf8 Qz2ef Qz9c Qz12c.
Import Qzd3a Qz2be Qzcf0 Qzd39 Qzcf1 Qz848 Qzc4 Qz9b Qz1a0 Qz822.
Import Qz197.
Import Qzd3b Qzc93 Qzc92 Qz10dc.
Import Qz184f.
Lemma output_allocation_pair_frame {F} key args off q(s sys:state 64 F)bo limit fields (size:word 64->Prop):
let cmd:=DecCall key One(strlit "alloc")args(output_pair_site key off q)in
mapped s ->off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->output_fields s bo limit fields ->
(forall vs,extra.OPT_MMAP(eval s)args=Some vs ->exists bytes,size bytes /\vs=[ValWord bytes]) ->
reached cmd s sysbody sys ->
exists t base bytes,reached cmd s q t /\reached q t sysbody sys /\size bytes /\limit<=w2n base /\
output_fields t bo(w2n base+w2n bytes)((off,base)::fields) /\ output_publication_frame s t key bo limit.
Proof.
intros cmd M Bound Apart L Desc Path.
destruct(output_binding_on_system_path BlockAllocate key args(output_pair_site key off q)s sys M eq_refl Path)
as(pc & ls & sh & value & fin & Ent & Run & At & Rest).
pose proof(output_factory_fields BlockAllocate s fin args pc ls sh (ValWord value)bo limit fields M L Ent Run)as Kept.
pose proof(fun t=>factory_publication_frame BlockAllocate key args pc ls sh s fin t value bo limit fields off M L Bound Ent Run)as Protect.
destruct Ent as(vs & Args & Look & _);destruct(Desc vs Args)as(bytes & Size & ->).
unfold lookup_code in Look;rewrite(proj1 M)in Look;change(block_factory_name BlockAllocate)with(strlit "alloc")in Look;
rewrite alloc_lookup_fields in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(heap_alloc_return en fin bytes (ValWord value)(proj1 M) eq_refl Run)
as(hp & H & Grow & Hi & Eq & _ & G) end;injection Eq as <-.
destruct L as(_ & Base & (p & Ptr & L & Max) & _);change(heap_ptr_at s value)in H;
unfold heap_ptr_at in H;rewrite H in Ptr;injection Ptr as <-.
specialize(Grow Max).
set(st:=set_var key(ValWord value)(set_locals(locals s)fin))in *.
assert(Ls:output_fields st bo(w2n value+w2n bytes)fields).
{ destruct Kept as(B & _ & _ & Fields);split;[exact B|split;[lia|split;[|exact Fields]]].
exists(heap_next value bytes);split;[change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord(heap_next value bytes)));
rewrite G,FLOOKUP_UPDATE;reflexivity|lia]. }
destruct(skip_excluded_system_prefix st sys(Store(gas_addr(strlit "bo")off)(Var Local key))q ltac:(discriminate) eq_refl
(path_mapped _ _ _ _ M At)Rest)as(t & RunStore & More & Visit).
destruct(output_fields_store_scalar st t bo _ fields off (Var Local key) value Ls ltac:(apply bind_same) ltac:(lia) Apart RunStore)
as((B & Fit & Floor & Old) & New).
specialize(Protect t RunStore).
exists t,value,bytes;split;[exact(reached_trans _ _ _ _ _ _ At Visit)|split;[exact More|split;[exact Size|split;[exact L|]]]].
split;[|exact Protect].
split;[exact B|split;[exact Fit|split;[exact Floor|]]].
intros j v [Pair|In];[injection Pair as <- <-;exact(conj Bound New)|exact(Old j v In)].
Qed.
Lemma output_allocation_pair {F} key args off q(s sys:state 64 F)bo limit fields (size:word 64->Prop):
let cmd:=DecCall key One(strlit "alloc")args(output_pair_site key off q)in
mapped s ->off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->output_fields s bo limit fields ->
(forall vs,extra.OPT_MMAP(eval s)args=Some vs ->exists bytes,size bytes /\vs=[ValWord bytes]) ->
reached cmd s sysbody sys ->
exists t base bytes,reached cmd s q t /\reached q t sysbody sys /\size bytes /\limit<=w2n base /\
output_fields t bo(w2n base+w2n bytes)((off,base)::fields).
Proof.
intros cmd M Bound Apart L Desc Path.
destruct(output_allocation_pair_frame key args off q s sys bo limit fields size M Bound Apart L Desc Path)
as(t & base & bytes & A & B & Sz & Low & Fields & _).
exists t,base,bytes;exact(conj A(conj B(conj Sz(conj Low Fields)))).
Qed.
Theorem receipt_request_allocation_order {F}(s sys:state 64 F)bo:
mapped s ->output_fields s bo(w2n bo+88)[(64,n2w 0)] ->reached output_tail s sysbody sys ->
exists pub t rcs req count,reached output_tail s receipt_alloc pub /\reached receipt_alloc pub sysbody sys /\has_word pub(strlit "ntx")count /\
reached output_tail s after_request_publish t /\reached after_request_publish t sysbody sys /\
w2n bo+88<=w2n rcs /\w2n rcs+w2n(array_bytes count)<=w2n req /\
output_fields t bo(w2n req+128)[(56,req);(32,rcs);(64,n2w 0)].
Proof.
intros M L Path.
destruct(output_factory_pair BlockAllocate (strlit "txs") _ 24 _ s sys bo _ [(64,n2w 0)] M eq_refl ltac:(lia)
ltac:(intros j v [E|[]];apply(f_equal fst)in E;cbn in E;lia)L Path)as(pub & _ & A & Ar & La & _).
assert(Count:forall vs,extra.OPT_MMAP(eval pub)[count_bytes]=Some vs ->exists bytes,
(exists n,has_word pub(strlit "ntx")n /\bytes=array_bytes n) /\vs=[ValWord bytes]).
{ intros vs Args;destruct(count_bytes_read pub vs Args)as(n & Ntx & ->);exists(array_bytes n);eauto. }
destruct(output_allocation_pair (strlit "rcs")[count_bytes]32 _ pub sys bo _ [(64,n2w 0)] _
(path_mapped _ _ _ _ M A)ltac:(lia)ltac:(intros j v [E|[]];apply(f_equal fst)in E;cbn in E;lia)La Count Ar)
as(b & rcs & bytes & B & Br & (n & Ntx & ->) & Space & Lb).
pose proof(reached_trans _ _ _ _ _ _ A B)as AB.
destruct(output_factory_pair BlockList (strlit "logs") _ 40 before_request_array b sys bo _ [(32,rcs);(64,n2w 0)]
(path_mapped _ _ _ _ M AB)eq_refl ltac:(lia)ltac:(intros j v [E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)Lb Br)
as(c & _ & C & Cr & Lc & _).
pose proof(reached_trans _ _ _ _ _ _ AB C)as AC.
assert(Size:forall vs,extra.OPT_MMAP(eval c)req_args=Some vs ->exists bytes,bytes=n2w 128 /\vs=[ValWord bytes]).
{ intros vs E;change(Some[ValWord(n2w 128)]=Some vs)in E;injection E as <-;eauto. }
destruct(output_allocation_pair (strlit "reqs")req_args 56 after_request_publish c sys bo _ [(32,rcs);(64,n2w 0)] _
(path_mapped _ _ _ _ M AC)ltac:(lia)ltac:(intros j v [E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)Lc Size Cr)
as(t & req & bytes & T & Rest & -> & End & Fields).
exists pub,t,rcs,req,n;exact(conj A(conj Ar(conj Ntx(conj(reached_trans _ _ _ _ _ _ AC T)(conj Rest(conj Space(conj End Fields))))))).
Qed.
End Qz1850.

Module Qz1851.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz45e Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2c1 Qza16 Qzcad Qz351 Qzcaa.
Import Qzce6 Qzce7 Qzcaf.
Import Qzce8 Qzd35 Qzcf8 Qz2ef Qz9c Qz12c.
Import Qzd3a Qz2be Qzcf0 Qz848 Qzc4 Qz9b Qz1a0 Qz822.
Import Qz197.
Import Qzd3b Qzc93 Qzc92 Qz10dc.
Import Qz1850 Qz10ac Qzcf1 Qzd39 Qz96 Qz7ca Qz30c.
Theorem initialized_receipt_request_order input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start sysbody sys ->lower<=clock sys ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
exists pub t bo rcs req count,reached Qz15.entry_call start receipt_alloc pub /\has_word pub(strlit "ntx")count /\
reached Qz15.entry_call start after_request_publish t /\reached after_request_publish t sysbody sys /\
w2n bo+88<=w2n rcs /\w2n rcs+w2n count*16+16<=w2n req /\
output_fields t bo(w2n req+128)[(56,req);(32,rcs);(64,n2w 0)].
Proof.
intros D start Sys Cut U P.
destruct(initialized_request_count_zero input ctxt s0 k sys lower D Sys Cut U P)
as(s & hdr & bo & hp & fp & sp & At & Path & Bo & Low & Room & Ptr & Ord & Tab & Zero).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(F0:output_fields s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exists hp;exact(conj(proj1 Ptr)(conj Room(proj1(proj2 Ord))))|]]].
intros j x [E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(receipt_request_allocation_order s sys bo(path_mapped _ _ _ _ M At)F0 Path)
as(pub & t & rcs & req & count & Pub & Later & Count & T & Rest & Space & End & Fields).
pose proof(reached_trans _ _ _ _ _ _ At Pub)as Root.
pose proof(initialized_timed_receipt_count_size input ctxt s0 k lower D U P pub count Root
ltac:(pose proof(path_clock_bound _ _ _ _ Later);lia) Count)as Size.
assert(Bytes:w2n(array_bytes count)=w2n count*16+16).
{ unfold array_bytes,word_mul,word_add;rewrite !w2n_n2w.
change(dimword 64)with 18446744073709551616 in *;rewrite !N.mod_small by lia;lia. }
rewrite Bytes in End;assert(Bound:w2n rcs+w2n count*16+16<=w2n req)by lia;exists pub,t,bo,rcs,req,count.
exact(conj Root(conj Count(conj(reached_trans _ _ _ _ _ _ At T)(conj Rest(conj Space(conj Bound Fields)))))).
Qed.
End Qz1851.

Module Qz1852.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz45e Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2c1 Qza16 Qzcad Qz351 Qzcaa.
Import Qzce6 Qzce7 Qzcaf.
Import Qzce8 Qzd35 Qzcf8 Qz2ef Qz9c Qz12c.
Import Qzd3a Qz2be Qz848 Qzc4 Qz9b Qz1a0 Qz822.
Import Qz197.
Import Qzd3b Qzc93 Qzc92 Qz10dc.
Import Qz1850 Qz10ac Qzcf1 Qzd39 Qz96 Qz7ca Qz30c.
Import Qz1851 Qzcf0 Qzd3d Qzcf9 Qz114a.
Lemma request_fields_reach_builder {F}(s sys:state 64 F)bo limit fields:
mapped s ->(forall off v,List.In(off,v)fields ->off<=64) ->output_fields s bo limit fields ->reached after_request_publish s sysbody sys ->
exists t,reached after_request_publish s bal_initialization_site t /\reached bal_initialization_site t sysbody sys /\output_fields t bo limit fields.
Proof.
intros M Older L R.
set(tail:=Seq(Store(gas_addr(strlit "bo")80)(Var Local(strlit "ntx")))bal_initialization_site).
destruct(output_factory_pair BlockList (strlit "rls") _ 72 tail s sys bo _ fields M eq_refl ltac:(lia) ltac:(intros j x I;specialize(Older j x I);lia) L R)as(u & _ & A & Rest & Lu & _).
destruct(skip_excluded_system_prefix u sys (Store(gas_addr(strlit "bo")80)(Var Local(strlit "ntx"))) bal_initialization_site ltac:(discriminate) eq_refl (path_mapped _ _ _ _ M A) Rest)as(t & StoreRun & Next & Visit).
exists t;split;[eapply reached_trans;[exact A|exact Visit]|split;[exact Next|]].
apply(output_fields_store_above u t bo _ _ 80 _ (path_mapped _ _ _ _ M A) Lu ltac:(lia) ltac:(intros j x I;specialize(Older j x I);lia) StoreRun).
Qed.
Theorem beacon_receipt_request_order input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start sysbody sys ->lower<=clock sys ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
exists pub b bo rcs req count,reached Qz15.entry_call start receipt_alloc pub /\has_word pub(strlit "ntx")count /\
reached Qz15.entry_call start beacon_call_site b /\reached beacon_call_site b sysbody sys /\
w2n bo+88<=w2n rcs /\w2n rcs+w2n count*16+16<=w2n req /\
output_fields b bo(w2n req+128)[(56,req);(32,rcs);(64,n2w 0)].
Proof.
intros D start Sys Cut Prior Saved.
destruct(initialized_receipt_request_order input ctxt s0 k sys lower D Sys Cut Prior Saved)
as(pub & t & bo & rcs & req & count & Pub & Count & T & Rest & Space & EndSize & Fields).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(request_fields_reach_builder t sys bo (w2n req+128) [(56,req);(32,rcs);(64,n2w 0)] (path_mapped _ _ _ _ M T)
ltac:(intros off v [E|[E|[E|[]]]];apply(f_equal fst)in E;cbn in E;lia) Fields Rest)as(b & B & Next & Fb).
pose proof(reached_trans _ _ _ _ _ _ T B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(bal_site_arenas start b lower M (declaration_base _ _ _ D) Prior Saved Full ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & cal & E & R)];[discriminate Bad|];inversion E;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) bal_call _ _ _ (proj1 Mb) eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(bal_call,_)=(None,_) |- _=>pose proof(returning_bal_fields _ _ bo _ _ Mb A Fb H)as AfterFields end.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & next & Sk & End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) panLang.Skip _ _ _ (child_code _ _ _ _ (proj1 Mb) E) eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
eexists pub,_,bo,rcs,req,count;split;[exact Pub|split;[exact Count|split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|exact(conj End(conj Space(conj EndSize AfterFields)))]]].
Qed.
End Qz1852.

Module Qz1853.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz45e Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2c1 Qza16 Qzcad Qz351 Qzcaa.
Import Qzce6 Qzce7 Qzcaf.
Import Qzce8 Qzd35 Qzcf8 Qz2ef Qz9c Qz12c.
Import Qzd3a Qz2be Qzcf0 Qzd39 Qzcf1 Qz848 Qzc4 Qz9b Qz1a0 Qz822.
Import Qz197.
Import Qzd3b Qzc93 Qzc92 Qz10dc.
Import Qz10db Qz1002 Qz10c4 Qz1850.
Import Qz184f Qz9d.
Lemma output_vector_pair {F} key off q(s sys:state 64 F)bo limit fields:
let cmd:=DecCall key One(strlit "lst_new")block_list_args(output_pair_site key off q)in
mapped s ->off+8<=88 ->(forall j v,List.In(j,v)fields ->j<>off) ->output_fields s bo limit fields ->
reached cmd s sysbody sys ->
exists t l data,reached cmd s q t /\reached q t sysbody sys /\limit<=w2n l /\w2n l+24<=w2n data /\
output_fields t bo(w2n data+128)((off,l)::fields) /\vector_words t l data 0 16 /\ output_publication_frame s t key bo limit.
Proof.
intros cmd M Bound Apart L Path.
destruct(output_binding_on_system_path BlockList key block_list_args(output_pair_site key off q)s sys M eq_refl Path)
as(pc & ls & sh & value & fin & Ent & Run & At & Rest).
pose proof(output_factory_fields BlockList s fin block_list_args pc ls sh (ValWord value)bo limit fields M L Ent Run)as Kept.
pose proof(fun t=>factory_publication_frame BlockList key block_list_args pc ls sh s fin t value bo limit fields off M L Bound Ent Run)as Protect.
destruct(block_list_entry s pc ls sh(proj1 M)Ent)as(-> & State);rewrite State in Run.
destruct L as(_ & Base & (l & Ptr & Low & Max) & _).
destruct(heap_list_vector_storage (initial_vector_entry s)fin l (ValWord value)(proj1 M) Ptr Max Run)
as(esz & cap & Esz & Cap & Next & Room & Eq & Head & Words).
change(Some(ValWord(n2w 8:word 64))=Some(ValWord esz))in Esz;
change(Some(ValWord(n2w 16:word 64))=Some(ValWord cap))in Cap.
injection Esz as <-;injection Cap as <-;injection Eq as ->.
set(data:=heap_next l(n2w 24))in *;set(top:=heap_next data(n2w 128))in *.
change(heap_ptr_at fin top)in Next;change(w2n data+128<=w2n top<=w2n heap_limit)in Room.
set(st:=set_var key(ValWord l)(set_locals(locals s)fin))in *.
assert(Ls:output_fields st bo(w2n data+128)fields).
{ destruct Kept as(B & _ & _ & Fields);split;[exact B|split;[lia|split;[exists top;exact(conj Next Room)|exact Fields]]]. }
destruct(skip_excluded_system_prefix st sys (Store(gas_addr(strlit "bo")off)(Var Local key))q
ltac:(discriminate) eq_refl(path_mapped _ _ _ _ M At)Rest)as(t & Write & More & Visit).
destruct(output_fields_store_scalar st t bo _ fields off (Var Local key) l Ls ltac:(apply bind_same) ltac:(lia) Apart Write)as((B & Fit & Floor & Old) & New).
destruct(stored_word st t _ (Var Local key) _ l (gas_address_eval _ _ _ _ (proj1 Ls)) ltac:(apply bind_same) Write)as(_ & _ & Preserve).
exists t,l,data;split;[exact(reached_trans _ _ _ _ _ _ At Visit)|split;[exact More|split;[exact Low|split;[exact(proj1 Head)|split]]]].
- split;[exact B|split;[exact Fit|split;[exact Floor|]]].
intros j v [Pair|In];[injection Pair as <- <-;exact(conj Bound New)|exact(Old j v In)].
- split;[|exact(Protect t Write)].
assert(Frame:forall i,i+8<=24 ->gas_cell t l i=gas_cell fin l i).
{ intros i I;unfold gas_cell;apply Preserve;intro E;apply(f_equal w2n)in E;rewrite !frame_slot_offset in E by(pose proof(w2n_lt top);lia);lia. }
destruct Words as(Data & Count & Capacity);split;[rewrite Frame by lia;exact Data|split;rewrite Frame by lia;assumption].
Qed.

Definition output_count_site :=
Seq (Store (gas_addr (strlit "bo") 80) (Var Local (strlit "ntx"))) bal_initialization_site.




Lemma published_vector_words {F}(s t:state 64 F) key bo limit l data count cap:
output_publication_frame s t key bo limit ->
w2n bo+88<=w2n l -> w2n l+24<=limit -> limit<dimword 64 ->
vector_words s l data count cap -> vector_words t l data count cap.
Proof.
intros (_ & Keep) Lo Hi Fit (D & N & C).
assert(E:forall i,i+8<=24 ->gas_cell t l i=gas_cell s l i).
{ intros i I;unfold gas_cell;apply Keep;rewrite frame_slot_offset by lia;lia. }
split;[rewrite E by lia;exact D|split;rewrite E by lia;assumption].
Qed.

Theorem both_receipt_vectors_at_builder {F}(s sys:state 64 F)bo:
mapped s ->output_fields s bo(w2n bo+88)[(64,n2w 0)] ->reached output_tail s sysbody sys ->
exists pub t rcs req count logs logdata stable data,
reached output_tail s receipt_alloc pub /\ reached receipt_alloc pub sysbody sys /\has_word pub(strlit "ntx")count /\
reached output_tail s bal_initialization_site t /\reached bal_initialization_site t sysbody sys /\
w2n bo+88<=w2n rcs /\w2n rcs+w2n(array_bytes count)<=w2n logs /\
w2n logs+24<=w2n logdata /\w2n logdata+128<=w2n req /\
w2n req+128<=w2n stable /\w2n stable+24<=w2n data /\
output_fields t bo(w2n data+128)[(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)] /\
vector_words t logs logdata 0 16 /\ vector_words t stable data 0 16 /\
leaf_table_slot t bo 80 count.
Proof.
intros M L Path.
destruct(output_factory_pair BlockAllocate (strlit "txs") _ 24 _ s sys bo _ [(64,n2w 0)] M eq_refl ltac:(lia)
ltac:(intros j v [E|[]];apply(f_equal fst)in E;cbn in E;lia)L Path)as(pub & _ & A & Ar & La & _).
assert(Count:forall vs,extra.OPT_MMAP(eval pub)[count_bytes]=Some vs ->exists bytes,
(exists n,has_word pub(strlit "ntx")n /\bytes=array_bytes n) /\vs=[ValWord bytes]).
{ intros vs Args;destruct(count_bytes_read pub vs Args)as(n & Ntx & ->);exists(array_bytes n);eauto. }
destruct(output_allocation_pair_frame (strlit "rcs")[count_bytes]32 _ pub sys bo _ [(64,n2w 0)] _
(path_mapped _ _ _ _ M A)ltac:(lia)ltac:(intros j v [E|[]];apply(f_equal fst)in E;cbn in E;lia)La Count Ar)
as(b & rcs & bytes & B & Br & (n & Ntx & ->) & Space & Lb & F1).
pose proof(reached_trans _ _ _ _ _ _ A B)as AB.

destruct(output_vector_pair (strlit "logs") 40 before_request_array b sys bo _ [(32,rcs);(64,n2w 0)]
(path_mapped _ _ _ _ M AB)ltac:(lia)
ltac:(intros j x [E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)Lb Br)
as(c & logs & logdata & C & Cr & Logs & Logdata & Lc & Vc & F2).
pose proof(reached_trans _ _ _ _ _ _ AB C)as AC.
assert(Size:forall vs,extra.OPT_MMAP(eval c)req_args=Some vs ->exists bytes,bytes=n2w 128 /\vs=[ValWord bytes]).
{ intros vs E;change(Some[ValWord(n2w 128)]=Some vs)in E;injection E as <-;eauto. }
destruct(output_allocation_pair_frame (strlit "reqs")req_args 56 after_request_publish c sys bo _
[(40,logs);(32,rcs);(64,n2w 0)] _ (path_mapped _ _ _ _ M AC)ltac:(lia)
ltac:(intros j x [E|[E|[E|[]]]];apply(f_equal fst)in E;cbn in E;lia)Lc Size Cr)
as(u & req & bytes & U & Ur & -> & Req & Lu & F3).
pose proof(reached_trans _ _ _ _ _ _ AC U)as AU.
destruct(output_vector_pair (strlit "rls") 72 output_count_site u sys bo _
[(56,req);(40,logs);(32,rcs);(64,n2w 0)] (path_mapped _ _ _ _ M AU)ltac:(lia)
ltac:(intros j x [E|[E|[E|[E|[]]]]];apply(f_equal fst)in E;cbn in E;lia)Lu Ur)
as(v & stable & data & V & Vr & Stable & Data & Lv & Sv & F4).
pose proof(reached_trans _ _ _ _ _ _ AU V)as AV.
destruct(skip_excluded_system_prefix v sys (Store(gas_addr(strlit "bo")80)(Var Local(strlit "ntx")))
bal_initialization_site ltac:(discriminate) eq_refl (path_mapped _ _ _ _ M AV)Vr)
as(t & Write & More & Visit).
change(w2n req+128<=w2n stable)in Stable.
change(output_publication_frame u v (strlit "rls") bo (w2n req+128))in F4.
assert(Nv:has_word v(strlit "ntx") n).
{ apply(proj1 F4);[discriminate|apply(proj1 F3);[discriminate|apply(proj1 F2);[discriminate|apply(proj1 F1);[discriminate|exact Ntx]]]]. }
destruct(output_fields_store_scalar v t bo _ [(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]
80 (Var Local(strlit "ntx")) n Lv Nv ltac:(lia)
ltac:(intros j x [E|[E|[E|[E|[E|[]]]]]];apply(f_equal fst)in E;cbn in E;lia) Write)as(Lt & CountSlot).
destruct(stored_word v t _ (Var Local(strlit "ntx")) _ n (gas_address_eval _ _ _ _ (proj1 Lv)) Nv Write)as(_ & _ & Cells).
assert(F5:output_publication_frame v t (strlit "ntx") bo (w2n data+128)).
{ split;[intros j w _ H;unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Write));exact H|].
intros a X Y;apply Cells;intro E;apply(f_equal w2n)in E;rewrite frame_slot_offset in E by(pose proof(w2n_lt a);lia);lia. }
destruct(proj1(proj2(proj2 Lv)))as(hp & H & Low & High).
pose proof(w2n_lt hp)as Fit.
exists pub,t,rcs,req,n,logs,logdata,stable,data.
split;[exact A|split;[exact Ar|split;[exact Ntx|]]].
refine(conj(reached_trans _ _ _ _ _ _ AV Visit)(conj More(conj Space(conj Logs(conj Logdata
(conj Req(conj Stable(conj Data(conj Lt(conj _ (conj _ CountSlot))))))))))).
- apply(published_vector_words _ _ _ _ _ _ _ _ _ F5);try lia.
apply(published_vector_words _ _ _ _ _ _ _ _ _ F4);try lia.
apply(published_vector_words _ _ _ _ _ _ _ _ _ F3);try lia;exact Vc.
- apply(published_vector_words _ _ _ _ _ _ _ _ _ F5);try lia;exact Sv.
Qed.
End Qz1853.

Module Qz1854.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz45e Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2c1 Qza16 Qzcad Qz351 Qzcaa.
Import Qzce6 Qzce7 Qzcaf.
Import Qzce8 Qzd35 Qzcf8 Qz2ef Qz9c Qz12c.
Import Qzd3a Qz2be Qz848 Qzc4 Qz9b Qz1a0 Qz822.
Import Qz197.
Import Qzd3b Qzc93 Qzc92 Qz10dc.
Import Qz1850 Qz10ac Qzcf1 Qzd39 Qz96 Qz7ca Qz30c.
Import Qz1851 Qzcf0 Qzd3d Qzcf9 Qz114a.
Import Qz1853 Qz184f Qz10c4 Qzd60.
Theorem initialized_beacon_receipt_vectors input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start sysbody sys ->lower<=clock sys ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
exists b bo rcs req count logs logdata stable data,
reached Qz15.entry_call start beacon_call_site b /\reached beacon_call_site b sysbody sys /\
w2n bo+88<=w2n rcs /\w2n rcs+w2n count*16+16<=w2n logs /\
w2n logs+24<=w2n logdata /\w2n logdata+128<=w2n req /\
w2n req+128<=w2n stable /\w2n stable+24<=w2n data /\
output_fields b bo(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)] /\
installed_builder_regions b (w2n data+128) /\vector_words b logs logdata 0 16 /\ vector_words b stable data 0 16.
Proof.
intros D start Sys Cut U P.
destruct(initialized_request_count_zero input ctxt s0 k sys lower D Sys Cut U P)
as(s & hdr & bo & hp & fp & sp & At & Path & Bo & Low & Room & Ptr & Ord & Tab & Zero).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(F0:output_fields s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exists hp;exact(conj(proj1 Ptr)(conj Room(proj1(proj2 Ord))))|]]].
intros j x [E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(both_receipt_vectors_at_builder s sys bo(path_mapped _ _ _ _ M At)F0 Path)
as(pub & b & rcs & req & count & logs & logdata & stable & data & Pub & Later & Count & T & Next &
Rcs & Amount & Logs & Logdata & Req & Stable & Fb & Lw & Sw & CountSlot).
pose proof(reached_trans _ _ _ _ _ _ At Pub)as Root.
pose proof(initialized_timed_receipt_count_size input ctxt s0 k lower D U P pub count Root
ltac:(pose proof(path_clock_bound _ _ _ _ Later);lia) Count)as Size.
assert(Bytes:w2n(array_bytes count)=w2n count*16+16).
{ unfold array_bytes,word_mul,word_add;rewrite !w2n_n2w.
change(dimword 64)with 18446744073709551616 in *;rewrite !N.mod_small by lia;lia. }
rewrite Bytes,N.add_assoc in Amount.
pose proof(reached_trans _ _ _ _ _ _ At T)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(bal_site_arenas start b lower M (declaration_base _ _ _ D) U P Full ltac:(pose proof(path_clock_bound _ _ _ _ Next);lia))as Arena.
assert(AllFields:output_fields b bo(w2n data+128)[(80,count);(72,stable);(56,req);(40,logs);(32,rcs);(64,n2w 0)]).
{ destruct Fb as(G & LowB & H & Cells);split;[exact G|split;[exact LowB|split;[exact H|]]].
intros j x [E|I];[injection E as <- <-;split;[lia|exact CountSlot]|exact(Cells _ _ I)]. }
rewrite bal_site_shape in Next.
destruct(reach_first _ _ _ _ Next)as[(Bad & _)|(p & cal & E & R)];[discriminate Bad|];inversion E;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) bal_call _ _ _ (proj1 Mb) eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(bal_call,_)=(None,_) |- _=>pose proof(returning_bal_fields _ _ bo _ _ Mb Arena AllFields H)as AfterFields;
destruct(returning_builder_regions _ _ (w2n data+128) Mb Arena (proj1(proj2(proj2 Fb))) H)
as(Installed & edge & Floor & _ & _ & Keep) end.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & next & Sk & End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) panLang.Skip _ _ _ (child_code _ _ _ _ (proj1 Mb) E) eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
lazymatch type of Keep with forall a, _ ->memory ?fin a=_ =>
assert(Frame:output_publication_frame b fin (strlit "ntx") bo (w2n data+128))
by(split;[intros j w Ne H;unfold has_word;rewrite(discard_call_locals _ _ _ _ ltac:(eassumption));exact H|intros a _ EndA;apply Keep;lia]) end.
destruct(proj1(proj2(proj2 Fb)))as(h & _ & Bound & _);pose proof(w2n_lt h).
eexists _,bo,rcs,req,count,logs,logdata,stable,data;split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|].
refine(conj End(conj Rcs(conj Amount(conj Logs(conj Logdata(conj Req(conj Stable(conj AfterFields(conj Installed(conj _ _)))))))))).
- eapply published_vector_words;[exact Frame|lia|lia|lia|exact Lw].
- eapply published_vector_words;[exact Frame|lia|lia|lia|exact Sw].
Qed.
End Qz1854.

Module Qz1855.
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
Import Qzffd Qz7da Qz7d9 Qz7b1 Qz7b3.
Import Qz12c Qz950 Qz87a Qzffc Qz8e Qz339 Qz33b Qz25e.
Import alignment.
Import Qzffe Qz1db Qzb2e Qz1d1 Qz2e3 Qz24e Qz505 Qza1 Qz489 Qz78e Qz785 Qz30f Qz487 Qz255.
Import Qz2c1 Qzfff Qz2ab Qz250 Qz6f Qz311 Qz256 Qz1e3 Qz248 Qz7f7.
Definition release_callees f:=existsb(fun k=>bool_decide(f=k))(map strlit["scratch_release";"frame_mem_release"]).
Example settlement_release_writes:forallb(excluded_entry memory_store_site release_callees)(functions guestAst)=true /\
excludes_site memory_store_site release_callees after_merge=true /\checked_writes after_merge=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma settlement_release_frame {F}(s t:state 64 F) r frame:
code s=guest_table ->evaluate(after_merge,s)=(r,t) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Run;apply(holds_local frame);intros a _.
destruct settlement_release_writes as(Closed & No & Shape).
refine(run_memory_cell after_merge s a C _ (after_merge,s)(reached_root _ _) Shape r t Run).
split;intros;exfalso;match goal with H:reached after_merge s ?q ?st |- _=>pose proof(excluded_reach _ _ Closed after_merge s q st C No H)as Bad;discriminate Bad end.
Qed.
End Qz1855.

Module Qz1856.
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
Import Qz505 Qza1 Qza2 Qz785 Qz489 Qz488 Qz487 Qz483 Qze0d Qze13 Qz30f Qz2ef Qz1dd.
Import Qze14.
Local Opaque arithmetic_reader arithmetic_read_only invariant_check guest_table guestAst evaluate.
Import Qz78e.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,mapped x ->memory_globals y=memory_globals x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable leaf:prog 64->bool.
Variable p:prog 64.
Hypothesis leaves:forall q,List.In q(invariant_sites leaf p) ->leaf q=true ->preserves_phrase root start P q.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,List.In site(invariant_sites leaf p) ->allow f=true ->calls_here site f args ->preserves_invocation root start P site f args.
Hypothesis mapped_start:mapped start.
Lemma framed_sites_sound:invariant_check leaf allow p=true ->preserves_phrase root start P p.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u /\mapped u /\memaddrs u=memaddrs start /\be u=be start /\memory_globals x=memory_globals u).
assert(Same:forall x y:state 64 F,memory_globals y=memory_globals x ->Lift x ->Lift y).
{ intros x y E (u & Pu & Mu & Du & Bu & Eq);exists u;split;[exact Pu|split;[exact Mu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B (u & Pu & Mu & Du & Bu & Eq);eapply transfer;[exact Mu|exact Eq|exact(eq_trans D (eq_sym Du))|exact(eq_trans B (eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start /\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(mapped_preserved q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(H:preserves_phrase root start Lift p).
{ refine(checked_sites_sound root start Lift Same _ _ p Check _ _).
- intros q In Pass x r t At L E Flow;destruct(Run q x r t At E)as(D & B).
assert(Px:P x)by(apply Get;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
exists t;exact(conj(leaves q In Pass x r t At Px E Flow)(conj (mapped_preserved _ _ _ _ E(path_mapped _ _ _ _ mapped_start At))(conj D(conj B eq_refl)))).
- intros site f args In Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(calls site f args In Allowed Here x b ls rt r t At Px Enter E Flow)as Pt.
pose proof(mapped_preserved _ _ _ _ E (Mx:mapped(set_locals ls(dec_clock x))))as Mt.
exists t;split;[exact Pt|split;[exact Mt|]].
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]]. }
intros x r t At Px E Flow;destruct(Run p x r t At E)as(D & B);apply(Get t D B).
apply(H x r t At);[|exact E|exact Flow].
exists x;split;[exact Px|split;[exact(path_mapped _ _ _ _ mapped_start At)|]].
split;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|split;[exact(reached_byte_order _ _ _ _ At)|reflexivity]].
Qed.
End effect_proof.
End Qz1856.

Module Qz1857.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz30c Qz309 Qz30a.
Import Qz465 Qz464 Qz5ec Qz348.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30d Qz30e.
Import Qz30f Qz306 Qz307 Qz308 Qz248.
Import Qz1e3 Qz1a0 Qz9b Qz5ce Qz5ed Qz5da Qz5d8 Qz5cf Qz5cc.
Import alignment.
Import Qz5ef Qz45e Qz45d Qz462.
Import Qz5f0 Qz1e2 Qz432 Qz428 Qz5d7 Qz5d6.
Import Qz633 Qz9e1.

Import Qza17 Qz3b0 Qz1df.
Import Qz5d5 Qz5d4 Qz463 Qza1f.
Import Qz30a.
Theorem resuming_marked_heap_floor {F} p(s t:state 64 F) low r:
code s=guest_table ->check_marks [] p=true ->writes_other_heap p=true ->
excludes_site mem_init_mark after_memory_init p=true ->allocated_through low(globals s) ->
evaluate(p,s)=(r,t) ->heap_resumes r ->allocated_through low(globals t).
Proof.
intros C Marks Pure No Init E Resume.
assert(NoInit:forall q y args,reached p s q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ C No Visit)as Off.
destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
assert(Saved:saved_floor_from p s low 0).
{ apply(all_saved_floors p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(reached_pointer_property p s lower (above_floor low) C (reachable_floor_writer p s low C NoInit lower Old)
heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
exact(pointer_run_post p s 0 (above_floor low) C (reachable_floor_writer p s low C NoInit 0 Saved) (p,s)(reached_root _ _) Pure _ t E Resume (N.le_0_l _) Init).
Qed.
End Qz1857.

Module Qz1858.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz14d4 Qz13fc Qz14fe Qz14fd Qz14ff Qz150a Qz150b Qz1459 Qzd71 Qzc9d Qzca8 Qz3ce Qz1d0 Qz1a0 Qz96 Qz45f Qz30c Qz7ca Qza0 Qz9d9 Qz9d Qz45e Qz1e Qz15 Qzf Qzd Qz1dd Qz2ef Qz7cd Qz9b Qzaf Qz957 Qz257 Qz84f Qzd39 Qz432 Qzd16 Qza07 Qzd0b.
Open Scope N_scope.

Import Qz819 Qzc4 Qz12c Qz150d Qz17f6 Qz17f7.

Import Qz17f8 Qz1d4 Qz1006 Qz1755 Qz17fa Qzfff Qz78e.

Import Qz17fc Qzd16 Qza07 Qzd6a.
Theorem catalog_window_frame {F}(s t:state 64 F)bo arr pl rows n bs cell low hp top:
mapped s ->heap_ptr_at s hp ->heap_ptr_at t top ->w2n hp<=w2n top<=w2n heap_limit ->
memaddrs t=memaddrs s ->be t=be s ->low<=w2n pl ->low<=w2n bo ->
(forall a,low<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
prior_withdrawal_catalog s bo arr pl rows n bs cell ->prior_withdrawal_catalog t bo arr pl rows n bs cell.
Proof.
intros M H Top Span D B PlLo BoLo Keep Keys (Payload & (idx & Journal) & Index &
h & directory & parts & records & zones & keybuf & floor &
Dir & Views & Address & Floor & Buf & KeyEnd & Block & Cell & Buffer & KeyReg).
pose proof(proj1 Dir)as Old;unfold heap_ptr_at in Old;rewrite H in Old;injection Old as <-.
destruct Journal as(h & key & log & hdr & tab & Old & Sk & J & Capacity & Low & Before & End & Gap & Out & Read).
unfold heap_ptr_at in Old;rewrite H in Old;injection Old as <-.
destruct Payload as(Bs & PlLow & PlEnd & RLo & REnd & Rows & N).
pose proof Read as(Name & _ & _ & Head & TabEnd & _);rewrite Bs in Name;injection Name as <-.
assert(Names:forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by exact Keys.
Ltac key_eq K:=apply K;unfold decoder_catalog_globals;cbn[List.In];tauto.
destruct(catalog_window_index s t bs pl rows n bo arr hp top low H Top (proj1 Span) D B ltac:(lia) ltac:(lia) ltac:(lia)
Keep ltac:(key_eq Names) ltac:(key_eq Names) ltac:(key_eq Names) Index)as(NewIndex & Transport).
split.
- split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);exact Bs|].
split;[exact PlLow|split;[exact PlEnd|split;[exact RLo|split;[exact REnd|]]]].
split;unfold gas_cell;rewrite Keep;try assumption;rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- split;[|split;[exact NewIndex|]].
+ exists idx,top,key,log,bs,tab;split;[exact Top|].
repeat first [split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);assumption|]|split;[assumption|]].
split.
* destruct Out as(Bo & Width & (q & Ptr & Fit & Lim) & Fields);rewrite H in Ptr;injection Ptr as <-.
split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);exact Bo|split;[exact Width|split;[exists top;split;[exact Top|lia]|]]].
intros off v In;destruct(Fields off v In)as(Sz & Dom & Value).
assert(Small:off+8<=72)by(destruct In as[[= <- _]|[[= <- _]|[]]];lia).
split;[exact Sz|split;[now rewrite D|]];unfold gas_cell;rewrite Keep;[exact Value| |];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
* apply(enlarge_block_cap t hp top bs tab _);[|exact(proj1 Span)].
apply(block_table_fields_frame s t hp bs tab _ Read ltac:(key_eq Names) D B);intros a Lo Hi;apply Keep;lia.
+ exists top,directory,parts,records,zones,keybuf,floor;split.
* refine(catalog_directory_piece_frame s t hp top directory parts parts records zones Dir M D B Top (proj1 Span)(or_introl eq_refl) _ _).
-- key_eq Names.
-- intros base len Piece a A;destruct A.
pose proof(catalog_read_piece_floor s hp directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir))))) Address base len Piece)as Begin.
pose proof(directory_piece_bounds s hp directory parts records zones Dir base len Piece)as(_ & _ & Last).
apply Keep;lia.
* split;[exact(Transport parts records zones Views)|split;[exact Address|split;[lia|]]].
split;[rewrite Keys by(unfold decoder_catalog_globals;cbn[List.In];tauto);exact Buf|auto].
Qed.
End Qz1858.

Module Qz1859.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz1855 Qz2ab Qz250 Qz257 ProtectedGlobal Qz256 Qz17fa Qz1755 Qz9d9 Qzb0.
Import extra.
Import Qzfff Qz1488 Qz1856 Qza1 Qz1e Qz30f Qz505 Qza2 Qz15 Qz1006 Qz78e Qz489 Qz487 Qz10af.

Import Qz1857 Qz1000 Qz30a Qz306 Qz5d8 Qz633 Qz432 Qz483 Qz96.
Local Abbreviation body:=(function_body guestFn_lst_new).
Definition list_alloc_name f:=bool_decide(f=strlit "alloc") || bool_decide(f=strlit "trap_with").
Example list_catalog_checks:check_marks [] body=true /\writes_other_heap body=true /\
excludes_site mem_init_mark after_memory_init body=true /\
forallb(fun k=>forallb(Qz257.entry_ok k list_alloc_name)(functions guestAst) &&
keeps_key k list_alloc_name body)decoder_catalog_globals=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End Qz1859.

Module Qz185a.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qz1d1 Qz24e Qz1d0 Qza1 Qza0.
Open Scope N_scope.
Local Opaque evaluate.

(** Lexical scope can change the locals returned by the cut program. Its
    memory and globals are precisely those seen by the marked statement. *)
Theorem before_mark_frame {F} mark target (u:state 64 F) p s:
caller_path mark target u p s ->
exists t,evaluate(before_mark mark p,s)=(None,t) /\state_frame t=state_frame u.
Proof.
induction 1.
- rewrite(before_target _ _ H);exists u;rewrite evaluate_eqn;auto.
- destruct IHcaller_path as (t & Tail & Mem).
cbn [before_mark];rewrite H,evaluate_eqn;cbn [evaluate_body];rewrite H0.
destruct(bool_decide _) eqn:Sh;[unfold set_var,upd_locals in Tail;rewrite Tail;eexists;split;[reflexivity|exact Mem]|].
match type of Sh with bool_decide ?P=false=>assert(Q:bool_decide P=true) by (apply bool_decide_spec;congruence);congruence end.
- cbn [before_mark];rewrite H,evaluate_eqn;cbn [evaluate_body];rewrite fix_clock_evaluate,H0;exact IHcaller_path.
- destruct IHcaller_path as (t & Tail & Mem);destruct H0 as (vs & Args & Look & Cl).
cbn [before_mark];rewrite H,evaluate_eqn;cbn [evaluate_body];rewrite Args,Look.
destruct(clock s=?0) eqn:C;[apply N.eqb_eq in C;contradiction|];rewrite fix_clock_evaluate,H1.
destruct(_ && _)%bool eqn:Shapes.
+ lazymatch goal with |- context[evaluate(before_mark mark q,?st)]=>change(evaluate(before_mark mark q,st)=(None,t)) in Tail end;rewrite Tail;eexists;split;[reflexivity|exact Mem].
+ apply Bool.andb_false_iff in Shapes;destruct Shapes as [Bad|Bad];match type of Bad with bool_decide ?P=false=>assert(Q:bool_decide P=true) by (apply bool_decide_spec;congruence);congruence end.
Qed.
End Qz185a.

Module Qz185b.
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
Import Qzffd Qz7da Qz7d9 Qz7b1 Qz7b3.
Import Qz12c Qz950 Qz87a Qzffc Qz8e Qz339 Qz33b Qz25e.
Import alignment.
Import Qz248 Qzffe Qz1db Qzb2e Qz1d1 Qz2e3 Qz505 Qza1 Qz489 Qz78e Qz785 Qz30f Qz487 Qz256 Qz255.
Import Qz2ef Qz1e2 Qzfff Qz7d2 Qz7b4 Qz5d4 Qz5d8 Qz5d7 Qz5d6 Qz432 Qz7da.
Import Qz310 Qz33f Qz1001.
Import Qz1c6.
Import Qzc4 Qz2c0 Qz22 Qz343 Qzcb Qz1c.
Import Qz1005 Qz257 Qz10af.
Import Qz1004 Qz10ae Qz1002 Qz1000 Qz1859 Qz1755 Qz17fa Qz150d Qz1003 Qz9d Qz96 Qzb1 Qz34b Qz1d5.
Import Qz3bd Qz185a Qzdaa Qz8e0 Qz2fc Qz10b2 Qz1757 Qz250 Qz24e Qz1d4.
Definition stable_push:=match find_binding(strlit "rl")receipt_prefix with Some p=>p|None=>Skip end.


Definition receipt_before_stable:=before_mark stable_alloc_site receipt_prefix.
End Qz185b.

Module Qz185c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz1855 Qz2ab Qz250 Qz257 ProtectedGlobal Qz256 Qz17fa Qz1755 Qz9d9 Qzb0.
Import extra.
Import Qzfff Qz1488 Qz1856 Qza1 Qz1e Qz30f Qz505 Qza2 Qz15 Qz1006 Qz78e Qz489 Qz487 Qz10af.

Import Qz1857 Qz1000 Qz30a Qz306 Qz5d8 Qz633 Qz432 Qz483 Qz96.
Import Qz1858 Qz10ce Qz428 Qz45e Qz10d3 Qz10cf Qz10ba.
Local Abbreviation body:=(function_body guestFn_encode_receipt).
Definition encode_calls f:=existsb(fun k=>bool_decide(f=k))(map strlit[
"add_to_bloom";"alloc";"encode_logs";"heap_mark";"heap_release";"keccak256";
"keccak_absorb_block";"keccak_f1600";"logs_bloom";"logs_encoded_bound";"memcpy";"memzero";
"rlp_be_len";"rlp_encode_bytes";"rlp_encode_list_header";"rlp_encode_word";"rlp_finish_list";
"rlp_header_len";"rlp_list_header_len";"rlp_put_be";"rlp_write_header";"trap_with"]).
Example encoder_catalog_checks:check_marks [] body=true /\writes_other_heap body=true /\
excludes_site mem_init_mark after_memory_init body=true /\
forallb(fun k=>forallb(Qz257.entry_ok k encode_calls)(functions guestAst) &&
keeps_key k encode_calls body)decoder_catalog_globals=true.
Proof. vm_compute;repeat split;reflexivity. Qed.




Import Qzfff Qz489.
End Qz185c.

Module Qz185d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz1855 Qz2ab Qz250 Qz257 ProtectedGlobal Qz256 Qz17fa Qz1755 Qz9d9 Qzb0.
Import extra.
Import Qz1488 Qz1856 Qza1 Qz1e Qz30f Qz505 Qza2 Qz15 Qz1006 Qz78e Qz487 Qz10af.

Import Qz1857 Qz1000 Qz30a Qz306 Qz5d8 Qz633 Qz432 Qz483 Qz96.
Import Qz1858 Qz10ce Qz428 Qz45e Qz10d3 Qz10cf Qz10ba.

Import Qz185b Qz185c Qz10b0 Qz10be Qzfff Qz489 Qz1003 Qz1005.
Import Qz1d4 Qz785 Qz45d.
Local Abbreviation encoder:=(function_body guestFn_encode_receipt).
Definition receipt_part (after:bool):=if after then stable_push else receipt_before_stable.
Definition residual_stores:=map(fun ae=>Store(fst ae)(snd ae))remaining_receipt_stores.
End Qz185d.

Module Qz185e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz1855 Qz2ab Qz250 Qz257 ProtectedGlobal Qz256 Qz17fa Qz1755 Qz9d9 Qzb0.
Import extra.
Import Qzfff Qz1488 Qz1856 Qza1 Qz1e Qz30f Qz505 Qza2 Qz15 Qz1006 Qz78e Qz489 Qz487 Qz10af.

Import Qz1857 Qz1000 Qz30a Qz306 Qz5d8 Qz633 Qz432 Qz483 Qz96.
Import Qz1858 Qz10ce Qz428 Qz45e Qz10d3 Qz10cf Qz10ba.
Import Qz1757 Qz185c Qz1756 Qz1db Qz10be Qz34b Qz348 Qz250 Qz7b0 Qz2c1.
Import Qz185d.
Section Pipeline.
Context {F:Type}(start:state 64 F)(lower:N)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).




End Pipeline.
End Qz185e.

Module Qz185f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz1855 Qz2ab Qz250 Qz257 ProtectedGlobal Qz256 Qz17fa Qz1755 Qz9d9 Qzb0.
Import extra.
Import Qz1488 Qz1856 Qza1 Qz1e Qz30f Qz505 Qza2 Qz15 Qz1006 Qz78e Qz487 Qz10af.

Import Qz1857 Qz1000 Qz30a Qz306 Qz5d8 Qz633 Qz432 Qz483 Qz96.
Import Qz1858 Qz10ce Qz428 Qz45e Qz10d3 Qz10cf Qz10ba.

Import Qz185b Qz185c Qz10b0 Qz10be Qzfff Qz489 Qz1003 Qz1005.
Import Qz1d4 Qz785 Qz45d.
Local Abbreviation encoder:=(function_body guestFn_encode_receipt).
Import Qz185d Qz180e Qz157f Qz24e Qz10b0 Qz10af Qz185b Qz10ae.
Import Qz185e Qz10b3 Qz10b4 Qz10b1 Qz1000 Qz10ba Qz10b2.
Definition receipt_mutator_name f:=f=strlit "create_ether" \/f=strlit "lst_push" \/f=strlit "clear_account_preserving_balance".
Lemma receipt_mutator_returns {F}(s t:state 64 F) f args b ls rt r:
code s=guest_table ->receipt_mutator_name f ->Qz1d0.entry_call s f args b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(r,t) ->finish_or_error r ->exists v,r=Some(panSem.Return v).
Proof.
intros C Name Enter Run Flow.
destruct(decide(f=strlit "lst_push"))as[->|Other].
- assert(Fn:FLOOKUP guest_table(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(function_body guestFn_lst_push,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & _ & L & _);pose proof(mapped_body _ _ _ _ _ _ _ _ _ C Fn L)as ->.
exact(receipt_push_returns (set_locals ls(dec_clock s)) t r C Run Flow).
- destruct r as[[| | | |v|tag err|ev]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Flow;subst tag.
destruct checked_receipt_family as(Closed & Roots).
assert(In:List.In f receipt_helper_names)by(destruct Name as[->|[->| ->]];cbn[receipt_helper_names List.map List.In]in *;tauto).
pose proof(proj1(forallb_forall _ _) Roots f In)as Member.
pose proof(excluded_body _ _ Closed s f args b ls rt C Enter Member)as Good.
exfalso;exact(closed_exception_free _ _ Closed (b,set_locals ls(dec_clock s)) C Good err t Run).
Qed.
Section Writers.
Context {F:Type}(caller:state 64 F)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).






End Writers.
End Qz185f.

Module Qz1860.
Import Qzc4 Qz150d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15 Qz1d0 Qzf Qzd Qzb Qz1e Qz2ef Qz1e3 Qz45f Qz26 Qz459 Qz1dd Qz7ca Qz953 Qz30c Qz1e2 Qzcfb Qz208 Qzd37 Qzd35 Qz9ab Qz150d Qz1752 Qz1753 Qzd6a Qz12c Qz1a0 Qz9b Qza16 Qz248.
Open Scope N_scope.
Local Opaque guest_table guestAst.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Local Abbreviation request_body:=(function_body guestFn_process_general_purpose_requests).
Import Qz1855 Qz2ab Qz250 Qz257 ProtectedGlobal Qz256 Qz17fa Qz1755 Qz9d9 Qzb0.
Import extra.
Import Qz1488 Qz1856 Qza1 Qz1e Qz30f Qz505 Qza2 Qz15 Qz1006 Qz78e Qz487 Qz10af.

Import Qz1857 Qz1000 Qz30a Qz306 Qz5d8 Qz633 Qz432 Qz483 Qz96.
Import Qz1858 Qz10ce Qz428 Qz45e Qz10d3 Qz10cf Qz10ba.

Import Qz185b Qz185c Qz10b0 Qz10be Qzfff Qz489 Qz1003 Qz1005.
Import Qz1d4 Qz785 Qz45d.
Local Abbreviation encoder:=(function_body guestFn_encode_receipt).
Import Qz185d Qz180e Qz157f Qz24e Qz10b0 Qz10af Qz185b Qz10ae.
Import Qz185e Qz10b3 Qz10b4 Qz10b1 Qz1000 Qz10ba Qz10b2.
Import Qz17fe Qz10c4 Qz185f.


Definition vector_catalog_geometry {F}(s:state 64 F) l bs pl rows n bo arr cells:=
exists hp data count cap,heap_ptr_at s hp /\w2n hp<=w2n heap_limit /\16*cap<dimword 64 /\count<=cap /\
vector_words s l data count cap /\forall c,cells c ->
(forall off,List.In off [0;8;16] ->~catalog_read_word s hp bs pl rows n bo arr c(l+n2w off)%w) /\
(count<cap ->~catalog_read_word s hp bs pl rows n bo arr c(data+n2w count*n2w 8)%w).



Section Pipeline.
Context {F:Type}(caller:state 64 F)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).




End Pipeline.
End Qz1860.

Module Qz1861.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz14d4 Qz13fc Qz14fe Qz14fd Qz14ff Qz150a Qz150b Qz1459 Qzd71 Qzc9d Qzca8 Qz3ce Qz1d0 Qz1a0 Qz96 Qz45f Qz30c Qz7ca Qza0 Qz9d9 Qz9d Qz45e Qz1e Qz15 Qzf Qzd Qz1dd Qz2ef Qz7cd Qz9b Qzaf Qz957 Qz257 Qz84f Qzd39 Qz432 Qzd16 Qza07 Qzd0b.
Open Scope N_scope.

Import Qz819 Qzc4 Qz12c Qz150d Qz17f6 Qz17f7.

Import Qz17f8 Qz1d4 Qz1006 Qz1755 Qz17fa Qzfff Qz78e.

Import Qz17fc Qzd16 Qza07 Qzd6a.
Import Qz17fb Qzc42 Qza0c Qza12 Qz1457 Qz1448 Qzd78 Qzd7e Qz848 Qzc45 Qz84d Qz1509 Qz13fc.
Import Qz17fd Qzd7b Qz145a Qzf0f Qz14ff.
Import Qz17fe Qz180e.
Theorem catalog_gap_excludes_word {F}(s:state 64 F)hp bs pl rows n bo arr cell dst:
heap_ptr_at s hp ->prior_withdrawal_catalog s bo arr pl rows n bs cell ->
w2n pl+64<=w2n dst ->w2n bo+72<=w2n dst ->w2n bs+80<=w2n dst ->
w2n dst+8<=w2n arr+128 ->misses_block_instances s hp bs pl rows n bo arr dst ->
~catalog_read_word s hp bs pl rows n bo arr cell dst.
Proof.
intros Hp C Pl Bo Bs Upper Miss Read.
pose proof C as(_ & _ & Idx & _).
pose proof Idx as(h & log & buf & items & r & Old & _ & _ & _ & _ & _ & Rows & Group & _ & _ & Key & _ & Order & Ready & _).
unfold heap_ptr_at in Old;rewrite Hp in Old;injection Old as <-.
assert(PlFit:w2n pl+64<dimword 64)by(pose proof(w2n_lt dst);lia).
assert(BoFit:w2n bo+72<dimword 64)by(pose proof(w2n_lt dst);lia).
destruct Read as[off Off|off Off|a Inside|q b len a R Seg Inside Owner|dir parts records zones floor b len a Directory Views Address Floor Protected Piece Inside].
- destruct Off as[->| ->];rewrite frame_slot_offset in Pl by lia;lia.
- destruct Off as[->| ->];rewrite frame_slot_offset in Bo by lia;lia.
- unfold contained_word in Inside;lia.
- destruct Owner as[(j & k & its & Gr & Rw & In)|[Name|(tab & arrays & Slot & ->)]].
+ exact(Miss j k its Gr Rw q In b len Seg Inside).
+ assert(q=r)by(apply(reusable_address_unique s hp hp q r (fresh_instance_is_reusable s hp q R)
(fresh_instance_is_reusable s hp r Ready));rewrite Key in Name;now injection Name).
subst q;pose proof(instance_segment_after_header s hp r Ready b len Seg);unfold contained_word in Inside;lia.
+ destruct(row_binding_member s bs _ items account_index_table Rows ltac:(apply in_or_app;right;now left))
as(pre & peer & post & Formula & (Cell & Width & Stride)).
assert(Member:List.In peer items)by(rewrite Formula;apply in_or_app;right;now left).
assert(PE:instance_ready s hp peer)by exact(proj1(proj1 Group peer Member)).
assert(Addr:table_address peer=tab).
{ destruct Cell as(_ & A);change(gas_cell s bs 72=Word(table_address peer))in A;congruence. }
assert(E:address_table tab arrays=peer)by(apply(reusable_address_unique s hp hp _ _
(fresh_instance_is_reusable s hp _ R)(fresh_instance_is_reusable s hp peer PE));exact(eq_sym Addr)).
rewrite E in Seg;exact(Miss log buf items Group Rows peer Member b len Seg Inside).
- pose proof(catalog_read_piece_floor s hp dir parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Directory))))) Address b len Piece);unfold contained_word in Inside;lia.
Qed.

Import Qz1860 Qz10c4.
Lemma raw_receipt_vector_geometry {F}(s:state 64 F)hp bs pl rows n bo arr cells l data count cap:
heap_ptr_at s hp -> w2n hp<=w2n heap_limit ->16*cap<dimword 64 ->count<=cap ->
vector_words s l data count cap -> w2n bs+80<=w2n bo ->w2n bo+88<=w2n l ->
w2n l+24<=w2n data ->w2n data+8*cap<=w2n arr ->w2n arr+128<=w2n hp ->
(forall c,cells c ->prior_withdrawal_catalog s bo arr pl rows n bs c) ->
(forall dst,w2n bo+88<=w2n dst ->w2n dst+8<=w2n arr ->misses_block_instances s hp bs pl rows n bo arr dst) ->
vector_catalog_geometry s l bs pl rows n bo arr cells.
Proof.
intros Hp Limit Width Size Values Bs Lo Head End Fit Catalog Miss.
exists hp,data,count,cap;split;[exact Hp|split;[exact Limit|split;[exact Width|split;[exact Size|split;[exact Values|]]]]].
intros c C;pose proof(Catalog c C)as Cat.
pose proof Cat as((_ & _ & Pl & _) & _).
assert(A:forall dst,w2n bo+88<=w2n dst ->w2n dst+8<=w2n arr ->~catalog_read_word s hp bs pl rows n bo arr c dst).
{ intros dst D E;apply(catalog_gap_excludes_word s hp bs pl rows n bo arr c dst Hp Cat);try lia;auto. }
split.
- intros off In;apply A;destruct In as[<-|[<-|[<-|[]]]];rewrite frame_slot_offset by(pose proof(w2n_lt hp);lia);lia.
- intros Room;apply A;unfold word_add,word_mul;rewrite !w2n_n2w.
all:change(dimword 64)with 18446744073709551616 in *;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in *;
repeat rewrite N.mod_small by lia;lia.
Qed.
End Qz1861.

Module Qz1862.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15ac Qz150d Qzd71 Qzd5b Qz15 Qzcf9 Qzcf0 Qz1db Qzcfb Qz112f Qz9d1 Qz9d3 Qzd1a Qzd02 Qzd04 Qz9af Qz257 Qz1e Qz26 Qz1dd Qz1d0 Qzf Qzd Qz2ef Qza0 Qz1e3 Qzb Qz45f Qz7ca Qz45e Qza01 Qzd6c Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz114a Qz131b Qz183e Qz184e Qz30c Qz96 Qz17fa Qz1847.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1838 Qz1852 Qz180e Qz10dc Qzc93 Qzd39 Qzc44 Qzd73.
Definition receipt_catalog_seed {F}(start first:state 64 F)bs pl rows n bo arr:=
exists pub rcs count,reached Qz15.entry_call start receipt_alloc pub /\has_word pub(strlit "ntx")count /\
gas_cell first bo 32=Word rcs /\w2n bs+80<=w2n bo /\w2n bo+88<=w2n rcs /\w2n rcs+w2n count*16+16<=w2n arr /\
forall hp dst,w2n bo<=w2n dst ->misses_block_instances first hp bs pl rows n bo arr dst.
Theorem initialized_receipt_catalog_seed input ctxt s0 k sys lower b first bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start (function_body guestFn_process_unchecked_system_transaction) sys ->lower<=clock sys ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->reached Qz15.entry_call start beacon_call_site b ->
state_frame first=state_frame b ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->
receipt_catalog_seed start first bs pl rows n bo arr.
Proof.
intros D start Sys Cut U P At Frame C.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(beacon_receipt_request_order input ctxt s0 k sys lower D Sys Cut U P)
as(pub & b' & out & rcs & req & count & Pub & Count & B' & _ & Space & End & Fields).
assert(b'=b)by(exact(unique_beacon_call_state start b' b (proj1 M) B' At));subst b'.
pose proof C as((Bs & _ & _ & RL & RE & _) & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (Bo & _ & _ & F0) & _) & _).
destruct Fields as(Bo' & _ & _ & F1).
assert(Blookup:forall k,FLOOKUP(globals first)k=FLOOKUP(globals b)k)by(intro nm;exact(f_equal(fun x=>FLOOKUP(globals x)nm)Frame)).
rewrite Blookup,Bo' in Bo;injection Bo as <-.
assert(Ceq:forall off,gas_cell first out off=gas_cell b out off)by(intro off;exact(f_equal(fun x=>gas_cell x out off)Frame)).
destruct(F0 56 arr(or_introl eq_refl))as(_ & _ & Arr).
destruct(F1 56 req(or_introl eq_refl))as(_ & _ & Req).
rewrite Ceq,Req in Arr;injection Arr as <-.
destruct(F1 32 rcs(or_intror(or_introl eq_refl)))as(_ & _ & Rc).
destruct(first_beacon_table_groups input ctxt s0 k sys lower D Sys Cut U P)
as(b0 & f0 & header & out0 & a0 & p0 & rs & n0 & owner & B0 & _ & Fm & _ & J0 & W & KeyEnd & Order & Initial & _).
assert(b0=b)by(exact(unique_beacon_call_state start b0 b (proj1 M) B0 At));subst b0.
destruct W as(_ & Owner & _);rewrite Blookup,Owner in Bs;injection Bs as <-.
destruct J0 as(h0 & key0 & l0 & head & tab0 & _ & _ & _ & _ & _ & _ & _ & _ & (Name & _) & _).
change(FLOOKUP(globals(state_frame f0))(strlit "bo")=Some(ValWord out0))in Name;rewrite Fm in Name.
change(FLOOKUP(globals b)(strlit "bo")=Some(ValWord out0))in Name;rewrite Bo' in Name;injection Name as <-.
assert(I:initial_block_tables first owner)by(change(initial_block_tables(state_frame first)owner);rewrite Frame,<-Fm;exact Initial).
exists pub,rcs,count;split;[exact Pub|split;[exact Count|split;[now rewrite Ceq|]]].
pose proof(proj1(proj2 I))as BsEnd.
split;[lia|split;[exact Space|split;[exact End|]]];intros hp dst Low.
apply(initial_block_instances_end first hp owner pl rows n out req dst);[lia|exact I|lia].
Qed.
End Qz1862.

Module Qz1863.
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
Import Qz45f Qz12c Qzb Qzb0 Qzc4 Qz96 Qz9fb Qz45e Qz9fa.
Import Qza02 Qz9f9 Qz342 Qz9b0 Qz9f7 Qz34e Qz637 Qza15 Qz3b0 Qz9bd Qz459 Qz2ef Qz1e2 Qz1d4 Qza1.
Local Abbreviation sysbody:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz2c1 Qza16 Qzcad Qz351 Qzcaa.
Import Qzce6 Qzce7 Qzcaf.
Import Qzce8 Qzd35 Qzcf8 Qz2ef Qz9c Qz12c.
Import Qzd3a Qz2be Qzcf0 Qz848 Qzc4 Qz9b Qz1a0 Qz822.
Import Qz197.
Import Qzd3b Qzc93 Qzc92 Qz10dc.
Import Qz1850 Qz10ac Qzcf1 Qzd39 Qz96 Qz7ca Qz30c.
Import Qz10f5 Qz1852.
Lemma from_encoded_array {F}(pub sys:state 64 F)bo txs lim:
mapped pub ->output_fields pub bo lim [(24,txs)] ->reached receipt_alloc pub sysbody sys ->
exists t rcs req count,has_word pub(strlit "ntx")count /\reached receipt_alloc pub after_request_publish t /\
reached after_request_publish t sysbody sys /\lim<=w2n rcs /\w2n rcs+w2n(array_bytes count)<=w2n req /\
output_fields t bo(w2n req+128)[(56,req);(32,rcs);(24,txs)].
Proof.
intros M La Ar.
assert(Count:forall vs,extra.OPT_MMAP(eval pub)[count_bytes]=Some vs ->exists bytes,
(exists n,has_word pub(strlit "ntx")n /\bytes=array_bytes n) /\vs=[ValWord bytes]).
{ intros vs Args;destruct(count_bytes_read pub vs Args)as(n & Ntx & ->);exists(array_bytes n);eauto. }
destruct(output_allocation_pair (strlit "rcs")[count_bytes]32 _ pub sys bo _ [(24,txs)] _
M ltac:(lia)ltac:(intros j v [E|[]];apply(f_equal fst)in E;cbn in E;lia)La Count Ar)
as(b & rcs & bytes & B & Br & (n & Ntx & ->) & Space & Lb).
pose proof B as AB.
destruct(output_factory_pair BlockList (strlit "logs") _ 40 before_request_array b sys bo _ [(32,rcs);(24,txs)]
(path_mapped _ _ _ _ M AB)eq_refl ltac:(lia)ltac:(intros j v [E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)Lb Br)
as(c & _ & C & Cr & Lc & _).
pose proof(reached_trans _ _ _ _ _ _ AB C)as AC.
assert(Size:forall vs,extra.OPT_MMAP(eval c)req_args=Some vs ->exists bytes,bytes=n2w 128 /\vs=[ValWord bytes]).
{ intros vs E;change(Some[ValWord(n2w 128)]=Some vs)in E;injection E as <-;eauto. }
destruct(output_allocation_pair (strlit "reqs")req_args 56 after_request_publish c sys bo _ [(32,rcs);(24,txs)] _
(path_mapped _ _ _ _ M AC)ltac:(lia)ltac:(intros j v [E|[E|[]]];apply(f_equal fst)in E;cbn in E;lia)Lc Size Cr)
as(t & req & bytes & T & Rest & -> & End & Fields).
exists t,rcs,req,n;exact(conj Ntx(conj(reached_trans _ _ _ _ _ _ AC T)(conj Rest(conj Space(conj End Fields))))).
Qed.

Import Qzd3d Qzcf9 Qz114a.
Theorem initialized_encoded_descriptor_arrays input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start sysbody sys ->lower<=clock sys ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->
exists pub b bo txs rcs req count,reached Qz15.entry_call start receipt_alloc pub /\has_word pub(strlit "ntx")count /\
reached Qz15.entry_call start beacon_call_site b /\reached beacon_call_site b sysbody sys /\
w2n bo+88<=w2n txs /\w2n txs+w2n count*16+16<=w2n rcs /\w2n rcs+w2n count*16+16<=w2n req /\
output_fields b bo(w2n req+128)[(56,req);(32,rcs);(24,txs)].
Proof.
intros D start Sys Cut U P.
destruct(initialized_request_count_zero input ctxt s0 k sys lower D Sys Cut U P)
as(s & hdr & bo & hp & fp & sp & At & Path & Bo & Low & Room & Ptr & Ord & Tab & Zero).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
assert(F0:output_fields s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exists hp;exact(conj(proj1 Ptr)(conj Room(proj1(proj2 Ord))))|]]].
intros j x [E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(receipt_request_allocation_order s sys bo(path_mapped _ _ _ _ M At)F0 Path)
as(pub & t & rcs & req & count & Pub & Later & Count & T & Rest & Space & End & Fields).
pose proof(reached_trans _ _ _ _ _ _ At Pub)as Root.
assert(Tm:lower<=clock pub)by(pose proof(path_clock_bound _ _ _ _ Later);lia).
destruct(timed_transaction_array_publication start pub lower M (declaration_base _ _ _ D) U P Root Tm)
as(out & txs & c & top & C & G & Dom & Slot & Gap & Fit & H & Hi & Exact).
unfold has_word in C;rewrite Count in C;injection C as <-.
pose proof(initialized_timed_receipt_count_size input ctxt s0 k lower D U P pub count Root Tm Count)as Size.
assert(Bytes:w2n(array_bytes count)=w2n count*16+16).
{ unfold array_bytes,word_mul,word_add;rewrite !w2n_n2w.
change(dimword 64)with 18446744073709551616 in *;rewrite !N.mod_small by lia;lia. }
assert(L:output_fields pub out(w2n top)[(24,txs)]).
{ split;[exact G|split;[lia|split;[exists top;exact(conj H(conj (N.le_refl _) Hi))|]]].
intros j x [E|[]];injection E as <- <-;split;[lia|exact(conj Dom Slot)]. }
destruct(from_encoded_array pub sys out txs _ (path_mapped _ _ _ _ M Root)L Later)
as(y & rc & reqs & c & C & Y & Next & Rc & Req & Fields2).
unfold has_word in C;rewrite Count in C;injection C as <-;rewrite Bytes in Fit,Req.
pose proof(reached_trans _ _ _ _ _ _ Root Y)as Yroot.
destruct(request_fields_reach_builder y sys out (w2n reqs+128) [(56,reqs);(32,rc);(24,txs)] (path_mapped _ _ _ _ M Yroot)
ltac:(intros off v [E|[E|[E|[]]]];apply(f_equal fst)in E;cbn in E;lia) Fields2 Next)as(b & B & LaterB & Fb).
pose proof(reached_trans _ _ _ _ _ _ Yroot B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(bal_site_arenas start b lower M (declaration_base _ _ _ D) U P Full ltac:(pose proof(path_clock_bound _ _ _ _ LaterB);lia))as Arena.
rewrite bal_site_shape in LaterB.
destruct(reach_first _ _ _ _ LaterB)as[(Bad & _)|(phrase & cal & E & R)];[discriminate Bad|];inversion E;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) bal_call _ _ _ (proj1 Mb) eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(bal_call,_)=(None,_) |- _=>pose proof(returning_bal_fields _ _ out _ _ Mb Arena Fb H)as AfterFields end.
destruct(reach_first _ _ _ _ R)as[(Bad & _)|(q & next & Sk & EndPath)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(excluded_reach _ _ (proj1 header_excludes_system) panLang.Skip _ _ _ (child_code _ _ _ _ (proj1 Mb) E) eq_refl EndPath)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as <- end.
eexists pub,_,out,_,rc,reqs,count;split;[exact Root|split;[exact Count|split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|]]].
refine(conj EndPath(conj Gap(conj _ (conj _ AfterFields))));lia.
Qed.
End Qz1863.

Module Qz1864.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qz15ac Qz150d Qzd71 Qzd5b Qz15 Qzcf9 Qzcf0 Qz1db Qzcfb Qz112f Qz9d1 Qz9d3 Qzd1a Qzd02 Qzd04 Qz9af Qz257 Qz1e Qz26 Qz1dd Qz1d0 Qzf Qzd Qz2ef Qza0 Qz1e3 Qzb Qz45f Qz7ca Qz45e Qza01 Qzd6c Qz12c.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.

Import Qz114a Qz131b Qz183e Qz184e Qz30c Qz96 Qz17fa Qz1847.
Local Abbreviation body:=(function_body guestFn_process_unchecked_system_transaction).
Import Qz1838 Qz1852 Qz180e Qz10dc Qzc93 Qzd39 Qzc44 Qzd73.
Import Qz1854 Qz1861 Qz1860 Qz10c4 Qzd60 Qz150d Qz1862.
Import Qz1863 Qz1834.
Definition encoded_descriptor_seed {F}(start first:state 64 F)bo arr:=
exists pub count txs rcs,reached Qz15.entry_call start receipt_alloc pub /\has_word pub(strlit "ntx")count /\
output_fields first bo(w2n arr+128)[(56,arr);(32,rcs);(24,txs)] /\
w2n bo+88<=w2n txs /\w2n txs+w2n count*16+16<=w2n rcs /\w2n rcs+w2n count*16+16<=w2n arr.
Theorem first_encoded_descriptor_seed input ctxt s0 k sys lower b first bs pl rows n bo arr ws:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached Qz15.entry_call start body sys ->lower<=clock sys ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->reached Qz15.entry_call start beacon_call_site b ->
state_frame first=state_frame b ->prior_withdrawal_catalog first bo arr pl rows n bs ws ->
encoded_descriptor_seed start first bo arr.
Proof.
intros D start Sys Cut U P At Frame C.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(declaration_domain guestAst _ s0 D)]).
destruct(initialized_encoded_descriptor_arrays input ctxt s0 k sys lower D Sys Cut U P)
as(pub & b' & out & txs & rcs & req & cnt & Pub & Count & At' & _ & Space & Tx & Rc & Fields).
assert(b'=b)by(exact(unique_beacon_call_state start b' b (proj1 M) At' At));subst b'.
assert(F:output_fields first out(w2n req+128)[(56,req);(32,rcs);(24,txs)]).
{ change(output_fields(state_frame first) out(w2n req+128)[(56,req);(32,rcs);(24,txs)]);rewrite Frame;exact Fields. }
pose proof C as(_ & (idx & h & key & log & hdr & tab & _ & _ & _ & _ & _ & _ & _ & _ & (Bo & _ & _ & F0) & _) & _).
rewrite(proj1 F)in Bo;injection Bo as <-.
destruct(F0 56 arr(or_introl eq_refl))as(_ & _ & Arr).
destruct(proj2(proj2(proj2 F)) 56 req (or_introl eq_refl))as(_ & _ & Req).
rewrite Req in Arr;injection Arr as <-.
exists pub,cnt,txs,rcs;exact(conj Pub(conj Count(conj F(conj Space(conj Tx Rc))))).
Qed.
End Qz1864.

Module Qz1865.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz2e3 Qz33f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qzd14 Qz9ca Qzd7e Qz1459 Qz1448 Qz150d Qz9ab.
Definition block_receipt_rows {F}(s:state 64 F)bs bo arr:=
forall hp items,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->
(forall r,List.In r items ->instance_ready s hp r) ->receipt_separated_items bo arr items.

Theorem ordinary_fresh_table_partition {F}(start pre m:state 64 F) lower bs pl rows n bo arr c:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->lower<=clock pre ->
reached Qz15.entry_call start Qz9ab.fresh_tx_call pre ->
evaluate(Qz9ab.fresh_tx_call,pre)=(None,m) ->
prior_withdrawal_catalog pre bo arr pl rows n bs c ->
gas_cell m bo 24=gas_cell pre bo 24 /\
forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
forall h os fs,List.Forall2(represents_block_row m bs)(block_rows++[account_index_table])os ->
List.Forall2(represents_block_row m tx)tx_rows fs ->
instance_group m h(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr (BuilderKeyBuffer buf) tx)tx)(os++fs) ->
heap_ptr_at pre tx /\w2n arr+128<=w2n tx /\
List.Forall2(represents_block_row pre bs)(block_rows++[account_index_table])os /\
(forall r,List.In r os ->instance_ready pre tx r) /\
forall r,List.In r fs ->forall b bytes,instance_segments r b bytes ->w2n tx<=w2n b.
Proof.
intros M B U P Cut At Run ((Bs & PlLo & PlEnd & RowsMin & RowsEnd & _)&(idx & h0 & sk & l0 & hdr & tab & _ & _ & _ & _ & SkLo & LogLo & BoLo & ArrLo & _) & Ix & _).
destruct Ix as(hp & journal & buf0 & items & r & H & _ & _ & _ & BufLo & Hi & Bl & Gr & ND & Bounds & _).
destruct(fresh_call_block_frame start pre m lower M B At U P Cut Run)as(base & Ptr & T & Bg & Dom & Byte & Older).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
split.
- unfold gas_cell;apply Older;rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia.
- intros tx log buf G h os fs Ob Tr Group.
pose proof G as(h' & _ & _ & _ & _ & _ & BsEnd & _ & _ & Ts & _);rewrite T in Ts;injection Ts as <-.
pose proof(block_bindings_older pre m bs hp items ltac:(lia) BsEnd Dom Older Bl)as Bm.
assert(Gm:instance_group m hp (buffer_block_regions bs pl rows n journal bo arr buf0)items).
{ refine(group_data_frame pre m hp hp _ items Gr (N.le_refl _) Dom Byte _).
intros item base len a I Seg [Left Right];pose proof(proj1(proj1 Gr item I))as Ready.
destruct(instance_span pre hp item base len Ready Seg);pose proof(proj1 Ready);unfold sourceBase in *;apply Older;lia. }
assert(Same:items=os).
{ apply(bound_instance_list_unique m hp h bs _ items os Bm Ob);intros item I.
- exact(proj1(proj1 Gm item I)).
- exact(proj1(proj1 Group item (in_or_app _ _ _ (or_introl I)))). }
subst os;split;[exact H|split;[lia|split;[exact Bl|split;[exact(fun item I=>proj1(proj1 Gr item I))|]]]].
destruct(fresh_record_geometry start pre m M B At Run)as(base & stop & Low & Next & Name & Top & Al & Size & Tables).
rewrite T in Name;injection Name as <-.
destruct(record_instances m hp stop tx_rows (heap_next hp(n2w 72)) ltac:(lia) tx_row_compatible Tables)as(fresh & Bind & Ordered).
assert(Eq:fresh=fs).
{ apply(bound_instance_list_unique m stop h hp _ fresh fs Bind Tr);intros item I.
- destruct(ordered_instance_range m stop fresh _ item Ordered I)as(endp & _ & Max & Ready).
exact(instance_grow_floor m endp stop item Ready Max).
- exact(proj1(proj1 Group item (in_or_app _ _ _ (or_intror I)))). }
subst fs;intros item I b bytes Sg;destruct(ordered_instance_range m stop fresh _ item Ordered I)as(endp & Min & Max & Ready).
pose proof(proj1(instance_span m endp item b bytes Ready Sg));lia.
Qed.
Theorem ordinary_fresh_receipt_guards {F}(start pre m:state 64 F) lower bs pl rows n bo arr c:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->lower<=clock pre ->
reached Qz15.entry_call start Qz9ab.fresh_tx_call pre ->
evaluate(Qz9ab.fresh_tx_call,pre)=(None,m) ->
prior_withdrawal_catalog pre bo arr pl rows n bs c ->block_receipt_rows pre bs bo arr ->
gas_cell m bo 24=gas_cell pre bo 24 /\
forall tx log buf,active_block_transaction_tables m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
active_receipt_gap m bs pl rows n bo arr tx log(BuilderKeyBuffer buf).
Proof.
intros M B U P Cut At Run C Sep.
destruct(ordinary_fresh_table_partition start pre m lower bs pl rows n bo arr c M B U P Cut At Run C)as(Word & Partition).
split;[exact Word|]. intros tx log buf Group h os fs Bl Tr G.
destruct(Partition tx log buf Group h os fs Bl Tr G)as(Ptr & Bound & Bind & Ready & Fresh).
apply combine_receipt_gap;[exact(Sep tx os Bind Ready)|].
intros r I b bytes Sg;pose proof(Fresh r I b bytes Sg);unfold segment_apart,receipt_region_size;left.
destruct C as(_ & (idx & hp & key & l & block & tab & _ & _ & _ & _ & _ & _ & _ & Gap & _) & _);lia.
Qed.
End Qz1865.

Module Qz1866.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qz174d Qz1578 Qz155b Qz1559 Qz14ff Qz14d4 Qz1564 Qz1508 Qze78 Qzd2e Qzd22 Qz9f8 Qz45e Qz26 Qz7ca Qz1e Qz15 Qzf Qz1d0 Qz1dd Qz1e3 Qz1a0 Qzc42 Qzc45 Qzd7b Qz145a Qz84b Qzd78 Qz89e Qz848 Qzd79 Qz84d Qzd75 Qza12 Qz819 Qza01 Qzd77 Qzd7f Qz96 Qz12c Qz1bd Qza0 Qzb Qz9b Qz2ef Qz9cc Qz3c6.
Open Scope N_scope.
Local Opaque guestAst guest_table.


Import panLang.
Import Qz1813 Qz182c Qz182d Qz102e Qz1818 Qz1500 Qz7a5 Qz45f Qz182e Qz182f Qzdfc Qze0d Qz80b Qzd.
Import Qz30c Qz1830 Qza1.

Import Qz174e Qzbfc Qz1836 Qz1831 Qz1837 Qz1d1 Qz3d5 Qz157b Qzaf Qz13fc Qz156d Qzb0 ProtectedGlobal Qz258 Qz1e2 Qz1758 Qz50f.
Import Qz183b Qzbfe Qz1835 Qz16e3 Qzbfd Qz10b0 Qz183a Qz1839 Qzb5 Qz9c Qzc93 Qz180e Qz17f3 Qz2e3 Qz33f.
Local Abbreviation mark:=(binding_name "sender").
Import Qz183c Qz183d Qz1756 Qz1755 Qz1864 Qzd39 Qzd6a.
Import Qzd14 Qz9ca Qzd7e Qz1459 Qz1448 Qz150d Qz9ab.
Import Qz1865 Qz3ce Qz9d9.
Definition represented_rows {F}(s:state 64 F)bs (property:list table_instance->Prop):=
forall hp items,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])items ->
(forall r,List.In r items ->instance_ready s hp r) ->property items.

Theorem older_block_rows {F}(s t:state 64 F)bs pl rows n bo arr c hp (property:list table_instance->Prop):
prior_withdrawal_catalog s bo arr pl rows n bs c ->heap_ptr_at s hp ->
memaddrs t=memaddrs s ->be t=be s ->Qz9d9.older_words s t hp ->
represented_rows s bs property ->gas_cell t bo 24=gas_cell s bo 24 /\represented_rows t bs property.
Proof.
intros((_ & PlLo & PlEnd & _)&(idx & h0 & sk & l0 & hdr & tab & _ & _ & _ & _ & SkLo & LogLo & BoLo & ArrLo & _) & Ix & _)
H Dom Byte Older Sep.
destruct Ix as(h & journal & buf & items & r & Ptr & _ & _ & _ & BufLo & Hi & Bl & Gr & ND & Bounds & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
split.
- unfold gas_cell;apply Older;rewrite frame_slot_offset by(pose proof(w2n_lt arr);lia);lia.
- intros h' xs Bl' Ready.
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as Bs.
pose proof(block_bindings_older s t bs hp items ltac:(lia) ltac:(lia) Dom Older Bl)as Bm.
assert(Gm:instance_group t hp (buffer_block_regions bs pl rows n journal bo arr buf)items).
{ refine(group_data_frame s t hp hp _ items Gr (N.le_refl _) Dom Byte _).
intros item base len a I Seg [Left Right];pose proof(proj1(proj1 Gr item I))as R.
destruct(instance_span s hp item base len R Seg);pose proof(proj1 R);unfold sourceBase in *;apply Older;lia. }
assert(Eq:xs=items).
{ apply(bound_instance_list_unique t h' hp bs _ xs items Bl' Bm Ready).
intros item I;exact(proj1(proj1 Gm item I)). }
subst xs;exact(Sep hp items Bl (fun item I=>proj1(proj1 Gr item I))).
Qed.
Theorem older_receipt_rows {F}(s t:state 64 F)bs pl rows n bo arr c hp:
prior_withdrawal_catalog s bo arr pl rows n bs c ->heap_ptr_at s hp ->
memaddrs t=memaddrs s ->be t=be s ->Qz9d9.older_words s t hp ->
block_receipt_rows s bs bo arr ->gas_cell t bo 24=gas_cell s bo 24 /\block_receipt_rows t bs bo arr.
Proof. exact(older_block_rows s t bs pl rows n bo arr c hp (receipt_separated_items bo arr)). Qed.

Definition segments_below (limit:word 64)(items:list table_instance):=
forall r,List.In r items ->forall b bytes,instance_segments r b bytes ->w2n b+bytes<=w2n limit.
Theorem decoder_block_floor {F}(s t:state 64 F) bs pl rows n bo arr c hp:
prior_withdrawal_catalog s bo arr pl rows n bs c ->heap_ptr_at s hp ->
memaddrs t=memaddrs s ->be t=be s ->Qz9d9.older_words s t hp ->
represented_rows t bs (segments_below hp).
Proof.
intros Cat H D B Mem;refine(proj2(older_block_rows s t bs pl rows n bo arr c hp (segments_below hp) Cat H D B Mem _)).
Unshelve. intros top xs Bind Ready.
pose proof Cat as(_ & _ & (h & j & buf & items & tab & Ptr & _ & _ & _ & _ & _ & Bl & Gr & _) & _).
unfold heap_ptr_at in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(X:xs=items).
{ apply(bound_instance_list_unique s top hp bs _ xs items Bind Bl Ready).
intros r I;exact(proj1(proj1 Gr r I)). }
subst xs;intros r I base len Seg;exact(proj2(instance_span s hp r base len (proj1(proj1 Gr r I)) Seg)).
Qed.

Theorem decoder_receipt_rows {F}(start s t:state 64 F) lower bs pl rows n bo arr c rv:
mapped start ->base_addr start=n2w sourceBase ->unpaired_releases_from Qz15.entry_call start lower ->
saved_pair_words Qz15.entry_call start lower ->lower<=clock t ->
reached Qz15.entry_call start tx_decoder_body s ->evaluate(tx_decoder_body,s)=(Some(panSem.Return rv),t) ->
prior_withdrawal_catalog s bo arr pl rows n bs c ->block_receipt_rows s bs bo arr ->
gas_cell t bo 24=gas_cell s bo 24 /\block_receipt_rows t bs bo arr.
Proof.
intros M B U P Cut At Run C Sep.
pose proof C as((_ & PlLo & PlEnd & _)&_ &(h & log & buf & items & r & H & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _) & _).
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as Bound.
destruct(decoder_catalog_older start s t lower rv h M B U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia) At H ltac:(lia) Run)
as(top & Top & Grow & Limit & Older & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(older_receipt_rows s t bs pl rows n bo arr c h C H Dom Byte Older Sep).
Qed.
End Qz1866.

Module Qz1867.
Import Base Classical.
Import words.
Import panSem.
Import Qzd80 Qza12 Qzc42 Qz819 Qzc45 Qz1bd Qz848.
Open Scope N_scope.

Lemma warm_pair_from_coverage {F}(s:state 64 F)hp msg first ak (stop:word 64) aa_row ak_row:
table_address aa_row=first ->table_address ak_row=ak ->w2n first+88<=w2n ak ->
table_bytes aa_row=20 ->table_stride aa_row=24 ->table_bytes ak_row=52 ->table_stride ak_row=56 ->
leaf_table_slot s msg 152 first ->leaf_table_slot s msg 160 ak ->
instance_ready s hp aa_row ->instance_ready s hp ak_row ->
apart_from(fun b len=>b=ak /\len=w2n stop-w2n ak)aa_row ->
(forall b len,instance_segments ak_row b len ->w2n b+len<=w2n stop) ->
List.Forall2(represents_block_row s msg)message_access_rows [aa_row;ak_row] /\
instance_group s hp(fun _ _=>False)[aa_row;ak_row] /\
List.NoDup(map table_address[aa_row;ak_row]) /\
forall r,List.In r[aa_row;ak_row] ->w2n first<=w2n(table_address r).
Proof.
intros Addr KeyAddr Order Width Sz KeyWidth KeySz AaSlot AkSlot A K Apart End.
assert(Ne:table_address aa_row<>table_address ak_row)by(rewrite Addr,KeyAddr;intros ->;lia).
assert(Cross:apart_from(instance_segments ak_row)aa_row).
{ intros b len d size Seg D;pose proof(proj1(instance_span s hp ak_row b len K Seg))as Begin.
rewrite KeyAddr in Begin;pose proof(End b len Seg).
destruct(Apart ak (w2n stop-w2n ak)d size (conj eq_refl eq_refl) D);unfold segment_apart;lia. }
split.
- unfold message_access_rows;constructor;[unfold represents_block_row;rewrite Addr;auto|].
constructor;[unfold represents_block_row;rewrite KeyAddr;auto|constructor].
- split.
+ split.
* intros r [<-|[<-|[]]];split;try assumption;intros b len d size [].
* intros r q [<-|[<-|[]]] [<-|[<-|[]]] N;try congruence;[exact Cross|exact(apart_instances _ _ Cross)].
+ split.
* cbn[map];constructor;[cbn[List.In];intuition congruence|constructor;[cbn[List.In];tauto|constructor]].
* intros r [<-|[<-|[]]];rewrite ?Addr,?KeyAddr;lia.
Qed.
End Qz1867.

Module Qz1868.
Import Base Classical.
Import words alignment.
Import panSem.
Import Qza12 Qzc42 Qz819 Qzd75 Qzd7d Qzc45 Qzd76.
Open Scope N_scope.

(* The last address insertion may allocate arrays beyond the key table.
   The two warm tables need pairwise separation, without an ordering of their arrays. *)
Lemma join_warmed_groups {F}(s:state 64 F) fence first top owns old warm:
instance_group s fence owns old ->List.NoDup(map table_address old) ->
(forall b len,owns b len ->w2n b+len<=w2n fence) ->w2n fence<=w2n first ->w2n first<=w2n top ->
instance_group s top (fun _ _=>False) warm ->List.NoDup(map table_address warm) ->
(forall r,List.In r warm ->w2n first<=w2n(table_address r)) ->
instance_group s top (add_interval owns fence first)(old++warm) /\List.NoDup(map table_address(old++warm)).
Proof.
intros (Old & OldPairs) NoOld Range Before After (Warm & WarmPairs) NoWarm WarmFloor.
assert(End:forall r b len,List.In r old ->instance_segments r b len ->w2n b+len<=w2n fence)
by(intros r b len I Seg;exact(proj2(instance_span s fence r b len(proj1(Old r I))Seg))).
assert(Begin:forall r b len,List.In r warm ->instance_segments r b len ->w2n first<=w2n b)
by(intros r b len I Seg;pose proof(WarmFloor r I);pose proof(proj1(instance_span s top r b len(proj1(Warm r I))Seg));lia).
assert(Cross:forall r q,List.In r old ->List.In q warm ->apart_from(instance_segments r)q).
{ intros r q I J b len d size R Q;left;pose proof(End r b len I R);pose proof(Begin q d size J Q);lia. }
split.
- split.
+ intros r Member;apply in_app_or in Member as[O|W].
* split;[exact(instance_grow_floor s fence top r(proj1(Old r O)) ltac:(lia))|].
intros b len d size [Reg|[-> ->]] Seg;[exact(proj2(Old r O)b len d size Reg Seg)|right;exact(End r d size O Seg)].
* split;[exact(proj1(Warm r W))|].
intros b len d size R Seg;left;pose proof(Begin r d size W Seg);destruct R as[R|(-> & ->)];[specialize(Range b len R)|];lia.
+ intros r q R Q Ne;apply in_app_or in R as[R|R];apply in_app_or in Q as[Q|Q].
* exact(OldPairs r q R Q Ne).
* exact(apart_instances _ _ (Cross r q R Q)).
* exact(Cross q r Q R).
* exact(WarmPairs r q R Q Ne).
- rewrite map_app;apply NoDup_app;repeat split;try assumption.
intros addr L R;apply in_map_iff in L as(r & <- & I);apply in_map_iff in R as(q & Eq & J).
specialize(End r (table_address r) 88 I ltac:(left;split;reflexivity)).
pose proof(WarmFloor q J);rewrite Eq in *;lia.
Qed.
End Qz1868.

Module Qz1869.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Qz1868 Qzd7f Qz1839 Qz183a Qzd8c Qzd80 Qz819 Qza12 Qzd78 Qz89e Qzc45 Qzd77 Qzd7d Qzd79 Qz1a0 Qzc42 Qz1506 Qzdfc Qzd75 Qz96 Qz84d Qz9b Qz848.
Open Scope N_scope.

Definition cold_message_rows {F}(s:state 64 F)bs tx fence:=
exists old fresh,List.Forall2(represents_block_row s bs)(block_rows++[account_index_table])old /\
List.Forall2(represents_block_row s tx)tx_rows fresh /\
forall r,List.In r(old++fresh) ->instance_ready s fence r.

Theorem own_warmed_interval_with_rows {F}(e site:state 64 F)bs pl rows n bo arr tx log buf msg fence first top warm base:
let builder:=BuilderKeyBuffer buf in
active_block_transaction_tables e bs pl rows n bo arr tx log builder ->
(forall hp old fresh,
List.Forall2(represents_block_row e bs)(block_rows++[account_index_table])old ->
List.Forall2(represents_block_row e tx)tx_rows fresh ->
instance_group e hp(plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
receipt_separated_items base arr(old++fresh)) ->heap_ptr_at e fence ->
heap_ptr_at site top ->aligned 3 top ->w2n top<=w2n heap_limit ->
88<=w2n base ->w2n base<=w2n arr ->w2n arr+128<=w2n fence ->
w2n fence<=w2n msg ->w2n msg+176<=w2n first ->w2n first+88<=w2n top ->
memaddrs site=memaddrs e ->be site=be e ->
FLOOKUP(globals site)(strlit "bs")=FLOOKUP(globals e)(strlit "bs") ->
FLOOKUP(globals site)(strlit "ts")=FLOOKUP(globals e)(strlit "ts") ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory site x=memory e x) ->
List.Forall2(represents_block_row site msg)message_access_rows warm ->
instance_group site top(fun _ _=>False)warm ->List.NoDup(map table_address warm) ->
(forall r,List.In r warm ->w2n first<=w2n(table_address r)) ->
message_tables_owning site bs tx msg fence first
(with_receipt_region(message_table_regions bs pl rows n bo arr tx log builder fence first)base arr) /\ cold_message_rows site bs tx fence.
Proof.
intros builder (h & old & fresh & H & A & L & Before & End & B & T & Bl & Tr & ND & G & Bounds)
Gap Fence Top Al Hi Bo Arr Fits Msg Base Last Dom Byte BG TG Keep Bind Warm Unique Low.
pose proof(eq_trans(eq_sym H)Fence)as Eq;injection Eq as <-.
set(reg:=plus_tx_record(withdrawal_block_regions bs pl rows n log bo arr builder tx)tx)in *.
pose proof(Gap h old fresh Bl Tr G)as ReceiptGap.
assert(Cells:forall item b len a,List.In item(old++fresh) ->instance_segments item b len ->
contained_word b len a ->memory site a=memory e a).
{ intros item b len a In Seg [Lo Up];destruct(proj1 G item In)as(Ready & Apart).
destruct(instance_span e h item b len Ready Seg)as(Begin & Stop).
assert(Prefix:segment_apart(n2w 88)(w2n bs+80-88)b len)
by(apply Apart;[left;unfold withdrawal_block_regions;right;right;right;right;right;auto|exact Seg]).
unfold segment_apart in Prefix;change(w2n(n2w 88:word 64))with 88 in Prefix.
pose proof(proj1 Ready);unfold sourceBase in *;destruct Prefix;apply Keep;lia. }
destruct(table_groups_data_frame e site h h bs pl rows n bo arr tx log builder old fresh Bl Tr G (N.le_refl _)
ltac:(pose proof(w2n_lt h);lia) ltac:(pose proof(w2n_lt h);lia) Dom Byte
ltac:(split;[exact Dom|intros x [Lo Up];apply Keep;lia]) ltac:(split;[exact Dom|intros x [Lo Up];apply Keep;lia])
Cells)as(BlS & TrS & Old).
assert(Range:forall b len,with_receipt_region reg base arr b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros b len [I|(-> & ->)];[exact(Bounds b len I)|unfold receipt_region_size;lia]. }
destruct(join_warmed_groups site h first top (with_receipt_region reg base arr)(old++fresh) warm
(extend_receipt_group site h reg _ base arr Old ReceiptGap) ND (fun b len O=>proj2(proj2(Range b len O)))
ltac:(lia) ltac:(lia) Warm Unique Low)as(Full & Names).
split.
2:{ exists old,fresh;split;[exact BlS|split;[exact TrS|]].
intros r I;exact(proj1(proj1 Old r I)). }
exists top,old,fresh,warm;split;[exact Top|split;[exact Al|split;[exact Hi|split;[exact Before|split;[exact End|split;[exact Msg|split;[exact Base|split;[exact Last|]]]]]]]].
split;[rewrite BG;exact B|split;[rewrite TG;exact T|split;[exact BlS|split;[exact TrS|split;[exact Bind|split;[|split;[exact Names|]]]]]]].
- split;[|exact(proj2 Full)];intros item I;destruct(proj1 Full item I)as(R & Apart);split;[exact R|].
intros b len d size [[O|New]|Rec] Sg;apply(Apart b len d size);try exact Sg;unfold add_interval,with_receipt_region;tauto.
- intros b len [[O|(-> & ->)]|Rec];[pose proof(Bounds b len O)| |pose proof(Range b len (or_intror Rec))];try lia.
Qed.








Definition warmed_message_tables {F}(site:state 64 F)(msg fence first:word 64):=
exists top warm,heap_ptr_at site top /\aligned 3 top /\w2n top<=w2n heap_limit /\
w2n fence<=w2n msg /\w2n msg+176<=w2n first /\w2n first+88<=w2n top /\
List.Forall2(represents_block_row site msg)message_access_rows warm /\
instance_group site top(fun _ _=>False)warm /\List.NoDup(map table_address warm) /\
forall r,List.In r warm ->w2n first<=w2n(table_address r).
End Qz1869.

Module Qz186a.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import lemmas.
Import option.
Import asm.
Import list.
Import alist.
Import ffi.
Import Qzd80 Qzc42 Qz80b Qz2e9 Qz2c0 Qzd9 Qz17f3 Qz17fe Qz12c Qzd Qz257 Qzb Qz150d Qz197 Qz81f Qz248 Qz17f5 Qz1800 Qz17ff Qz1810 Qz180c Qz45e Qz96 Qz953 Qz128 Qz5d6 Qz5d4 Qz5d5 Qz30c Qza11 Qz5cd Qz428 Qz1bd Qz1d1 Qz1e Qzb0 Qz12a5 Qzc45 Qz7b4 Qz2ef Qz8a Qz81c Qz5ce Qz157b Qz22 Qzb1 Qz1d0 Qz847 Qz818 Qz1db Qz1e3 Qzf Qzc0 Qz81b Qz819 Qza12 Qz7d2 Qz1a0 Qza0c Qz5bd Qz1e2 Qz1755 Qzc7 Qz5cc Qz1867 Qz1869 Qz1d9 Qz12ce Qz9b.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

(* Insertions into a table whose storage lies apart from one owned segment [lo,tab) below it. *)
Definition table_state {F}(s:state 64 F)(lo tab:word 64)size stride:=
exists hp a,heap_ptr_at s hp /\aligned 3 hp=true /\w2n hp<=w2n heap_limit /\table_contents s hp tab size stride a /\
table_outside_segment lo(w2n tab-w2n lo)tab(array_keys a)(array_nodes a)(array_order a)(array_capacity a)stride.
Definition below_owns(lo tab:word 64)(b:word 64)(len:N):=b=lo /\len=w2n tab-w2n lo.
Definition setter_family:=Eval vm_compute in fwd_iter 30(map strlit ["trap_with";"htab_set"]).
Definition setter_member f:=memb f setter_family.
Example setter_keys:writer_keys_ok setter_member decoder_catalog_globals(function_body guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma owned_to_state {F}(s:state 64 F)heap lo tab size stride:
owned_heap_table s heap tab size stride(separated_segments(below_owns lo tab)tab stride) ->heap_ptr_at s heap ->aligned 3 heap=true ->
w2n heap<=w2n heap_limit ->table_state s lo tab size stride.
Proof.
intros(ks & ns & ord & half & pos & next & Sep & Ready & Next & Two & Half & Ak & An & Ao & End)H Al Lim.
exists heap,{|array_keys:=ks;array_nodes:=ns;array_order:=ord;array_half:=half|}.
split;[exact H|split;[exact Al|split;[exact Lim|split]]].
- unfold table_contents;cbn[array_keys array_nodes array_order array_half array_capacity];unfold array_capacity;cbn[array_half].
split;[exact Half|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|right;exists pos,next;split;[exact Ready|split;[exact Next|exact Two]]]]]]].
- exact(Sep lo _ (conj eq_refl eq_refl)).
Qed.

Section Insert.
Context {F:Type}(u t:state 64 F)(x:varname)(key:exp 64)(lo tab kv:word 64)(size stride lanes:N).
Hypothesis Mu:mapped u.
Hypothesis Run:evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],u)=(None,t).
Hypothesis Lx:FLOOKUP(locals u)x=Some(ValWord tab).
Hypothesis Ek:eval u key=Some(ValWord kv).
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Width:table_key_width size.
Hypothesis Str:stride=8*lanes.
Hypothesis Str8:8<=stride.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Fit:w2n kv+size<=dimword 64.
Hypothesis Cover:forall a,query_words kv size a ->contained_word lo(w2n tab-w2n lo)a.
Hypothesis State:table_state u lo tab size stride.

Theorem table_insert_step:
table_state t lo tab size stride /\
(forall a,contained_word lo(w2n tab-w2n lo)a ->memory t a=memory u a) /\
(exists hu ht,heap_ptr_at u hu /\heap_ptr_at t ht /\w2n hu<=w2n ht) /\
locals t=locals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u /\
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
Proof.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & p & ls & rt & v & z & Args & L & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx,Ek in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))
by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(e:=en)in Body end.
assert(Me:mapped e)by exact Mu.
assert(Ht:has_word e(strlit "t")tab)by(unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hk:has_word e(strlit "key")kv)by(unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hv:has_word e(strlit "value")(n2w 1))by(unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & Shd & Byte & _).
assert(Keys:forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals z)k=FLOOKUP(globals u)k).
{ intros k In;pose proof setter_keys as Ok;unfold writer_keys_ok in Ok;rewrite List.forallb_forall in Ok;specialize(Ok k In);
apply Bool.andb_true_iff in Ok as(Cl & Sf).
exact(run_keeps_key _ _ Cl(function_body guestFn_htab_set,e)(proj1 Mu)Sf _ _ Body). }
destruct State as(hp & a & H & Al & Lim & Contents & Out).
pose proof(table_contents_segments u hp tab size stride a Contents Base Str8)as Segs.
assert(Hend:w2n tab<=w2n hp)by(pose proof(Segs tab 88 ltac:(left;split;reflexivity));lia).
assert(Owns:forall b len,below_owns lo tab b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp)
by(intros b len(-> & ->);lia).
assert(Sep:forall ks ns ord cap,table_outside_segment lo(w2n tab-w2n lo)tab ks ns ord cap stride ->
separated_segments(below_owns lo tab)tab stride ks ns ord cap)by(intros ks ns ord cap O b len(-> & ->);exact O).
assert(He:heap_ptr_at e hp)by exact H.
destruct Contents as(Half & Ak & An & Ao & End & [(Lay & Head & Empty)|(pos & next & Ready & Next & Two)]).
- destruct(first_owned_table_insert e z tab hp size stride(below_owns lo tab)kv(n2w 1)v
ltac:(exists(array_keys a),(array_nodes a),(array_order a),(array_half a);
split;[exact Lay|split;[exact Head|split;[exact Empty|split;[exact Half|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|exact(Sep _ _ _ _ Out)]]]]]]]])
Owns He Lim Me Ht Hk Hv Body)as(Hz & Own & Kept).
split;[exact(owned_to_state z hp lo tab size stride Own Hz Al Lim)|split;[intros c Cc;exact(Kept lo _ c(conj eq_refl eq_refl)Cc)|]].
split;[exists hp,hp;split;[exact H|split;[exact Hz|lia]]|split;[reflexivity|split;[exact Dom|split;[exact Byte|split;[exact(evaluate_code_invariant _ _ _ _ Body)|exact Keys]]]]].
- destruct(insert_around_segments e z tab hp kv(n2w 1)v size stride lanes(below_owns lo tab)
ltac:(exists(array_keys a),(array_nodes a),(array_order a),(array_half a),pos,next;
split;[exact(Sep _ _ _ _ Out)|split;[exact Ready|split;[exact Next|split;[exact Two|split;[exact Half|split;[exact Ak|split;[exact An|split;[exact Ao|exact End]]]]]]]])
Owns ltac:(intros c Q;exists lo,(w2n tab-w2n lo);split;[split;reflexivity|exact(Cover c Q)])
Fit He Al Lim Base Width Str Me Ht Hk Hv Body)as((stop & Hz & Alz & Span & Own) & Kept).
split;[exact(owned_to_state z stop lo tab size stride Own Hz Alz(proj2 Span))|split;[intros c Cc;exact(Kept lo _ c(conj eq_refl eq_refl)Cc)|]].
split;[exists hp,stop;split;[exact H|split;[exact Hz|exact(proj1 Span)]]|split;[reflexivity|split;[exact Dom|split;[exact Byte|split;[exact(evaluate_code_invariant _ _ _ _ Body)|exact Keys]]]]].
Qed.
End Insert.

(* A freshly created table: its arrays lie at or above tab, hence apart from [lo,tab). *)
Lemma created_state {F}(s:state 64 F)lo tab stop size stride:created_table s tab stop size stride ->w2n lo+24<=w2n tab ->
table_state s lo tab size stride.
Proof.
intros(H & Al & (Lo & Hi) & ks & ns & ord & half & Lay & Head & Empty & Half & Ak & An & Ao & End & _)Gap.
pose proof Lay as((R1 & R2 & R3) & K1 & K2 & _).
exists stop,{|array_keys:=ks;array_nodes:=ns;array_order:=ord;array_half:=half|}.
split;[exact H|split;[exact Al|split;[exact Hi|split]]].
- unfold table_contents;cbn[array_keys array_nodes array_order array_half];unfold array_capacity;cbn[array_half].
split;[exact Half|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|left;split;[exact Lay|split;[exact Head|exact Empty]]]]]]].
- unfold table_outside_segment,segment_apart;cbn[array_keys array_nodes array_order];lia.
Qed.

(* The precompile warming loop over table_state: 18 insertions of precompile_addrs + i*20. *)
Definition warm_effect {F}(lo tab:word 64)(s t:state 64 F):=
(forall a,contained_word lo(w2n tab-w2n lo)a ->memory t a=memory s a) /\
(exists hs ht,heap_ptr_at s hs /\heap_ptr_at t ht /\w2n hs<=w2n ht) /\
memaddrs t=memaddrs s /\be t=be s /\code t=code s /\
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Lemma warm_effect_trans {F}lo tab(s u t:state 64 F):warm_effect lo tab s u ->warm_effect lo tab u t ->warm_effect lo tab s t.
Proof.
intros(M1 & (h1 & h2 & A1 & B1 & C1) & D1 & E1 & G1 & K1)(M2 & (h3 & h4 & A2 & B2 & C2) & D2 & E2 & G2 & K2).
split;[intros a I;rewrite(M2 a I);exact(M1 a I)|split;[|split;[congruence|split;[congruence|split;[congruence|intros k In;rewrite(K2 k In);exact(K1 k In)]]]]].
unfold heap_ptr_at in *;rewrite B1 in A2;injection A2 as <-;exists h1,h4;split;[exact A1|split;[exact B2|lia]].
Qed.

Section Precompiles.
Context {F:Type}(lo tab base:word 64).
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Cover:forall j a,j<18 ->query_words(base+n2w(j*20))%w 20 a ->contained_word lo(w2n tab-w2n lo)a.
Hypothesis Room:w2n base+360<=w2n tab.





End Precompiles.

(* A generic warming loop: while g { htab_set(x, K, 1); i = i + 1 } over table_state. *)
Definition warm_body(x i:varname)(key:exp 64):prog 64:=
Seq(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)])(Assign Local i(increment i(n2w 1))).
Section WarmLoop.
Context {F:Type}(x i:varname)(key g:exp 64)(lo tab:word 64)(size stride lanes bound:N)(s0:state 64 F).
Hypothesis Xi:x<>i.
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Width:table_key_width size.
Hypothesis Str:stride=8*lanes.
Hypothesis Str8:8<=stride.
Hypothesis Lo88:88<=w2n lo.
Hypothesis Gap:w2n lo+24<=w2n tab.
Hypothesis Bytes:ordinary_with_bytes(warm_body x i key)=true.
Hypothesis Bound:bound<dimword 64.
(* the counter is the only local the loop changes, and the owned segment stays as at s0 *)
Definition warm_frame(s:state 64 F):=
(forall y,y<>i ->FLOOKUP(locals s)y=FLOOKUP(locals s0)y) /\
(forall a,contained_word lo(w2n tab-w2n lo)a ->memory s a=memory s0 a) /\memaddrs s=memaddrs s0 /\
FLOOKUP(globals s)precompile_global=FLOOKUP(globals s0)precompile_global.
Hypothesis Guard:forall(s:state 64 F)j w,warm_frame s ->has_word s i(n2w j) ->j<=bound ->eval s g=Some(ValWord w) ->w<>n2w 0 ->j<bound.
Hypothesis Key:forall(s:state 64 F)j,warm_frame s ->has_word s i(n2w j) ->j<bound ->
exists kv,eval s key=Some(ValWord kv) /\w2n kv+size<=dimword 64 /\
forall a,query_words kv size a ->contained_word lo(w2n tab-w2n lo)a.






End WarmLoop.

Import alignment.
(* Query words of a key inside an aligned segment [lo,tab). *)
Lemma query_in_segment(lo tab kv:word 64)size:aligned 3 lo=true ->aligned 3 tab=true ->w2n lo<=w2n kv ->w2n kv+size<=w2n tab ->
forall a,query_words kv size a ->contained_word lo(w2n tab-w2n lo)a.
Proof.
intros Al At L R a(j & J & ->);unfold contained_word.
rewrite(query_cell_address kv size j)by(pose proof(w2n_lt tab);lia).
apply aligned_w2n in Al,At;change(N.pow 2 3)with 8 in Al,At.
pose proof(N.div_mod(w2n lo)8 ltac:(lia))as Dl;pose proof(N.div_mod(w2n tab)8 ltac:(lia))as Dt.
pose proof(N.div_mod(w2n kv+j)8 ltac:(lia))as Dk;pose proof(N.mod_lt(w2n kv+j)8 ltac:(lia))as Mk.
rewrite Al in Dl;rewrite At in Dt;lia.
Qed.

Local Abbreviation full:=(transaction_after_fresh false).
Definition sender_insert:prog 64:=panLang.Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "aa");Var Local(strlit "sender");panLang.Const(n2w 1)].
Definition address_key:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "al_addrs");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 8)]]).
Definition address_guard:exp 64:=Cmp Less(Var Local(strlit "i"))(Op asm.Add[Var Local(strlit "nal");panLang.Const(n2w 1)]).
Definition address_loop:=While address_guard(warm_body(strlit "aa")(strlit "i")address_key).
Definition reset_index:prog 64:=Assign Local(strlit "i")(panLang.Const(n2w 0)).
Definition ak_node:=Eval vm_compute in match aa_cont with
Seq _(Seq _(Seq _(Seq _(Seq _(Seq _(Seq _(Seq _ r)))))))=>r|_=>panLang.Skip end.
Example aa_cont_shape:aa_cont=Seq panLang.Skip(Seq sender_insert(Seq panLang.Skip(Seq reset_index(Seq warm_loop(Seq reset_index
(Seq address_loop(Seq panLang.Skip ak_node))))))).
Proof. vm_compute;reflexivity. Qed.

Lemma path_seq {F}mk target(u:state 64 F)a b s:caller_path mk target u(Seq a b)s ->mk(Seq a b)=false ->
exists mid,evaluate(a,s)=(None,mid) /\caller_path mk target u b mid.
Proof. intros P Mk;inversion P;subst;[congruence|eauto]. Qed.
Lemma path_seq_r {F}root(st0:state 64 F)mk target(u:state 64 F)a b s:reached root st0(Seq a b)s ->caller_path mk target u(Seq a b)s ->mk(Seq a b)=false ->
exists mid,evaluate(a,s)=(None,mid) /\caller_path mk target u b mid /\reached root st0 b mid.
Proof.
intros Q P Mk;destruct(path_seq mk target u a b s P Mk)as(mid & E & R).
exists mid;split;[exact E|split;[exact R|exact(reached_child _ _ _ _ _ _ Q(seq_right_run _ _ _ _ E))]].
Qed.

(* The level-2 walk: from the state after the aa constructor to the ak binding. *)
Section Level2.
Context {F:Type}(m:state 64 F)(h0:word 64)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis H0:heap_ptr_at m h0.
Hypothesis Im:transaction_request_invariant bo arr pl rows n bs cells m.
Hypothesis Sponge:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n sponge_frontier<=w2n a.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
Local Abbreviation lo:=sponge_frontier.
Variables (tab:word 64).
Hypothesis Tlo:w2n h0<=w2n tab.



End Level2.

Lemma small_lt_warm i j:i<9223372036854775808 ->j<9223372036854775808 ->word_lt(n2w i:word 64)(n2w j)=(i<?j).
Proof.
intros A B;rewrite word_lt_Zs;unfold Zs;change(INT_MIN 64)with 9223372036854775808;rewrite !w2n_n2w,!N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 i);[lia|];destruct(N.leb_spec 9223372036854775808 j);[lia|].
destruct(N.ltb_spec i j);[apply Z.ltb_lt|apply Z.ltb_ge];lia.
Qed.
Example warm_loop_body:warm_loop=While warm_guard(warm_body(strlit "aa")(strlit "i")precompile_key).
Proof. vm_compute;reflexivity. Qed.
Example warm_bodies_bytes:ordinary_with_bytes(warm_body(strlit "aa")(strlit "i")precompile_key)=true /\
ordinary_with_bytes(warm_body(strlit "aa")(strlit "i")address_key)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma skip_run {F}(s t:state 64 F):evaluate(panLang.Skip,s)=(None,t) ->t=s.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];intros E;injection E as <-;reflexivity. Qed.



(* the catalog block bs..bs+80 lies above sponge_frontier and below h0 *)
Lemma frontier_gap {F}(m:state 64 F)h0 bo arr pl rows n bs cells:
heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->transaction_request_invariant bo arr pl rows n bs cells m ->(exists c,cells c) ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n sponge_frontier<=w2n a) ->
w2n sponge_frontier+80<=w2n h0.
Proof.
intros H0 Lh Im(c0 & C0)Sp.
assert(R0:catalog_read_word m h0 bs pl rows n bo arr c0 bs)by(apply read_block;unfold contained_word;lia).
pose proof(Sp c0 _ C0 R0)as L0;pose proof(frozen_below bo arr pl rows n bs cells m h0 Im H0 c0 _ C0 R0)as B0.
pose proof(w2n_lt h0)as Th.
change(w2n heap_limit)with 2952790016 in Lh.
assert(W:w2n(n2w(w2n bs+72):word 64)=w2n bs+72)by(rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(R1:catalog_read_word m h0 bs pl rows n bo arr c0(n2w(w2n bs+72)))by(apply read_block;unfold contained_word;rewrite W;lia).
pose proof(frozen_below bo arr pl rows n bs cells m h0 Im H0 c0 _ C0 R1)as B1;rewrite W in B1;lia.
Qed.

Lemma eval_cmp_less {F}(s:state 64 F)e1 e2 a b:eval s e1=Some(ValWord a) ->eval s e2=Some(ValWord b) ->
eval s(Cmp Less e1 e2)=Some(ValWord(if word_lt a b then n2w 1 else n2w 0)).
Proof. intros A B;cbn[eval];rewrite A,B;reflexivity. Qed.
(* frozen kept by a warming step over any segment [lo',tab') that contains the protected catalog words *)
Lemma frozen_warm_gen {F}(m:state 64 F)h0 bo arr pl rows n bs cells lo' tab'(u t:state 64 F):
heap_ptr_at m h0 ->transaction_request_invariant bo arr pl rows n bs cells m ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n lo'<=w2n a) ->w2n h0<=w2n tab' ->
frozen bo arr pl rows n bs cells m h0 u ->mapped u ->be u=be m ->warm_effect lo' tab' u t ->mapped t ->
(exists ht,heap_ptr_at t ht /\w2n ht<=w2n heap_limit) ->frozen bo arr pl rows n bs cells m h0 t.
Proof.
intros H0 Im Sp Tlo Pu Mu Bu(Keep & (hu & ht & Hu & Ht & Le) & Dom & Byte & Code & Keys)Mt(ht' & Ht' & Lim).
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
pose proof Cu as(_ & _ & (hu' & Hu' & Lo' & _) & _).
unfold heap_ptr_at in Hu,Hu',Ht,Ht';rewrite Hu in Hu';injection Hu' as <-;rewrite Ht in Ht';injection Ht' as <-.
apply frozen_of_core;apply(frozen_step_reads m h0 bo arr pl rows n bs cells u t Cu Mt ltac:(rewrite Byte;exact Bu)).
- exists ht;split;[exact Ht|lia].
- intros c(cc & Hc & Rd);apply Keep;unfold contained_word.
pose proof(Sp cc c Hc Rd);pose proof(frozen_below bo arr pl rows n bs cells m h0 Im H0 cc c Hc Rd);lia.
- exact Keys.
Qed.
Lemma aligned_88:aligned 3(n2w 88:word 64)=true.
Proof. vm_compute;reflexivity. Qed.

Local Abbreviation lo:=(n2w 88:word 64).
(* LEVEL2 walk: sender insert, precompile loop, address loop, up to the ak binding. *)



(* The ak binding and its continuation up to the empty allocation. *)
Definition ak_cont:=match ak_node with DecCall _ _ _ _ c=>c|_=>panLang.Skip end.
Definition key_entry:exp 64:=Op asm.Add[Var Local(strlit "al_keys");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 52)]].
Definition key_guard:exp 64:=Cmp Less(Var Local(strlit "i"))(Var Local(strlit "nkeys")).
Definition key_loop:=While key_guard(warm_body(strlit "ak")(strlit "i")key_entry).
Definition empty_node:=Eval vm_compute in match ak_cont with Seq _(Seq _(Seq _ r))=>r|_=>panLang.Skip end.
Example ak_node_shape:ak_node=DecCall(strlit "ak")One(strlit "htab_new")(constructor_operands 52 8)ak_cont.
Proof. vm_compute;reflexivity. Qed.
Example ak_cont_shape:ak_cont=Seq reset_index(Seq key_loop(Seq panLang.Skip empty_node)).
Proof. vm_compute;reflexivity. Qed.
Example key_body_bytes:ordinary_with_bytes(warm_body(strlit "ak")(strlit "i")key_entry)=true.
Proof. vm_compute;reflexivity. Qed.

(* A table state whose storage ends below a fixed address B. *)
Definition table_state_in {F}(s:state 64 F)(lo tab:word 64)size stride(B:word 64):=
exists hp a,heap_ptr_at s hp /\aligned 3 hp=true /\w2n hp<=w2n heap_limit /\table_contents s hp tab size stride a /\
table_outside_segment lo(w2n tab-w2n lo)tab(array_keys a)(array_nodes a)(array_order a)(array_capacity a)stride /\
forall b len,array_segments tab stride a b len ->w2n b+len<=w2n B.
Lemma state_in_of {F}(s:state 64 F)lo tab size stride B:table_state s lo tab size stride ->sourceBase<=w2n tab ->8<=stride ->
heap_ptr_at s B ->table_state_in s lo tab size stride B.
Proof.
intros(hp & a & H & Al & Lim & Ct & Out)Base Str Hb.
unfold heap_ptr_at in H,Hb;rewrite H in Hb;injection Hb as <-.
exists hp,a;split;[exact H|split;[exact Al|split;[exact Lim|split;[exact Ct|split;[exact Out|]]]]].
intros b len S;exact(proj2(proj2(table_contents_segments s hp tab size stride a Ct Base Str b len S))).
Qed.


Lemma state_in_frame {F}(s t:state 64 F)lo tab size stride lanes B:table_state_in s lo tab size stride B ->
sourceBase<=w2n tab ->8<=stride ->table_key_width size ->stride=8*lanes ->memaddrs t=memaddrs s ->be t=be s ->
(forall hs,heap_ptr_at s hs ->exists ht,heap_ptr_at t ht /\aligned 3 ht=true /\w2n hs<=w2n ht<=w2n heap_limit) ->
(forall c,88<=w2n c ->w2n c+8<=w2n B ->memory t c=memory s c) ->table_state_in t lo tab size stride B.
Proof.
intros(hp & a & H & Al & Lim & Ct & Out & End)Base Str W Ln Dom Byte Heap Keep.
destruct(Heap hp H)as(ht & Ht & Alt & Lo & Hi).
exists ht,a;split;[exact Ht|split;[exact Alt|split;[exact Hi|split;[|split;[exact Out|exact End]]]]].
apply(table_contents_frame s t hp ht tab size stride lanes a Ct Lo W Ln Dom Byte).
intros b n c S(C1 & C2);pose proof(table_contents_segments s hp tab size stride a Ct Base Str b n S)as(B88 & _ & _).
pose proof(End b n S);apply Keep;lia.
Qed.

(* LEVEL3, first part: the ak constructor and the key loop, up to the empty allocation. *)






(* An insertion with an arbitrary family of owned segments apart from the table storage. *)
Section InsertOwns.
Context {F:Type}(u t:state 64 F)(x:varname)(key:exp 64)(tab kv:word 64)(size stride lanes:N)(owns:word 64->N->Prop).
Hypothesis Mu:mapped u.
Hypothesis Run:evaluate(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local x;key;panLang.Const(n2w 1)],u)=(None,t).
Hypothesis Lx:FLOOKUP(locals u)x=Some(ValWord tab).
Hypothesis Ek:eval u key=Some(ValWord kv).
Hypothesis Base:sourceBase<=w2n tab.
Hypothesis Width:table_key_width size.
Hypothesis Str:stride=8*lanes.
Hypothesis Str8:8<=stride.
Hypothesis Fit:w2n kv+size<=dimword 64.
Hypothesis State:exists hp a,heap_ptr_at u hp /\aligned 3 hp=true /\w2n hp<=w2n heap_limit /\table_contents u hp tab size stride a /\
forall b len,owns b len ->table_outside_segment b len tab(array_keys a)(array_nodes a)(array_order a)(array_capacity a)stride /\
88<=w2n b /\24<=len /\w2n b+len<=w2n hp.
Hypothesis Cover:forall a,query_words kv size a ->exists b len,owns b len /\contained_word b len a.

Theorem table_insert_owns_contents:
(exists stop new,heap_ptr_at t stop /\table_contents t stop tab size stride new /\segments_avoid owns tab stride new) /\
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory u a) /\
(exists hu ht,heap_ptr_at u hu /\heap_ptr_at t ht /\aligned 3 ht=true /\w2n hu<=w2n ht<=w2n heap_limit) /\
locals t=locals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u /\
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
Proof.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & p & ls & rt & v & z & Args & L & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lx,Ek in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One)))
by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mu),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(e:=en)in Body end.
assert(Me:mapped e)by exact Mu.
assert(Ht:has_word e(strlit "t")tab)by(unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hk:has_word e(strlit "key")kv)by(unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hv:has_word e(strlit "value")(n2w 1))by(unfold has_word,e;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & Shd & Byte & _).
assert(Keys:forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals z)k=FLOOKUP(globals u)k).
{ intros k In;pose proof setter_keys as Ok;unfold writer_keys_ok in Ok;rewrite List.forallb_forall in Ok;specialize(Ok k In);
apply Bool.andb_true_iff in Ok as(Cl & Sf).
exact(run_keeps_key _ _ Cl(function_body guestFn_htab_set,e)(proj1 Mu)Sf _ _ Body). }
destruct State as(hp & a & H & Al & Lim & Contents & Ow).
assert(Owns:forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp)by(intros b len O;exact(proj2(Ow b len O))).
assert(Sep:separated_segments owns tab stride(array_keys a)(array_nodes a)(array_order a)(array_capacity a))
by(intros b len O;exact(proj1(Ow b len O))).
assert(He:heap_ptr_at e hp)by exact H.
destruct(insert_table_contents e z hp tab size stride lanes a owns kv(n2w 1)v Contents Sep Owns Cover Fit He Al Lim Base Width Str Me Ht Hk Hv Body)
as(stop & new & Hz & Alz & Span & New & Apart & Kept).
split;[exists stop,new;exact(conj Hz(conj New Apart))|].
split;[exact Kept|split;[exists hp,stop;exact(conj H(conj Hz(conj Alz Span)))|]].
split;[reflexivity|split;[exact Dom|split;[exact Byte|split;[exact(evaluate_code_invariant _ _ _ _ Body)|exact Keys]]]].
Qed.

Theorem table_insert_owns:
(forall b len a,owns b len ->contained_word b len a ->memory t a=memory u a) /\
(exists hu ht,heap_ptr_at u hu /\heap_ptr_at t ht /\aligned 3 ht=true /\w2n hu<=w2n ht<=w2n heap_limit) /\
locals t=locals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u /\
(forall k,List.In k decoder_catalog_globals ->FLOOKUP(globals t)k=FLOOKUP(globals u)k).
Proof using All. exact(proj2 table_insert_owns_contents). Qed.
End InsertOwns.

(* LEVEL4 helpers: alloc calls keep memory and give an aligned frontier; word stores change one word. *)
Lemma aligned_heap_next p n:aligned 3(heap_next p n)=true.
Proof. unfold heap_next;apply aligned_align. Qed.
Lemma alloc_call_frame {F}(u t:state 64 F)args b ls rt v:code u=guest_table ->
Qz1d0.entry_call u(strlit "alloc")args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->
exists p nb,heap_ptr_at u p /\extra.OPT_MMAP(eval u)args=Some[ValWord nb] /\v=ValWord p /\memory t=memory u /\
memaddrs t=memaddrs u /\be t=be u /\code t=code u /\
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals u)k) /\heap_ptr_at t(heap_next p nb) /\
(w2n p<=w2n heap_limit ->w2n p+w2n nb<=w2n(heap_next p nb)) /\w2n(heap_next p nb)<=w2n heap_limit.
Proof.
intros C(vs & Av & L & _)Run.
pose proof L as L';rewrite C in L'.
destruct(unary_entry_value _ _ _ _ _ _ _ _ alloc_lookup_fields L')as(nb & -> & Ln & ->).
destruct(heap_alloc_return(set_locals ls(dec_clock u))t nb v C ltac:(unfold has_word;exact Ln)Run)as(p & Hp & Room & Lim & -> & Mem & Glob).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exists p,nb;split;[exact Hp|split;[exact Av|split;[reflexivity|split;[exact Mem|split;[exact Dom|split;[exact Byte|split;[exact(evaluate_code_invariant _ _ _ _ Run)|]]]]]]].
split;[intros k K;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity]|].
split;[unfold heap_ptr_at;rewrite Glob,FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|].
split;[exact Room|exact Lim].
Qed.
Lemma word_store {F}(u t:state 64 F)a e dst w:evaluate(panLang.Store a e,u)=(None,t) ->
eval u a=Some(ValWord dst) ->eval u e=Some(ValWord w) ->
(forall c,c<>dst ->memory t c=memory u c) /\memory t dst=panSem.Word w /\pred_set.IN dst(memaddrs u) /\
locals t=locals u /\globals t=globals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u.
Proof.
intros Run A E;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A,E in Run.
cbn[ValWord flatten mem_stores]in Run;unfold mem_store in Run.
destruct(classical_dec(pred_set.IN dst(memaddrs u)))as[In|];[injection Run as <-|discriminate Run].
cbn[set_memory memory locals globals memaddrs be code].
split;[intros c Nc;rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence|].
split;[rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|].
split;[exact In|repeat split].
Qed.

Definition empty_cont:=match empty_node with DecCall _ _ _ _ c=>c|_=>panLang.Skip end.
Definition if_piece:=Eval vm_compute in match empty_cont with Seq a _=>a|_=>panLang.Skip end.
Definition creation_branch:=Eval vm_compute in match if_piece with If _ a _=>a|_=>panLang.Skip end.
Definition call_branch:=Eval vm_compute in match if_piece with If _ _ b=>b|_=>panLang.Skip end.
Definition recipient_guard:exp 64:=Cmp asm.Equal(panLang.Load One(Op asm.Add[Var Local(strlit "tx");panLang.Const(n2w 152)]))(panLang.Const(n2w 0)).
Definition m_store(off:N)(e:exp 64):prog 64:=panLang.Store(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w off)])e.
Definition final_set:prog 64:=panLang.Call(Some(None,None))(strlit "htab_set")
[Var Local(strlit "aa");panLang.Load One(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w 32)]);panLang.Const(n2w 1)].
Definition invoke_tail:=Eval vm_compute in match empty_cont with
Seq _(Seq _(Seq _(Seq _(Seq _(Seq _(Seq _ r))))))=>r|_=>panLang.Skip end.
Example empty_node_shape:empty_node=DecCall(strlit "empty")One(strlit "alloc")[panLang.Const(n2w 8)]empty_cont.
Proof. vm_compute;reflexivity. Qed.
Example empty_cont_shape:empty_cont=Seq if_piece(Seq panLang.Skip(Seq(m_store 136(panLang.Const(n2w 1)))(Seq final_set(Seq panLang.Skip
(Seq(m_store 152(Var Local(strlit "aa")))(Seq(m_store 160(Var Local(strlit "ak")))invoke_tail)))))).
Proof. vm_compute;reflexivity. Qed.
Example if_piece_shape:if_piece=If recipient_guard creation_branch call_branch.
Proof. vm_compute;reflexivity. Qed.
Example invoke_tail_marked:process_message_binding invoke_tail=true.
Proof. vm_compute;reflexivity. Qed.

Lemma load_value {F}(s:state 64 F)e a w:eval s e=Some(ValWord a) ->pred_set.IN a(memaddrs s) ->memory s a=panSem.Word w ->
eval s(panLang.Load One e)=Some(ValWord w).
Proof.
intros E D M;cbn[eval];rewrite E;cbn[mem_load mem_load_f is_wf_shape ValWord].
destruct(classical_dec(pred_set.IN a(memaddrs s)))as[_|N0];[rewrite M;reflexivity|contradiction].
Qed.
Example heap_not_catalog:existsb(fun k=>bool_decide(k=strlit "heap_ptr"))decoder_catalog_globals=false.
Proof. vm_compute;reflexivity. Qed.
Lemma catalog_not_heap k:List.In k decoder_catalog_globals ->k<>strlit "heap_ptr".
Proof.
intros In E;subst k;pose proof heap_not_catalog as H.
assert(B:existsb(fun k=>bool_decide(k=strlit "heap_ptr"))decoder_catalog_globals=true)
by(apply existsb_exists;exists(strlit "heap_ptr");split;[exact In|apply bool_decide_spec;reflexivity]).
congruence.
Qed.
(* a store into the m record at offset off changes exactly one word *)
Lemma m_store_frame {F}(u t:state 64 F)off e mv:evaluate(m_store off e,u)=(None,t) ->FLOOKUP(locals u)(strlit "m")=Some(ValWord mv) ->
(forall v,eval u e=Some v ->exists w,v=ValWord w) ->
exists w,eval u e=Some(ValWord w) /\(forall c,c<>(mv+n2w off)%w ->memory t c=memory u c) /\memory t(mv+n2w off)%w=panSem.Word w /\
pred_set.IN(mv+n2w off)%w(memaddrs u) /\locals t=locals u /\globals t=globals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u.
Proof.
intros Run Lm Wd.
assert(A:eval u(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w off)])=Some(ValWord(mv+n2w off)%w))
by exact(increment_eval u(strlit "m")mv(n2w off)Lm).
pose proof Run as Run';unfold m_store in Run';rewrite evaluate_eqn in Run';cbn[evaluate_body]in Run';rewrite A in Run'.
destruct(eval u e)as[v|]eqn:E;[|discriminate Run'].
destruct(Wd v eq_refl)as(w & ->).
exists w;split;[reflexivity|exact(word_store u t _ e _ w Run A E)].
Qed.

(* chains of stores into the m record *)
Fixpoint m_chain(l:list(N*exp 64)):prog 64:=match l with
|[]=>panLang.Skip |[(o,e)]=>m_store o e |(o,e)::r=>Seq(m_store o e)(m_chain r) end.
Definition word_exp(e:exp 64):=match e with panLang.Const _|panLang.Load One _|Var Local _=>true|_=>false end.
Definition tx_load(k:N):exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "tx");panLang.Const(n2w k)]).
Definition call_stores:=[(32,tx_load 152);(88,tx_load 192);(96,tx_load 200);(112,Var Local(strlit "empty"));(120,panLang.Const(n2w 0));(104,tx_load 152)].
Definition creation_stores:=[(32,Var Local(strlit "ct"));(88,Var Local(strlit "empty"));(96,panLang.Const(n2w 0));(112,tx_load 192);(120,tx_load 200);(104,panLang.Const(n2w 0))].
Example call_branch_shape:call_branch=m_chain call_stores.
Proof. vm_compute;reflexivity. Qed.
Definition creation_call:prog 64:=panLang.Call(Some(None,None))(strlit "compute_contract_address")
[Var Local(strlit "sender");Op asm.Sub[panLang.Load One(Op asm.Add[Var Local(strlit "sa");panLang.Const(n2w 0)]);panLang.Const(n2w 1)];Var Local(strlit "ct")].
Example creation_branch_shape:creation_branch=DecCall(strlit "sa")One(strlit "get_account")[Var Local(strlit "sender")]
(DecCall(strlit "ct")One(strlit "alloc")[panLang.Const(n2w 24)](Seq creation_call(m_chain creation_stores))).
Proof. vm_compute;reflexivity. Qed.

Lemma m_chain_frame {F}l(u t:state 64 F)mv:evaluate(m_chain l,u)=(None,t) ->FLOOKUP(locals u)(strlit "m")=Some(ValWord mv) ->
(forall o e,List.In(o,e)l ->forall(s:state 64 F)v,locals s=locals u ->eval s e=Some v ->exists w,v=ValWord w) ->
(forall c,(forall o e,List.In(o,e)l ->c<>(mv+n2w o)%w) ->memory t c=memory u c) /\
locals t=locals u /\globals t=globals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u.
Proof.
revert u;induction l as[|[o e]r IH];intros u Run Lm Wd.
- cbn[m_chain]in Run;apply skip_run in Run;subst t;repeat split;intros;reflexivity.
- destruct r as[|p r'].
+ cbn[m_chain]in Run;destruct(m_store_frame u t o e mv Run Lm(fun v E=>Wd o e(or_introl eq_refl)u v eq_refl E))as(w & _ & K & _ & _ & L & G & D & B & C).
split;[intros c N;apply K;exact(N o e(or_introl eq_refl))|exact(conj L(conj G(conj D(conj B C))))].
+ change(m_chain((o,e)::p::r'))with(Seq(m_store o e)(m_chain(p::r')))in Run.
destruct(seq_done _ _ _ _ Run)as(x & E1 & E2).
destruct(m_store_frame u x o e mv E1 Lm(fun v E=>Wd o e(or_introl eq_refl)u v eq_refl E))as(w & _ & K & _ & _ & L & G & D & B & C).
destruct(IH x E2 ltac:(rewrite L;exact Lm)ltac:(intros o' e' In s v Ls;rewrite L in Ls;exact(Wd o' e'(or_intror In)s v Ls)))as(K' & L' & G' & D' & B' & C').
split;[intros c N;rewrite(K' c ltac:(intros o' e' In;exact(N o' e'(or_intror In))));apply K;exact(N o e(or_introl eq_refl))|].
split;[congruence|split;[congruence|split;[congruence|split;congruence]]].
Qed.
Lemma m_chain_last_literal {F}prefix off literal (u t:state 64 F)mv:
let stores:=prefix++[(off,panLang.Const literal)] in
evaluate(m_chain stores,u)=(None,t) ->FLOOKUP(locals u)(strlit "m")=Some(ValWord mv) ->
(forall o e,List.In(o,e)stores ->forall(s:state 64 F)v,locals s=locals u ->eval s e=Some v ->exists w,v=ValWord w) ->
memory t(mv+n2w off)%w=panSem.Word literal.
Proof.
revert u;induction prefix as[|[o e] rest IH];intros u stores Run Name Wd.
- destruct(m_store_frame u t off (panLang.Const literal) mv Run Name (fun v E=>Wd _ _ (or_introl eq_refl) u v eq_refl E))
as(w & E & _ & Put & _);cbn[eval]in E;injection E as <-;exact Put.
- assert(Shape:m_chain stores=Seq(m_store o e)(m_chain(rest++[(off,panLang.Const literal)])))by(destruct rest;reflexivity).
rewrite Shape in Run.
destruct(seq_done _ _ _ _ Run)as(x & Put & Tail).
destruct(m_store_frame u x o e mv Put Name(fun v E=>Wd o e(or_introl eq_refl)u v eq_refl E))as(w & _ & _ & _ & _ & L & _).
apply(IH x Tail);[rewrite L;exact Name|].
intros o' e' In y v Ly E;apply(Wd o' e'(or_intror In)y v);[now rewrite <-L|exact E].
Qed.
(* the first store of a chain at offset 32 fixes the word m+32 *)
Lemma m_chain_head {F}e r(u t:state 64 F)mv:evaluate(m_chain((32,e)::r),u)=(None,t) ->FLOOKUP(locals u)(strlit "m")=Some(ValWord mv) ->
(forall o e',List.In(o,e')((32,e)::r) ->forall(s:state 64 F)v,locals s=locals u ->eval s e'=Some v ->exists w,v=ValWord w) ->
(forall o e',List.In(o,e')r ->(mv+n2w 32)%w<>(mv+n2w o)%w) ->
exists w,eval u e=Some(ValWord w) /\memory t(mv+n2w 32)%w=panSem.Word w /\pred_set.IN(mv+n2w 32)%w(memaddrs u).
Proof.
intros Run Lm Wd Ne;destruct r as[|p r'].
- cbn[m_chain]in Run;destruct(m_store_frame u t 32 e mv Run Lm(fun v E=>Wd 32 e(or_introl eq_refl)u v eq_refl E))as(w & Ew & _ & M & D & _).
exists w;exact(conj Ew(conj M D)).
- change(m_chain((32,e)::p::r'))with(Seq(m_store 32 e)(m_chain(p::r')))in Run.
destruct(seq_done _ _ _ _ Run)as(x & E1 & E2).
destruct(m_store_frame u x 32 e mv E1 Lm(fun v E=>Wd 32 e(or_introl eq_refl)u v eq_refl E))as(w & Ew & _ & M & D & L & _).
destruct(m_chain_frame(p::r')x t mv E2 ltac:(rewrite L;exact Lm)
ltac:(intros o e' In s v Ls;rewrite L in Ls;exact(Wd o e'(or_intror In)s v Ls)))as(K & _).
exists w;split;[exact Ew|split;[rewrite(K _ Ne);exact M|exact D]].
Qed.

(* with the owned segment starting at 88, the table storage lies at or above tab *)
Lemma state_in_frame_above {F}(s t:state 64 F)tab size stride lanes B:table_state_in s(n2w 88)tab size stride B ->
sourceBase<=w2n tab ->8<=stride ->table_key_width size ->stride=8*lanes ->memaddrs t=memaddrs s ->be t=be s ->
(forall hs,heap_ptr_at s hs ->exists ht,heap_ptr_at t ht /\aligned 3 ht=true /\w2n hs<=w2n ht<=w2n heap_limit) ->
(forall c,w2n tab<=w2n c ->w2n c+8<=w2n B ->memory t c=memory s c) ->table_state_in t(n2w 88)tab size stride B.
Proof.
intros(hp & a & H & Al & Lim & Ct & Out & End)Base Str W Ln Dom Byte Heap Keep.
destruct(Heap hp H)as(ht & Ht & Alt & Lo & Hi).
assert(W88:w2n(n2w 88:word 64)=88)by reflexivity.
exists ht,a;split;[exact Ht|split;[exact Alt|split;[exact Hi|split;[|split;[exact Out|exact End]]]]].
apply(table_contents_frame s t hp ht tab size stride lanes a Ct Lo W Ln Dom Byte).
intros b n c S(C1 & C2);pose proof(table_contents_segments s hp tab size stride a Ct Base Str b n S)as(B88 & N24 & _).
pose proof(End b n S)as Eb.
assert(Tb:w2n tab<=w2n b).
{ unfold table_outside_segment,segment_apart in Out;rewrite W88 in Out.
destruct S as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];
destruct Out as(O1 & O2 & O3 & O4);[lia|destruct O2;lia|destruct O3;lia|destruct O4;lia]. }
apply Keep;lia.
Qed.
Lemma off_word(mv:word 64)o:w2n mv+o<dimword 64 ->w2n(mv+n2w o)%w=w2n mv+o.
Proof. intros B;exact(frame_slot_offset mv o B). Qed.

(* the call branch: six stores into m, the first writes the tx+152 pointer to m+32 *)
Lemma call_branch_run {F}(m s6 s7:state 64 F)h0 bo arr pl rows n bs cells mv(tab:word 64)r ev:
heap_ptr_at m h0 ->transaction_request_invariant bo arr pl rows n bs cells m ->
mapped s6 ->be s6=be m ->frozen bo arr pl rows n bs cells m h0 s6 ->
FLOOKUP(locals s6)(strlit "m")=Some(ValWord mv) ->FLOOKUP(locals s6)(strlit "empty")=Some(ValWord ev) ->
w2n h0<=w2n mv ->w2n mv+176<=w2n tab ->eval s6(tx_load 152)=Some(ValWord r) ->
evaluate(call_branch,s6)=(None,s7) ->
(forall field,(field<=24 \/ field=40 \/ field=48) ->gas_cell s7 mv field=gas_cell s6 mv field) /\(forall x,w2n x<w2n mv ->memory s7 x=memory s6 x) /\
frozen bo arr pl rows n bs cells m h0 s7 /\mapped s7 /\be s7=be m /\locals s7=locals s6 /\globals s7=globals s6 /\memaddrs s7=memaddrs s6 /\
(forall c:word 64,w2n tab<=w2n c ->memory s7 c=memory s6 c) /\memory s7(mv+n2w 32)%w=panSem.Word r /\pred_set.IN(mv+n2w 32)%w(memaddrs s6).
Proof.
intros H0 Im M6 B6 P6 Lm Le Hm Mt Er Run;rewrite call_branch_shape in Run.
pose proof(w2n_lt tab)as Tt.
assert(Wd:forall o e,List.In(o,e)call_stores ->forall(s:state 64 F)v,locals s=locals s6 ->eval s e=Some v ->exists w,v=ValWord w).
{ intros o e In s v Ls Ev;cbn[call_stores List.In]in In.
destruct In as[E|[E|[E|[E|[E|[E|[]]]]]]];injection E as <- <-;
first[exact(scalar_load_word s _ v Ev)|cbn[eval]in Ev;rewrite Ls,Le in Ev;injection Ev as <-;eauto|cbn[eval]in Ev;injection Ev as <-;eauto]. }
destruct(m_chain_frame call_stores s6 s7 mv Run Lm Wd)as(K & L & G & D & B & C).
assert(Ne:forall o e,List.In(o,e)(List.tl call_stores) ->(mv+n2w 32)%w<>(mv+n2w o)%w).
{ intros o e In E;cbn[call_stores List.tl List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];injection Eq as <- <-;apply(f_equal(@w2n 64))in E;rewrite !off_word in E by lia;lia. }
destruct(m_chain_head(tx_load 152)(List.tl call_stores)s6 s7 mv Run Lm Wd Ne)as(w & Ew & Mw & Dw).
rewrite Er in Ew;injection Ew as <-.
assert(Far:forall c,(w2n c<w2n mv \/w2n mv+176<=w2n c) ->forall o e,List.In(o,e)call_stores ->c<>(mv+n2w o)%w).
{ intros c Out o e In E;subst c;cbn[call_stores List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]];injection Eq as <- <-;rewrite off_word in Out by lia;lia. }
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 s6 M6 B6 P6)as C6.
assert(M7:mapped s7)by(split;[rewrite C;exact(proj1 M6)|rewrite D;exact(proj2 M6)]).
assert(B7:be s7=be m)by(rewrite B;exact B6).
split.
{ intros field Small;unfold gas_cell;apply K;intros o e In E;cbn[call_stores List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]];injection Eq as <- <-;apply(f_equal(@w2n 64))in E;rewrite !off_word in E by lia;lia. }
split;[intros x X;apply K,Far;left;exact X|].
split;[apply frozen_of_core;apply(frozen_step_low bo arr pl rows n bs cells m h0 Im H0 s6 s7 C6 M7 B7 G);
intros a A;apply K,Far;left;lia|].
split;[exact M7|split;[exact B7|split;[exact L|split;[exact G|split;[exact D|split;[|split;[exact Mw|exact Dw]]]]]]].
intros c Tc;apply K,Far;right;lia.
Qed.

Lemma bind_run {F} k sh f args tail(s t:state 64 F):evaluate(DecCall k sh f args tail,s)=(None,t) ->
exists body ls rt v z last,Qz1d0.entry_call s f args body ls rt /\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\
evaluate(tail,set_var k v(set_locals(locals s)z))=(None,last) /\t=leave_local s last k.
Proof.
intros Run;destruct(normal_lexical_binding _ _ _ _ _ _ _ Run)as(u & last & Edge & Body & ->).
inversion Edge;subst;do 6 eexists;split;[eassumption|split;[eassumption|split;[eassumption|reflexivity]]].
Qed.
Lemma leave_local_other {F}(s t:state 64 F)k y:k<>y ->FLOOKUP(locals(leave_local s t k))y=FLOOKUP(locals t)y.
Proof. intros N;unfold leave_local;cbn[set_locals locals];rewrite res_var_lookup;destruct(decide(k=y));[contradiction|reflexivity]. Qed.
Definition creation_call_at {F}(m:state 64 F)h0 bo arr pl rows n bs cells (u:state 64 F)(minimum:N):=
forall(t:state 64 F)b ls rt v,Qz1d0.entry_call u(strlit "get_account")[Var Local(strlit "sender")]b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->minimum<=clock t ->mapped u ->be u=be m ->frozen bo arr pl rows n bs cells m h0 u ->
forall hu,heap_ptr_at u hu ->aligned 3 hu=true ->w2n hu<=w2n heap_limit ->
frozen bo arr pl rows n bs cells m h0 t /\(forall c,w2n h0<=w2n c ->w2n c+8<=w2n hu ->memory t c=memory u c) /\
(exists ht,heap_ptr_at t ht /\aligned 3 ht=true /\w2n hu<=w2n ht<=w2n heap_limit) /\memaddrs t=memaddrs u /\be t=be u /\
FLOOKUP(globals t)(strlit "keccak_st")=FLOOKUP(globals u)(strlit "keccak_st") /\
FLOOKUP(globals t)(strlit "keccak_pad")=FLOOKUP(globals u)(strlit "keccak_pad").

Definition creation_frame {F}(m:state 64 F)h0 bo arr pl rows n bs cells:=
forall(u t:state 64 F)b ls rt v,Qz1d0.entry_call u(strlit "get_account")[Var Local(strlit "sender")]b ls rt ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return v),t) ->mapped u ->be u=be m ->frozen bo arr pl rows n bs cells m h0 u ->
forall hu,heap_ptr_at u hu ->aligned 3 hu=true ->w2n hu<=w2n heap_limit ->
frozen bo arr pl rows n bs cells m h0 t /\(forall c,w2n h0<=w2n c ->w2n c+8<=w2n hu ->memory t c=memory u c) /\
(exists ht,heap_ptr_at t ht /\aligned 3 ht=true /\w2n hu<=w2n ht<=w2n heap_limit) /\memaddrs t=memaddrs u /\be t=be u /\
FLOOKUP(globals t)(strlit "keccak_st")=FLOOKUP(globals u)(strlit "keccak_st") /\
FLOOKUP(globals t)(strlit "keccak_pad")=FLOOKUP(globals u)(strlit "keccak_pad").




(* the creation branch: get_account (explicit frame), ct = alloc(24), compute_contract_address, six stores with m+32 := ct *)
Definition creation_lookup_word {F}(s:state 64 F) minimum (x:word 64):=
forall(t:state 64 F)b ls rt v,Qz1d0.entry_call s(strlit "get_account")[Var Local(strlit "sender")]b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->minimum<=clock t ->
forall hp,heap_ptr_at s hp ->aligned 3 hp=true ->w2n hp<=w2n heap_limit ->w2n x+8<=w2n hp ->memory t x=memory s x.

Lemma creation_branch_words {F}(m s6 s7:state 64 F)h0 bo arr pl rows n bs cells mv(tab:word 64)ev H6 st pad minimum:
heap_ptr_at m h0 ->transaction_request_invariant bo arr pl rows n bs cells m ->
(forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n sponge_frontier<=w2n a) ->
creation_call_at m h0 bo arr pl rows n bs cells s6 minimum ->minimum<=clock s7 ->
mapped s6 ->be s6=be m ->frozen bo arr pl rows n bs cells m h0 s6 ->
FLOOKUP(locals s6)(strlit "m")=Some(ValWord mv) ->FLOOKUP(locals s6)(strlit "empty")=Some(ValWord ev) ->
w2n h0<=w2n mv ->w2n mv+176<=w2n tab ->w2n sponge_frontier<=w2n h0 ->
heap_ptr_at s6 H6 ->aligned 3 H6=true ->w2n H6<=w2n heap_limit ->keccak_scratch_layout s6 st pad sponge_frontier ->
evaluate(creation_branch,s6)=(None,s7) ->
gas_cell s7 mv 104=panSem.Word(n2w 0) /\
(forall field,(field<=24 \/ field=40 \/ field=48) ->w2n mv+56<=w2n H6 ->gas_cell s7 mv field=gas_cell s6 mv field) /\
(forall x,w2n sponge_frontier<=w2n x ->w2n x+8<=w2n h0 ->creation_lookup_word s6 minimum x ->memory s7 x=memory s6 x) /\
frozen bo arr pl rows n bs cells m h0 s7 /\mapped s7 /\be s7=be m /\
(forall y,y<>strlit "sa" ->y<>strlit "ct" ->FLOOKUP(locals s7)y=FLOOKUP(locals s6)y) /\memaddrs s7=memaddrs s6 /\
(forall c:word 64,w2n tab<=w2n c ->w2n c+8<=w2n H6 ->memory s7 c=memory s6 c) /\
(exists H7 ctv,heap_ptr_at s7 H7 /\aligned 3 H7=true /\aligned 3 ctv=true /\w2n H6<=w2n ctv /\w2n ctv+24<=w2n H7 /\w2n H7<=w2n heap_limit /\
memory s7(mv+n2w 32)%w=panSem.Word ctv) /\pred_set.IN(mv+n2w 32)%w(memaddrs s6).
Proof.
intros H0 Im Sp GA Cut M6 B6 P6 Lm Le Hm Mt Fh Hs6 Al6 Li6 Lay Run.
pose proof(w2n_lt tab)as Tt.
assert(H6lo:w2n h0<=w2n H6).
{ pose proof(frozen_core_at bo arr pl rows n bs cells m h0 s6 M6 B6 P6)as(_ & _ & (q & Q & Ql & _) & _).
unfold heap_ptr_at in Q,Hs6;rewrite Hs6 in Q;injection Q as <-;exact Ql. }
rewrite creation_branch_shape in Run.
destruct(bind_run _ _ _ _ _ s6 s7 Run)as(b1 & ls1 & rt1 & v1 & u1 & last & En1 & Ev1 & Inner & ->).
destruct(GA u1 b1 ls1 rt1 v1 En1 Ev1 ltac:(pose proof(evaluate_clock _ _ _ _ Inner) as Time;change(clock last<=clock u1)in Time;exact(N.le_trans _ _ _ Cut Time)) M6 B6 P6 H6 Hs6 Al6 Li6)as(Pu1 & Ku1 & (h1 & Hh1 & Ah1 & Lo1 & Hi1) & Du1 & Bu1 & Ks1 & Kp1).
set(en:=set_var(strlit "sa")v1(set_locals(locals s6)u1))in *.
assert(Men:mapped en)by exact(mapped_preserved _ _ _ _ Ev1(M6:mapped(set_locals ls1(dec_clock s6)))).
assert(Ben:be en=be m)by(unfold en;cbn[set_var set_locals be];rewrite Bu1;exact B6).
assert(Pen:frozen bo arr pl rows n bs cells m h0 en)by(apply(frozen_same bo arr pl rows n bs cells m h0 u1 en);[reflexivity|exact Pu1]).
assert(Hen:heap_ptr_at en h1)by exact Hh1.
destruct(bind_run _ _ _ _ _ en last Inner)as(b2 & ls2 & rt2 & v2 & u2 & last2 & En2 & Ev2 & Tail & ->).
destruct(alloc_call_frame en u2 _ b2 ls2 rt2 v2(proj1 Men)En2 Ev2)as(p & nb & Hp & Av & -> & Mu2 & Du2 & Bu2 & Cu2 & Gu2 & Hn2 & Room & Lim2).
cbn[extra.OPT_MMAP eval]in Av;injection Av as Enb;subst nb.
unfold heap_ptr_at in Hp,Hen;rewrite Hen in Hp;injection Hp as <-.
set(en2:=set_var(strlit "ct")(ValWord h1)(set_locals(locals en)u2))in *.
assert(Men2:mapped en2)by(split;[exact(eq_trans Cu2(proj1 Men))|exact(eq_trans Du2(proj2 Men))]).
assert(Ben2:be en2=be m)by(unfold en2;cbn[set_var set_locals be];rewrite Bu2;exact Ben).
assert(Ghk:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals en2)k=FLOOKUP(globals en)k)by exact Gu2.
assert(He2:heap_ptr_at en2(heap_next h1(n2w 24)))by exact Hn2.
assert(Pen2:frozen bo arr pl rows n bs cells m h0 en2).
{ pose proof(frozen_core_at bo arr pl rows n bs cells m h0 en Men Ben Pen)as Cen.
apply frozen_of_core;apply(frozen_step bo arr pl rows n bs cells m h0 Im H0 en en2 h1 Cen Hen Men2 Ben2).
- exists(heap_next h1(n2w 24));split;[exact He2|split;[change(w2n heap_limit)with 2952790016 in Hi1;pose proof(Room Hi1);change(w2n(n2w 24:word 64))with 24 in *;lia|exact Lim2]].
- intros a _;unfold en2;cbn[set_var set_locals memory];rewrite Mu2;reflexivity.
- intros k In;exact(Ghk k(catalog_not_heap k In)). }
destruct(seq_done _ _ _ _ Tail)as(y1 & Ec & Es).
assert(Lct:FLOOKUP(locals en2)(strlit "ct")=Some(ValWord h1))
by(unfold en2;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
assert(Lay2:keccak_scratch_layout en2 st pad sponge_frontier).
{ destruct Lay as(Ks & Kp & Rest);split;[|split;[|exact Rest]].
- rewrite(Ghk(strlit "keccak_st")ltac:(discriminate));change(FLOOKUP(globals u1)(strlit "keccak_st")=Some(ValWord st));rewrite Ks1;exact Ks.
- rewrite(Ghk(strlit "keccak_pad")ltac:(discriminate));change(FLOOKUP(globals u1)(strlit "keccak_pad")=Some(ValWord pad));rewrite Kp1;exact Kp. }
pose proof(call_clock_nonzero _ _ _ _ _ Ec)as Ck.
destruct(ordinary_call_exit _ _ _ _ _ Ec Logic.I)as(vs3 & b3 & ls3 & rt3 & v3 & z3 & Args3 & L3 & Body3 & _ & Ey1).
assert(Ent3:Qz1d0.entry_call en2(strlit "compute_contract_address")
[Var Local(strlit "sender");Op asm.Sub[panLang.Load One(Op asm.Add[Var Local(strlit "sa");panLang.Const(n2w 0)]);panLang.Const(n2w 1)];Var Local(strlit "ct")]b3 ls3 rt3)
by(exists vs3;exact(conj Args3(conj L3 Ck))).
assert(H2lim:w2n h1+24<=w2n(heap_next h1(n2w 24)))
by(change(w2n heap_limit)with 2952790016 in Hi1;pose proof(Room Hi1);change(w2n(n2w 24:word 64))with 24 in *;lia).
destruct(contract_keep en2 z3 _ b3 ls3 rt3 v3 st pad(heap_next h1(n2w 24))(fun a=>w2n sponge_frontier<=w2n a /\w2n a+8<=w2n h1)
(proj1 Men2)Ent3 Lay2 He2 Lim2 ltac:(intros a(A & _);exact A)ltac:(intros a(_ & A);lia)
ltac:(intros vs o Av No;rewrite(out_dest en2(strlit "ct")_ _ h1 vs o Lct Av No);
split;[change(w2n heap_limit)with 2952790016 in Hi1;change(dimword 64)with 18446744073709551616;lia|intros a(_ & A);exact A])
Body3)as(Kept3 & Hz3).
assert(Fn3:FLOOKUP guest_table(strlit "compute_contract_address")=Some([(strlit "addr",One);(strlit "nonce",One);(strlit "out",One)],
(function_body guestFn_compute_contract_address,One)))by(vm_compute;reflexivity).
rewrite(mapped_body _ _ _ _ _ _ _ _ _(proj1 Men2)Fn3 L3)in Body3.
pose proof(writer_keys writer_member _ guestFn_compute_contract_address en2 z3 ls3 _(proj1 Men2)contract_keys Body3)as K3.
destruct(evaluate_invariants _ _ _ _ Body3)as(D3 & _ & B3 & _).
subst y1.
set(y1:=set_locals(locals en2)z3)in *.
assert(My1:mapped y1)by exact(mapped_preserved _ _ _ _ Body3(Men2:mapped(set_locals ls3(dec_clock en2)))).
assert(By1:be y1=be m)by(unfold y1;cbn[set_locals be];rewrite B3;exact Ben2).
assert(Py1:frozen bo arr pl rows n bs cells m h0 y1).
{ pose proof(frozen_core_at bo arr pl rows n bs cells m h0 en2 Men2 Ben2 Pen2)as Ce2.
apply frozen_of_core;apply(frozen_step_reads m h0 bo arr pl rows n bs cells en2 y1 Ce2 My1 By1).
- exists(heap_next h1(n2w 24));split;[exact Hz3|].
pose proof Ce2 as(_ & _ & (q & Q & Ql & _) & _);unfold heap_ptr_at in Q,He2;rewrite He2 in Q;injection Q as <-;split;[exact Ql|exact Lim2].
- intros a(c & Hc & Rd);unfold y1;cbn[set_locals memory];apply Kept3;split;[exact(Sp c a Hc Rd)|].
pose proof(frozen_below bo arr pl rows n bs cells m h0 Im H0 c a Hc Rd);lia.
- exact K3. }
assert(Ly1:locals y1=locals en2)by reflexivity.
assert(Lmy:FLOOKUP(locals y1)(strlit "m")=Some(ValWord mv))
by(rewrite Ly1;unfold en2;rewrite set_var_key by discriminate;unfold en;cbn[set_locals locals];rewrite set_var_key by discriminate;exact Lm).
assert(Ley:FLOOKUP(locals y1)(strlit "empty")=Some(ValWord ev))
by(rewrite Ly1;unfold en2;rewrite set_var_key by discriminate;unfold en;cbn[set_locals locals];rewrite set_var_key by discriminate;exact Le).
assert(Wd:forall o e,List.In(o,e)creation_stores ->forall(s:state 64 F)v,locals s=locals y1 ->eval s e=Some v ->exists w,v=ValWord w).
{ intros o e In s v Ls Ev;cbn[creation_stores List.In]in In.
destruct In as[E|[E|[E|[E|[E|[E|[]]]]]]];injection E as <- <-;
first[exact(scalar_load_word s _ v Ev)
|cbn[eval]in Ev;rewrite Ls,Ly1,Lct in Ev;injection Ev as <-;eauto
|cbn[eval]in Ev;rewrite Ls,Ley in Ev;injection Ev as <-;eauto
|cbn[eval]in Ev;injection Ev as <-;eauto]. }
destruct(m_chain_frame creation_stores y1 last2 mv Es Lmy Wd)as(K & L & G & D & B & C).
assert(Ne:forall o e,List.In(o,e)(List.tl creation_stores) ->(mv+n2w 32)%w<>(mv+n2w o)%w).
{ intros o e In E;cbn[creation_stores List.tl List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]];injection Eq as <- <-;apply(f_equal(@w2n 64))in E;rewrite !off_word in E by lia;lia. }
destruct(m_chain_head(Var Local(strlit "ct"))(List.tl creation_stores)y1 last2 mv Es Lmy Wd Ne)as(w & Ew & Mw & Dw).
cbn[eval]in Ew;rewrite Ly1,Lct in Ew;injection Ew as <-.
assert(Far:forall c:word 64,(w2n c<w2n mv \/w2n mv+176<=w2n c) ->forall o e,List.In(o,e)creation_stores ->c<>(mv+n2w o)%w).
{ intros c Out o e In E;subst c;cbn[creation_stores List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]];injection Eq as <- <-;rewrite off_word in Out by lia;lia. }
assert(Mlast:mapped last2)by(split;[rewrite C;exact(proj1 My1)|rewrite D;exact(proj2 My1)]).
assert(Blast:be last2=be m)by(rewrite B;exact By1).
assert(Plast:frozen bo arr pl rows n bs cells m h0 last2).
{ pose proof(frozen_core_at bo arr pl rows n bs cells m h0 y1 My1 By1 Py1)as Cy.
apply frozen_of_core;apply(frozen_step_low bo arr pl rows n bs cells m h0 Im H0 y1 last2 Cy Mlast Blast G).
intros a A;apply K,Far;left;lia. }
assert(Dy:memaddrs y1=memaddrs s6)by(transitivity(memaddrs en2);[exact D3|transitivity(memaddrs en);[exact Du2|exact Du1]]).
split.
{ exact(m_chain_last_literal (List.firstn 5 creation_stores) 104 (n2w 0) y1 last2 mv Es Lmy Wd). }
split.
{ intros field Small Fit;unfold gas_cell;cbn[leave_local set_locals memory].
assert(Off:w2n(mv+n2w field)%w=w2n mv+field)by(apply off_word;lia).
rewrite K by(intros o e In E;cbn[creation_stores List.In]in In;
destruct In as[Eq|[Eq|[Eq|[Eq|[Eq|[Eq|[]]]]]]];injection Eq as <- <-;apply(f_equal(@w2n 64))in E;rewrite !off_word in E by lia;lia).
unfold y1;cbn[set_locals memory];rewrite(Kept3 (mv+n2w field)%w ltac:(split;lia)).
unfold en2;cbn[set_var set_locals memory];rewrite Mu2;apply Ku1;lia. }
split.
{ intros x Floor Below Lookup;cbn[leave_local set_locals memory].
rewrite(K x(Far x ltac:(left;lia)));unfold y1;cbn[set_locals memory].
rewrite(Kept3 x ltac:(split;lia));unfold en2;cbn[set_var set_locals memory];rewrite Mu2.
refine(Lookup u1 b1 ls1 rt1 v1 En1 Ev1 _ H6 Hs6 Al6 Li6 ltac:(lia));pose proof(evaluate_clock _ _ _ _ Inner) as Time;
change(clock last2<=clock u1)in Time;change(minimum<=clock last2)in Cut;lia. }
split;[apply(frozen_same bo arr pl rows n bs cells m h0 last2);[reflexivity|exact Plast]|].
split;[split;[exact(proj1 Mlast)|exact(proj2 Mlast)]|].
split;[exact Blast|].
split;[intros y Na Nc;rewrite(leave_local_other s6 _ _ y ltac:(intros E;exact(Na(eq_sym E))));
rewrite(leave_local_other en _ _ y ltac:(intros E;exact(Nc(eq_sym E))));rewrite L,Ly1;unfold en2;
rewrite set_var_key by(intros E;exact(Nc(eq_sym E)));unfold en;cbn[set_locals locals];rewrite set_var_key by(intros E;exact(Na(eq_sym E)));reflexivity|].
split;[cbn[leave_local set_locals memaddrs];rewrite D;exact Dy|].
split;[intros c C1 C2;cbn[leave_local set_locals memory];rewrite(K c(Far c ltac:(right;lia)));unfold y1;cbn[set_locals memory];
rewrite(Kept3 c ltac:(split;lia));unfold en2;cbn[set_var set_locals memory];rewrite Mu2;unfold en;cbn[set_var set_locals memory];exact(Ku1 c ltac:(lia)C2)|].
split;[exists(heap_next h1(n2w 24)),h1;split;[unfold heap_ptr_at;cbn[leave_local set_locals globals];rewrite G;exact Hz3|]|rewrite<-Dy;exact Dw].
split;[exact(aligned_heap_next h1(n2w 24))|split;[exact Ah1|]];split;[lia|split;[lia|split;[exact Lim2|cbn[leave_local set_locals memory];exact Mw]]].
Qed.





Lemma eval_cmp_eq {F}(s:state 64 F)e1 e2 a b:eval s e1=Some(ValWord a) ->eval s e2=Some(ValWord b) ->
eval s(Cmp asm.Equal e1 e2)=Some(ValWord(if bool_decide(a=b)then n2w 1 else n2w 0)).
Proof. intros A B;cbn[eval];rewrite A,B;reflexivity. Qed.
Lemma caller_path_marked {F}mk target(u:state 64 F)p s:caller_path mk target u p s ->mk p=true ->u=s.
Proof. intros P M;destruct P;[reflexivity|congruence|congruence|congruence]. Qed.

(* LEVEL4: from the empty allocation to invoke_message. *)
Definition created_warm_key_range {F}(s:state 64 F) (msg fence:word 64):=
gas_cell s msg 104=panSem.Word(n2w 0) /\
exists (key lo hi hp:word 64) warm,gas_cell s msg 32=panSem.Word key /\heap_ptr_at s hp /\
aligned 3 key=true /\w2n msg+176<=w2n key /\w2n fence<=w2n lo /\24<=w2n hi-w2n lo /\w2n hi<=w2n hp /\
owned_query 20 (fun b len=>b=lo /\len=w2n hi-w2n lo) key /\
List.Forall2(represents_block_row s msg)message_access_rows warm /\
(forall r,List.In r warm ->instance_ready s hp r /\
forall b len,instance_segments r b len ->segment_apart lo(w2n hi-w2n lo)b len).










Example memzero_heap_keys:writer_keys_ok hash_member[strlit "heap_ptr"](function_body guestFn_memzero)=true.
Proof. vm_compute;reflexivity. Qed.
(* msg_new returns the heap pointer p and leaves heap_next p 176 *)
Lemma msg_new_heap {F}(s t:state 64 F)ret p:code s=guest_table ->heap_ptr_at s p ->
evaluate(function_body guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->heap_ptr_at t(heap_next p(n2w 176)) /\ret=ValWord p.
Proof.
intros C Hp E;destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & u & last & A & L & B & Body & ->).
injection A as <-;unfold lookup_code in L;rewrite C,alloc_lookup_fields in L;destruct(_ && _)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(heap_alloc_return st u(n2w 176)val C eq_refl B)as(m & Hm & Space & Lim & -> & Mem & G) end.
unfold heap_ptr_at in Hp;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord m))in Hm;rewrite Hp in Hm;injection Hm as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:has_word entry(strlit "m")p)by(unfold entry,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(call_then_return _ _ _ _ _ _ Body)as(args & p2 & ls2 & rt2 & val2 & z & A2 & L2 & Clear & End).
cbn[extra.OPT_MMAP eval]in A2;rewrite M in A2;injection A2 as <-.
pose proof(returned_expression _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "m")=Some ret)in V;rewrite M in V;injection V as <-.
apply return_local_state in End;subst last.
assert(Ce:code entry=guest_table)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,memzero_lookup_region in L2;destruct(_ && _)%bool in L2;[injection L2 as BP LS RT;subst p2 ls2 rt2|discriminate L2].
pose proof memzero_heap_keys as K;unfold writer_keys_ok in K;cbn[forallb]in K;rewrite Bool.andb_true_r in K;apply Bool.andb_true_iff in K as(Cl & Sf).
lazymatch type of Clear with evaluate(_,?cs)=_=>pose proof(run_keeps_key _ _ Cl(function_body guestFn_memzero,cs)Ce Sf _ _ Clear)as Hz end.
split;[|reflexivity].
unfold heap_ptr_at;cbn[leave_local empty_locals set_locals globals].
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(heap_next p(n2w 176)))).
rewrite Hz;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(heap_next p(n2w 176))));rewrite G,FLOOKUP_UPDATE.
destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity].
Qed.
(* any store into the m record keeps the words below m *)
Lemma m_store_low {F}(u t:state 64 F)off e mv:mapped u ->evaluate(m_store off e,u)=(None,t) ->FLOOKUP(locals u)(strlit "m")=Some(ValWord mv) ->
w2n mv+off<dimword 64 ->
(forall c,w2n c<w2n mv ->memory t c=memory u c) /\locals t=locals u /\globals t=globals u /\memaddrs t=memaddrs u /\be t=be u /\code t=code u.
Proof.
intros Mu Run Lm Fit.
assert(A:eval u(Op asm.Add[Var Local(strlit "m");panLang.Const(n2w off)])=Some(ValWord(mv+n2w off)%w))
by exact(increment_eval u(strlit "m")mv(n2w off)Lm).
unfold m_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u e)as[v|];[|discriminate Run].
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;[injection Run as <-|discriminate Run].
cbn[set_memory memory locals globals memaddrs be code].
assert(Fl:w2n mv<=w2n(mv+n2w off)%w)by(rewrite off_word by lia;lia).
split;[intros c Lc;exact(stores_above _ _ _ _(w2n mv)Fl W c Lc)|repeat split].
Qed.

Lemma heap_next_ge(p n:word 64):w2n p+w2n n+7<dimword 64 ->w2n p+w2n n<=w2n(heap_next p n).
Proof.
intros B;unfold heap_next;rewrite w2n_align;change(N.pow 2 3)with 8.
assert(W:w2n(p+(n+n2w 7))%w=w2n p+w2n n+7).
{ unfold word_add;rewrite !w2n_n2w;change(w2n(n2w 7:word 64))with 7.
rewrite(N.mod_small(w2n n+7))by lia;rewrite N.mod_small by lia;lia. }
rewrite W;pose proof(N.div_mod(w2n p+w2n n+7)8 ltac:(lia))as D;pose proof(N.mod_lt(w2n p+w2n n+7)8 ltac:(lia));lia.
Qed.

(* the msg_new binding and the m field stores up to the aa binding *)
Definition mark_msg(p:prog 64):=match p with DecCall k _ f [] _=>bool_decide(k=strlit "m") && bool_decide(f=strlit "msg_new")|_=>false end.
Definition msg_node:=Eval vm_compute in match first_mark mark_msg(transaction_after_fresh false)with Some p=>p|None=>panLang.Skip end.
Definition msg_cont:=match msg_node with DecCall _ _ _ _ c=>c|_=>panLang.Skip end.
Fixpoint stores_of(p:prog 64):list(N*exp 64):=match p with
|Seq(panLang.Store(Op asm.Add[Var Local x;panLang.Const c])e)r=>if bool_decide(x=strlit "m") then(w2n c,e)::stores_of r else[]
|_=>[] end.
Fixpoint seq_stores(l:list(N*exp 64))(k:prog 64):prog 64:=match l with[]=>k|(o,e)::r=>Seq(m_store o e)(seq_stores r k)end.
Definition msg_store_list:=Eval vm_compute in stores_of msg_cont.
Example msg_node_shape:msg_node=DecCall(strlit "m")One(strlit "msg_new")[]msg_cont.
Proof. vm_compute;reflexivity. Qed.
Example msg_cont_shape:msg_cont=seq_stores msg_store_list aa_node.
Proof. vm_compute;reflexivity. Qed.
Example msg_store_offsets:forallb(fun x=>fst x<?176)msg_store_list=true.
Proof. vm_compute;reflexivity. Qed.
Example msg_sponge_keys:forallb(fun k=>keeps_key k sponge_allow msg_node)(map strlit ["keccak_st";"keccak_pad"])=true.
Proof. vm_compute;reflexivity. Qed.

Lemma seq_stores_walk {F}l k root(st0 s:state 64 F)site mv:
caller_path process_message_binding invoke_message site(seq_stores l k)s ->reached root st0(seq_stores l k)s ->mapped s ->
FLOOKUP(locals s)(strlit "m")=Some(ValWord mv) ->(forall o e,List.In(o,e)l ->w2n mv+o<dimword 64) ->
exists t,caller_path process_message_binding invoke_message site k t /\reached root st0 k t /\
(forall c,w2n c<w2n mv ->memory t c=memory s c) /\locals t=locals s /\globals t=globals s /\memaddrs t=memaddrs s /\be t=be s /\code t=code s.
Proof.
revert s;induction l as[|[o e]r IH];intros s P Q Ms Lm Fit.
- exists s;split;[exact P|split;[exact Q|repeat split]].
- cbn[seq_stores]in P,Q.
destruct(path_seq_r _ _ _ _ _ _ _ _ Q P eq_refl)as(x & E & P' & Q').
destruct(m_store_low s x o e mv Ms E Lm(Fit o e(or_introl eq_refl)))as(K & L & G & D & B & C).
destruct(IH x P' Q' ltac:(split;[rewrite C;exact(proj1 Ms)|rewrite D;exact(proj2 Ms)])ltac:(rewrite L;exact Lm)
ltac:(intros o' e' In;exact(Fit o' e'(or_intror In))))as(t & Pt & Qt & Kt & Lt & Gt & Dt & Bt & Ct).
exists t;split;[exact Pt|split;[exact Qt|split;[intros c Lc;rewrite(Kt c Lc);exact(K c Lc)|repeat split;congruence]]].
Qed.

(* the aa constructor from any frozen state at the aa binding *)
Lemma aa_constructor_at {F}(m sn:state 64 F)h0 bo arr pl rows n bs cells site:
heap_ptr_at m h0 ->transaction_request_invariant bo arr pl rows n bs cells m ->
mapped sn ->be sn=be m ->frozen bo arr pl rows n bs cells m h0 sn ->(forall hp,heap_ptr_at sn hp ->aligned 3 hp=true) ->
(forall hp,heap_ptr_at sn hp ->sourceBase<=w2n hp) ->
caller_path process_message_binding invoke_message site aa_node sn ->
exists s1 tab stop,caller_path process_message_binding invoke_message site aa_cont s1 /\child_run aa_node sn aa_cont s1 /\
FLOOKUP(locals s1)(strlit "aa")=Some(ValWord tab) /\created_table s1 tab stop 20 24 /\heap_ptr_at sn tab /\
frozen bo arr pl rows n bs cells m h0 s1 /\mapped s1 /\be s1=be m /\
(forall y,y<>strlit "aa" ->FLOOKUP(locals s1)y=FLOOKUP(locals sn)y) /\
(forall x,w2n x+8<=w2n tab ->memory s1 x=memory sn x).
Proof.
intros H0 Im Ms Bs Ps Al Base R.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 sn Ms Bs Ps)as Cs.
pose proof Cs as(_ & _ & (tab & Tab & Lo & Hi) & _).
rewrite aa_node_shape in R.
inversion R as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path];subst;
try(vm_compute in Mk;discriminate Mk).
assert(Fn:FLOOKUP guest_table(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(function_body guestFn_htab_new,One)))
by(vm_compute;reflexivity).
pose proof Enter as(vs & Args & Look & _);cbn[constructor_operands extra.OPT_MMAP eval]in Args;injection Args as <-.
pose proof Look as Look';unfold lookup_code in Look';rewrite(proj1 Ms),Fn in Look';destruct(_ && _)%bool in Look';[injection Look' as Body Loc Shape;subst|discriminate Look'].
lazymatch type of Ev with evaluate(_,?ent)=_=>
destruct(returned_record_constructor ent mid tab 20 24 32 _ Ms Tab(Base tab Tab)Hi(Al tab Tab)ltac:(vm_compute;reflexivity)
ltac:(unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(unfold has_word;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Ev)as(-> & stop & Created) end.
assert(Af:allocator_site(strlit "htab_new")=true)by(vm_compute;reflexivity).
destruct(allocator_effect sn mid _ _ _ _ _ _ tab Af Ms Enter Ev Tab Hi)as(Grow & Low & Keys).
destruct(evaluate_invariants _ _ _ _ Ev)as(_ & _ & Byte & _).
assert(Pm:frozen bo arr pl rows n bs cells m h0 mid).
{ apply frozen_of_core;apply(frozen_step bo arr pl rows n bs cells m h0 Im H0 sn mid tab Cs Tab);[| |exact Grow|exact Low|exact Keys].
- exact(mapped_preserved _ _ _ _ Ev(Ms:mapped(set_locals _(dec_clock sn)))).
- rewrite Byte;exact Bs. }
exists(set_var(strlit "aa")(ValWord tab)(set_locals(locals sn)mid)),tab,stop.
split;[exact Path|split;[rewrite aa_node_shape;eapply continuation_run;eassumption|split;[|split;[|split;[exact Tab|]]]]].
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity].
- exact Created.
- split;[apply(frozen_frame bo arr pl rows n bs cells m h0 mid);[reflexivity|exact Pm]|split].
+ exact(mapped_preserved _ _ _ _ Ev(Ms:mapped(set_locals _(dec_clock sn)))).
+ split;[cbn[set_var set_locals be];rewrite Byte;exact Bs|].
split;[|exact Low];intros y Ny;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|reflexivity].
Qed.

(* The warming tail composed from the msg_new binding: the frozen anchor is the state a at that binding (h0 = mv),
   sn is the later aa binding, and level2_walk, level3_keys and level4_suffix run from there. *)



(* warming_from_msg with KS and KK stated at the anchor a, transported to s1 *)


Definition seeded_recipient {F}(s:state 64 F)mv (valid:word 64->Prop):=
exists key,gas_cell s mv 24=panSem.Word key /\eval s(tx_load 152)=Some(ValWord key) /\valid key.
Definition warmed_recipient {F}(s:state 64 F)mv (valid:word 64->Prop):=
exists key,gas_cell s mv 24=panSem.Word key /\((key<>n2w 0 ->gas_cell s mv 32=panSem.Word key) /\(key=n2w 0 ->created_warm_key_range s mv mv)) /\valid key.



Definition warming_header_transfer {F}(a site:state 64 F)mv:=
forall field value,(field<=24 \/ field=40 \/ field=48) ->
(forall sn s1 tab,reached msg_node a aa_node sn ->child_run aa_node sn aa_cont s1 ->heap_ptr_at sn tab ->
gas_cell s1 mv field=value) ->gas_cell site mv field=value.
Definition warming_word_transfer {F}(a site:state 64 F)(mv:word 64):=
forall x,w2n sponge_frontier<=w2n x ->w2n x+8<=w2n mv ->
(forall u,reached msg_node a creation_branch u ->
FLOOKUP(locals u)(strlit "sender")=FLOOKUP(locals a)(strlit "sender") ->
(forall y,88<=w2n y ->w2n y+8<=w2n mv ->memory u y=memory a y) ->
creation_lookup_word u (clock site)x) ->memory site x=memory a x.














(* KS and KK on the actual allocation path: the sender and al_keys blocks end below the heap pointer at the msg_new binding. *)
Definition mark_bind(x f:string)(p:prog 64):=match p with DecCall k _ g _ _=>bool_decide(k=strlit x) && bool_decide(g=strlit f)|_=>false end.
Definition sender_node:=Eval vm_compute in match first_mark(mark_bind "sender" "alloc")(transaction_after_fresh false)with Some p=>p|None=>panLang.Skip end.
Definition keys_node:=Eval vm_compute in match first_mark(mark_bind "al_keys" "alloc")(transaction_after_fresh false)with Some p=>p|None=>panLang.Skip end.
Definition bind_cont(p:prog 64):=match p with DecCall _ _ _ _ c=>c|_=>panLang.Skip end.
Definition keys_size:exp 64:=Op asm.Add[Panop Mul[Var Local(strlit "nkeys");panLang.Const(n2w 52)];panLang.Const(n2w 8)].
Fixpoint spine_keeps(x:mlstring)(mk:prog 64->bool)(p:prog 64):bool:=if mk p then true else match p with
|Seq a b=>keeps_local x a && spine_keeps x mk b |Dec k _ _ b=>negb(bool_decide(k=x)) && spine_keeps x mk b
|DecCall k _ _ _ b=>negb(bool_decide(k=x)) && spine_keeps x mk b |_=>true end.
Example sender_node_shape:sender_node=DecCall(strlit "sender")One(strlit "alloc")[panLang.Const(n2w 24)](bind_cont sender_node).
Proof. vm_compute;reflexivity. Qed.
Example keys_node_shape:keys_node=DecCall(strlit "al_keys")One(strlit "alloc")[keys_size](bind_cont keys_node).
Proof. vm_compute;reflexivity. Qed.
Example alloc_observers:
forallb(excluded_entry mark_msg Qz5d5.writer_family)(functions guestAst)=true /\
forallb(excluded_entry(mark_bind "sender" "alloc")Qz5d5.writer_family)(functions guestAst)=true /\
forallb(excluded_entry(mark_bind "al_keys" "alloc")Qz5d5.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Example alloc_floor_checks:output_tail_floor_check(transaction_after_fresh false)=true /\
output_tail_floor_check(bind_cont sender_node)=true /\output_tail_floor_check(bind_cont keys_node)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Example alloc_locals_kept:spine_keeps(strlit "sender")mark_msg(bind_cont sender_node)=true /\
spine_keeps(strlit "al_keys")mark_msg(bind_cont keys_node)=true /\spine_keeps(strlit "nkeys")mark_msg(bind_cont keys_node)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Example alloc_first_marks:
first_mark(fun p=>mark_msg p || mark_bind "sender" "alloc" p)(transaction_after_fresh false)=Some sender_node /\
first_mark(fun p=>mark_msg p || mark_bind "al_keys" "alloc" p)(bind_cont sender_node)=Some keys_node.
Proof. vm_compute;split;reflexivity. Qed.
Example alloc_nodes_differ:mark_msg sender_node=false /\mark_msg keys_node=false /\mark_bind "sender" "alloc" msg_node=false /\
mark_bind "al_keys" "alloc" msg_node=false /\mark_msg msg_node=true /\mark_bind "sender" "alloc" sender_node=true /\mark_bind "al_keys" "alloc" keys_node=true.
Proof. vm_compute;repeat split. Qed.

Lemma caller_path_keeps {F}x mk target(u:state 64 F)p s:caller_path mk target u p s ->spine_keeps x mk p=true ->
FLOOKUP(locals u)x=FLOOKUP(locals s)x.
Proof.
induction 1 as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH];
intros K;[reflexivity| | |];cbn[spine_keeps]in K;rewrite Mk in K;apply andb_true_iff in K as(K1 & K2).
- rewrite(IH K2);apply set_var_key;intros E;subst k;rewrite(proj2(bool_decide_spec _)eq_refl)in K1;discriminate K1.
- rewrite(IH K2);exact(keeps_local_sound x(a,s)K1 None mid Ev(or_introl eq_refl)).
- rewrite(IH K2);rewrite set_var_key;[reflexivity|intros E;subst k;rewrite(proj2(bool_decide_spec _)eq_refl)in K1;discriminate K1].
Qed.
Lemma caller_path_split_gen {F}mk m2 target(u:state 64 F)p s:caller_path mk target u p s ->
caller_path(fun q=>mk q || m2 q)target u p s \/
exists nd sn,m2 nd=true /\caller_path(fun q=>mk q || m2 q)nd sn p s /\caller_path mk target u nd sn.
Proof.
induction 1 as[Mk|k sh e b s v Mk Ev Sh Path IH|a b s mid Mk Ev Path IH|k sh f args q s pc ls rt v mid Mk Enter Ev S1 S2 Path IH].
- left;apply at_mark;rewrite Mk;reflexivity.
- destruct(m2(Dec k sh e b))eqn:M2.
+ right;exists(Dec k sh e b),s;split;[exact M2|split;[apply at_mark;rewrite M2,orb_true_r;reflexivity|eapply after_dec;eassumption]].
+ destruct IH as[L|(nd & sn & An & L & R)];[left|right;exists nd,sn;split;[exact An|split;[|exact R]]];
eapply after_dec;try eassumption;rewrite Mk,M2;reflexivity.
- destruct(m2(Seq a b))eqn:M2.
+ right;exists(Seq a b),s;split;[exact M2|split;[apply at_mark;rewrite M2,orb_true_r;reflexivity|eapply after_seq;eassumption]].
+ destruct IH as[L|(nd & sn & An & L & R)];[left|right;exists nd,sn;split;[exact An|split;[|exact R]]];
eapply after_seq;try eassumption;rewrite Mk,M2;reflexivity.
- destruct(m2(DecCall k sh f args q))eqn:M2.
+ right;exists(DecCall k sh f args q),s;split;[exact M2|split;[apply at_mark;rewrite M2,orb_true_r;reflexivity|eapply after_bind;eassumption]].
+ destruct IH as[L|(nd & sn & An & L & R)];[left|right;exists nd,sn;split;[exact An|split;[|exact R]]];
eapply after_bind;try eassumption;rewrite Mk,M2;reflexivity.
Qed.

Theorem alloc_bounds_at_anchor {F}(mid a:state 64 F)h0 mv nk:
mapped mid ->heap_ptr_at mid h0 ->88<=w2n h0 ->w2n h0<=w2n heap_limit ->
caller_path mark_msg msg_node a(transaction_after_fresh false)mid ->heap_ptr_at a mv ->
FLOOKUP(locals a)(strlit "nkeys")=Some(ValWord nk) ->52*w2n nk+8<dimword 64 ->w2n nk<9223372036854775808 ->
(exists kv,FLOOKUP(locals a)(strlit "sender")=Some(ValWord kv) /\88<=w2n kv /\w2n kv+20<=w2n mv) /\
(exists akv nk',FLOOKUP(locals a)(strlit "al_keys")=Some(ValWord akv) /\FLOOKUP(locals a)(strlit "nkeys")=Some(ValWord nk') /\
w2n nk'<9223372036854775808 /\88<=w2n akv /\w2n akv+52*w2n nk'<=w2n mv).
Proof.
intros Mmid H0 G88 Lh P Ha Lnk Nfit Nb.
destruct alloc_observers as(Om & Os & Ok);destruct alloc_floor_checks as(Ff & Fs & Fk);destruct alloc_locals_kept as(Ks & Kk & Kn).
destruct alloc_first_marks as(F1 & F2);destruct alloc_nodes_differ as(D1 & D2 & D3 & D4 & D5 & D6 & D7).
assert(Init:pointer_property(above_floor(w2n h0))mid)by(exists h0;split;[exact H0|lia]).
change(w2n heap_limit)with 2952790016 in Lh.
(* the sender allocation *)
destruct(caller_path_split_gen mark_msg(mark_bind "sender" "alloc")msg_node a _ mid P)as[L|(nd & ss & An & Pss & Rest)].
{ exfalso;pose proof(caller_path_first _ _ _ _ _ L)as Fm;rewrite F1 in Fm.
pose proof(f_equal(option_map mark_msg)Fm)as G;vm_compute in G;discriminate G. }
pose proof(caller_path_first _ _ _ _ _ Pss)as Fm;rewrite F1 in Fm;injection Fm as <-.
pose proof(cut_path_reaches _ _ _ _ _ Pss)as Rss.
pose proof(path_mapped _ _ _ _ Mmid Rss)as Mss.
destruct(observed_output_floor(mark_bind "sender" "alloc")_ mid ss sender_node(w2n h0)Os(proj1 Mmid)Ff Init Rss D6)as(hs & Hs & Ls & Us).
rewrite sender_node_shape in Rest,Rss.
inversion Rest as[Mk|? ? ? ? ? ? Mk|? ? ? ? Mk|k sh f args q s pc ls rt v ms Mk Enter Ev S1 S2 Path];subst;
try(vm_compute in Mk;discriminate Mk).
destruct(alloc_call_frame ss ms _ _ _ _ _(proj1 Mss)Enter Ev)as(p & nb & Hp & Av & -> & _ & _ & _ & Csd & _ & Hn & Room & Lim).
cbn[extra.OPT_MMAP eval]in Av;injection Av as Enb;subst nb.
unfold heap_ptr_at in Hp;rewrite Hs in Hp;injection Hp as <-.
pose proof(Room Us)as Room';change(w2n(n2w 24:word 64))with 24 in Room';change(w2n heap_limit)with 2952790016 in Us.
change(w2n heap_limit)with 2952790016 in Lim.
set(ss':=set_var(strlit "sender")(ValWord hs)(set_locals(locals ss)ms))in *.
assert(Rss':reached(transaction_after_fresh false)mid(bind_cont sender_node)ss')
by(rewrite sender_node_shape;eapply reached_child;[exact Rss|eapply continuation_run;[eassumption|exact Ev|first[eassumption|reflexivity]..]]).
assert(Cs':code ss'=guest_table)by(unfold ss';cbn[set_var set_locals code];rewrite Csd;exact(proj1 Mss)).
assert(Init1:pointer_property(above_floor(w2n(heap_next hs(n2w 24))))ss')by(exists(heap_next hs(n2w 24));split;[exact Hn|change(w2n heap_limit)with 2952790016;lia]).
destruct(observed_output_floor mark_msg(bind_cont sender_node)ss' a msg_node _ Om Cs' Fs Init1(cut_path_reaches _ _ _ _ _ Path)D5)
as(ha & Ha1 & La1 & _).
unfold heap_ptr_at in Ha;rewrite Ha in Ha1;injection Ha1 as <-.
pose proof(caller_path_keeps _ _ _ _ _ _ Path Ks)as Lsa.
assert(Lss:FLOOKUP(locals ss')(strlit "sender")=Some(ValWord hs))
by(unfold ss';cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
split;[exists hs;split;[rewrite Lsa;exact Lss|split;lia]|].
(* the al_keys allocation *)
destruct(caller_path_split_gen mark_msg(mark_bind "al_keys" "alloc")msg_node a _ ss' Path)as[L2|(nd2 & sk & An2 & Pk & Rest2)].
{ exfalso;pose proof(caller_path_first _ _ _ _ _ L2)as Fm2;
change(first_mark(fun q=>mark_msg q || mark_bind "al_keys" "alloc" q)(bind_cont sender_node)=Some msg_node)in Fm2;rewrite F2 in Fm2.
pose proof(f_equal(option_map mark_msg)Fm2)as G;vm_compute in G;discriminate G. }
pose proof(caller_path_first _ _ _ _ _ Pk)as Fm2;
change(first_mark(fun q=>mark_msg q || mark_bind "al_keys" "alloc" q)(bind_cont sender_node)=Some nd2)in Fm2;rewrite F2 in Fm2;injection Fm2 as <-.
assert(Rk:reached(transaction_after_fresh false)mid keys_node sk)by exact(reached_trans _ _ _ _ _ _ Rss'(cut_path_reaches _ _ _ _ _ Pk)).
pose proof(path_mapped _ _ _ _ Mmid Rk)as Msk.
destruct(observed_output_floor(mark_bind "al_keys" "alloc")_ mid sk keys_node(w2n h0)Ok(proj1 Mmid)Ff Init Rk D7)as(hk & Hk & Lk & Uk).
rewrite keys_node_shape in Rest2.
inversion Rest2 as[Mk2|? ? ? ? ? ? Mk2|? ? ? ? Mk2|k2 sh2 f2 args2 q2 s2 pc2 ls2 rt2 v2 mk Mk2 Enter2 Ev2 S12 S22 Path2];subst;
try(vm_compute in Mk2;discriminate Mk2).
destruct(alloc_call_frame sk mk _ _ _ _ _(proj1 Msk)Enter2 Ev2)as(p2 & nb & Hp2 & Av2 & -> & _ & _ & _ & Cd2 & _ & Hn2 & Room2 & Lim2).
unfold heap_ptr_at in Hp2;rewrite Hk in Hp2;injection Hp2 as <-.
set(sk':=set_var(strlit "al_keys")(ValWord hk)(set_locals(locals sk)mk))in *.
pose proof(caller_path_keeps _ _ _ _ _ _ Path2 Kn)as Lnk2.
assert(Lnks:FLOOKUP(locals sk)(strlit "nkeys")=Some(ValWord nk)).
{ rewrite<-Lnk;rewrite Lnk2;unfold sk';rewrite set_var_key by discriminate;reflexivity. }
assert(Ek:eval sk keys_size=Some(ValWord(nk*n2w 52+(n2w 8+n2w 0))%w))by(cbn[keys_size eval extra.OPT_MMAP];rewrite Lnks;reflexivity).
cbn[extra.OPT_MMAP]in Av2;rewrite Ek in Av2;injection Av2 as Enb.
assert(Wn:w2n nb=w2n nk*52+8).
{ rewrite<-Enb,(proj1 WORD_ADD_0);rewrite<-(n2w_w2n nk)at 1;rewrite word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small by lia;reflexivity. }
pose proof(Room2 Uk)as Room2';change(w2n heap_limit)with 2952790016 in Uk.
change(w2n heap_limit)with 2952790016 in Lim2.
assert(Cs2:code sk'=guest_table)by(unfold sk';cbn[set_var set_locals code];rewrite Cd2;exact(proj1 Msk)).
assert(Init2:pointer_property(above_floor(w2n(heap_next hk nb)))sk')by(exists(heap_next hk nb);split;[exact Hn2|change(w2n heap_limit)with 2952790016;lia]).
destruct(observed_output_floor mark_msg(bind_cont keys_node)sk' a msg_node _ Om Cs2 Fk Init2(cut_path_reaches _ _ _ _ _ Path2)D5)
as(ha2 & Ha2 & La2 & _).
rewrite Ha in Ha2;injection Ha2 as <-.
pose proof(caller_path_keeps _ _ _ _ _ _ Path2 Kk)as Lak.
assert(Lks:FLOOKUP(locals sk')(strlit "al_keys")=Some(ValWord hk))
by(unfold sk';cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]).
exists hk,nk;split;[rewrite Lak;exact Lks|split;[exact Lnk|split;[exact Nb|split;lia]]].
Qed.


(* the warming tail with KS and KK derived on the transaction allocation path from the post-state_fresh_tx state mid *)
End Qz186a.

Module Qz186b.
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
Import SourceSemantics.
Import Qz1c Qz96 Qz1e.
Open Scope N_scope.
Local Opaque evaluate.
(** Each step of a successful multiword store has a mapped address. Its
    successor therefore fits in a machine word, even for an unknown shape. *)
Lemma mapped_stores_before (vs:list(word_lab 64)) dst mem mem' a:
mem_stores dst vs ordinaryDomain mem=Some mem' ->w2n a<w2n dst ->mem' a=mem a.
Proof.
revert dst mem;induction vs as[|v vs IH];intros dst mem Write Before;cbn [mem_stores]in Write;[injection Write as <-;reflexivity|].
unfold mem_store in Write;destruct(classical_dec _)as[Domain|]in Write;[|discriminate Write].
pose proof(ordinary_cell dst Domain)as(_ & Limit).
assert(Next:w2n(dst+byte.bytes_in_word)%w=w2n dst+8)by(change(w2n(dst+n2w 8)%w=w2n dst+8);apply frame_slot_offset;change(w2n dst+8<=33806089704)in Limit;change(w2n dst+8<18446744073709551616);lia).
rewrite(IH _ _ Write ltac:(rewrite Next;lia)),combin.APPLY_UPDATE_THM.
destruct(decide _)as[->|];[lia|reflexivity].
Qed.
Theorem mapped_store_effect_before {F}(s t:state 64 F) address rhs dst a r:
mapped s ->eval s address=Some(ValWord dst) ->w2n a<w2n dst ->
evaluate(Store address rhs,s)=(r,t) ->locals t=locals s /\globals t=globals s /\memory t a=memory s a.
Proof.
intros(_ & Dom) D Before Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite D in Run.
destruct(eval s rhs)as[v|]in Run;[|injection Run as _ <-;repeat split;reflexivity].
cbn [ValWord]in Run;rewrite Dom in Run;destruct(mem_stores dst (flatten v) ordinaryDomain (memory s))as[mem|]eqn:Write in Run;injection Run as _ <-;repeat split;try reflexivity.
exact(mapped_stores_before _ _ _ _ a Write Before).
Qed.
End Qz186b.

Module Qz186c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzd Qzc4 Qz8b Qz2c0 Qz12c Qz336 Qz9c Qz8e Qz5cc Qz5ce Qz5cf Qz1e3 Qzf Qz34f Qzc7 Qz1d0 Qzb.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz5d0 Qz96 Qz1a1 Qzb4 Qz9d Qzb0 Qz79.
Import Qz5db Qz8a Qz22 Qzb1 Qza8 Qz1d1 Qz76 Qz5cd Qz1e2 Qz1d4.
Import panProps.
Import Qz5e4 Qz8e.
Import SourceSemantics Parameters.
Import Qz1e Qz186b Qz1c Qz197 Qz5e5.
Local Opaque evaluate.
Lemma scalar_copy_destination {F}(s t:state 64 F) address source dst:
mapped s ->eval s address=Some(ValWord dst) ->
evaluate(panLang.Store address (panLang.Load One source),s)=(None,t) ->ordinaryDomain dst.
Proof.
intros [_ Dom] A Run;rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite A in Run.
destruct(eval s(panLang.Load One source))as[v|]eqn:R in Run;[|discriminate].
destruct(scalar_load_word _ _ _ R)as[w ->];cbn [flatten ValWord mem_stores]in Run.
unfold mem_store in Run;rewrite Dom in Run;destruct(classical_dec _)as[D|]in Run;[exact D|discriminate].
Qed.
Theorem mapped_address_row {F}(s t:state 64 F) array j a:
mapped s ->has_word s(strlit "al_addrs")array ->has_word s warm_index(n2w j) ->
w2n a<w2n array ->w2n array+(j+1)*8<dimword 64 ->
evaluate(address_row_body,s)=(None,t) ->
memory t a=memory s a /\w2n array+(j+2)*8<dimword 64 /\has_word t warm_index(n2w(j+1)).
Proof.
intros M A I Before Fit Run;pose proof Run as Orig;rewrite address_row_code in Run.
destruct(normal_decl _ _ _ _ _ _ Run)as(v & last & V & Body & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st) in * end.
destruct(seq_done _ _ _ _ Body)as(u & Put & Tail);destruct(seq_done _ _ _ _ Tail)as(z & Bump & Next).
destruct(assignment_state _ _ _ _ Bump)as(w & _ & ->);destruct(assignment_state _ _ _ _ Next)as(w2 & _ & ->).
assert(Ae:has_word en(strlit "al_addrs")array)by(apply bind_other;[discriminate|exact A]).
assert(Ie:has_word en warm_index(n2w j))by(apply bind_other;[discriminate|exact I]).
assert(Dst:eval en listed_address_slot=Some(ValWord(indexed_word array(n2w(j+1))8))).
{ cbn [listed_address_slot eval extra.OPT_MMAP];rewrite Ae,(increment_eval en _ _ _ Ie),word_add_n2w.
unfold indexed_word;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(array_slot_number array (j+1) Fit)as Offset.
pose proof(scalar_copy_destination en u _ _ _ M Dst Put)as D.
pose proof(ordinary_cell _ D)as(_ & Limit);rewrite Offset in Limit.
destruct(mapped_store_effect_before en u _ _ _ a None M Dst ltac:(rewrite Offset;lia) Put)as(_ & _ & Keep).
split;[exact Keep|split].
- change(w2n array+(j+1)*8+8<=33806089704)in Limit;change(w2n array+(j+2)*8<18446744073709551616);lia.
- pose proof(nested_stride_sound warm_index address_row_body 1 eq_refl s _ I)as Update;rewrite Orig in Update;rewrite word_add_n2w in Update;exact Update.
Qed.
Theorem mapped_address_loop {F} array a:forall j(s t:state 64 F),
mapped s ->has_word s(strlit "al_addrs")array ->has_word s warm_index(n2w j) ->
w2n a<w2n array ->w2n array+(j+1)*8<dimword 64 ->
evaluate(listed_address_loop,s)=(None,t) ->memory t a=memory s a.
Proof.
intros j s;remember(clock s)as fuel;revert j s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros j s -> t M A I Before Fit Run.
change(evaluate(While listed_address_guard address_row_body,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s listed_address_guard)as[[[w]| | ]|]in Run;try discriminate.
destruct(negb _)in Run;[|injection Run as <-;reflexivity].
destruct(clock s=?0)eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick].
destruct(evaluate(address_row_body,dec_clock s))as[[r|]u]eqn:Row in Run.
{ pose proof(byte_flow_sound address_row_body eq_refl _ _ _ Row)as Exit;destruct r;try discriminate;contradiction. }
destruct(mapped_address_row (dec_clock s) u array j a M A I Before Fit Row)as(Keep & Next & Iu).
assert(Au:has_word u(strlit "al_addrs")array)by(unfold has_word;rewrite(Qz8e.framed_sound (strlit "al_addrs") address_row_body eq_refl _ _ _ Row Logic.I);exact A).
pose proof(evaluate_clock _ _ _ _ Row)as Dec;change(clock u<=clock s-1)in Dec.
rewrite(IH(clock u) ltac:(lia) (j+1) u eq_refl t (mapped_preserved _ _ _ _ Row M) Au Iu Before ltac:(replace(j+1+1)with(j+2)by lia;exact Next) Run);exact Keep.
Qed.
Import Qz5e9 Qz351.
Theorem mapped_address_builder {F}(s t:state 64 F)array a:
mapped s ->has_word s(strlit "al_addrs")array ->w2n a<w2n array ->
follows_route address_copy_path address_output_builder s after_listed_rows t ->
memory t a=memory s a.
Proof.
intros M A Before Path;rewrite address_builder_code in Path.
destruct Path as(q & u & [= <-] & Edge & q2 & v & [= <-] & D1 & q3 & w & [= <-] & D2 & q4 & z & [= <-] & Loop & _ & ->).
inversion Edge;subst.
match goal with E:evaluate(first_address_store,s)=(None,u) |- _=>pose proof E as Put end.
destruct(mapped_store_effect_before s u (Var Local(strlit "al_addrs")) _ array a None M A Before Put)as(Lu & _ & Keep).
pose proof(ordinary_cell _ (scalar_copy_destination s u (Var Local(strlit "al_addrs")) _ array M A Put))as(_ & Limit).
pose proof(mapped_preserved _ _ _ _ Put M)as Mu.
inversion D1;subst;match goal with E:eval _ (panLang.Const _) = Some _ |- _ =>cbn [eval] in E;injection E as <- end.
inversion D2;subst;match goal with E:eval _ (panLang.Const _) = Some _ |- _ =>cbn [eval] in E;injection E as <- end.
inversion Loop;subst.
lazymatch goal with E:evaluate(listed_address_loop,?st)=(None,?last) |- _ =>
assert(Ptr:has_word st(strlit "al_addrs")array)by(apply bind_other;[discriminate|apply bind_other;[discriminate|unfold has_word;rewrite Lu;exact A]]);
rewrite(mapped_address_loop array a 0 st last Mu Ptr (bind_same _ _ _) Before ltac:(change(w2n array+8<18446744073709551616);change(w2n array+8<=33806089704)in Limit;lia) E);exact Keep end.
Qed.
End Qz186c.

Module Qz186d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qzd Qzc4 Qz8b Qz2c0 Qz12c Qz336 Qz9c Qz8e Qz5cc Qz5ce Qz5cf Qz1e3 Qzf Qz34f Qzc7 Qz1d0 Qzb.
Open Scope N_scope.

Import lemmas.
Import asm.
Import Qz5d0 Qz96 Qz1a1 Qzb4 Qz9d Qzb0 Qz79.
Import Qz5db Qz8a Qz22 Qzb1 Qza8 Qz1d1 Qz76 Qz5cd Qz1e2 Qz1d4.
Import panProps.
Import Qz5e4 Qz8e.
Import SourceSemantics Parameters.
Import Qz1e Qz186b Qz1c Qz197 Qz5e5.
Local Opaque evaluate.

Import Qz186c Qz1036 Qz1033 Qz102a Qz1029 Qz1d0.
Definition listed_cursor {F}(s:state 64 F)array:=
mapped s /\ has_word s(strlit "al_addrs")array /\ exists j,has_word s warm_index(n2w j) /\
w2n array+(j+1)*8<dimword 64.
Lemma listed_cursor_progress {F}(s t:state 64 F)array (a:word 64):
w2n a<w2n array ->listed_cursor s array ->evaluate(address_row_body,s)=(None,t) ->listed_cursor t array.
Proof.
intros Low(M & A & j & I & Fit) Row.
destruct(mapped_address_row s t array j a M A I Low Fit Row)as(_ & Next & J).
split;[exact(mapped_preserved _ _ _ _ Row M)|split].
- unfold has_word;rewrite(Qz8e.framed_sound (strlit "al_addrs") address_row_body eq_refl _ _ _ Row Logic.I);exact A.
- exists(j+1);split;[exact J|replace(j+1+1)with(j+2)by lia;exact Next].
Qed.
Local Lemma no_store_after_copy {F}(s u:state 64 F):
~lreach(Seq address_count_bump bump_index)s listed_address_store u.
Proof.
intro At;destruct(lreach_seq _ _ _ _ _ At)as[(Bad & _)|[Left|(v & _ & Right)]];[discriminate Bad| |].
all:match goal with P:lreach _ _ _ _ |- _=>destruct(lreach_first _ _ _ _ P)as[(Bad & _)|(q & w & Edge & _)];[discriminate Bad|inversion Edge]end.
Qed.
Theorem listed_store_cursor {F}(s u:state 64 F)array (a:word 64):
w2n a<w2n array ->listed_cursor s array ->lreach listed_address_loop s listed_address_store u ->
exists dst,eval u listed_address_slot=Some(ValWord dst) /\w2n array<=w2n dst.
Proof.
intros Low Init At.
change(lreach(While listed_address_guard address_row_body)s listed_address_store u)in At.
assert(Step:forall(x y:state 64 F) r w,listed_cursor x array ->eval x listed_address_guard=Some(ValWord w) ->
w<>n2w 0 ->clock x<>0 ->evaluate(address_row_body,dec_clock x)=(r,y) ->
(r=None \/r=Some panSem.Continue) ->listed_cursor y array).
{ intros x y r w Cur _ _ _ Row [->| ->].
- exact(listed_cursor_progress (dec_clock x)y array a Low Cur Row).
- exfalso;exact(byte_flow_sound address_row_body eq_refl _ _ _ Row). }
destruct(lreach_while _ _ _ _ _ _ Init Step At)as[(Bad & _)|(x & w & (M & A & j & I & Fit) & G & Nz & Row)];[discriminate Bad|].
rewrite address_row_code in Row.
destruct(lreach_dec _ _ _ _ _ _ _ Row)as[(Bad & _)|(acc & _ & Body)];[discriminate Bad|].
destruct(lreach_seq _ _ _ _ _ Body)as[(Bad & _)|[Here|(z & _ & After)]];[discriminate Bad| |exfalso;exact(no_store_after_copy _ _ After)].
destruct(lreach_first _ _ _ _ Here)as[(_ & ->)|(q & y & Edge & _)];[|inversion Edge].
set(en:=set_var (strlit "acc")acc(dec_clock x)).
assert(Ae:has_word en(strlit "al_addrs")array)by(apply bind_other;[discriminate|exact A]).
assert(Ie:has_word en warm_index(n2w j))by(apply bind_other;[discriminate|exact I]).
exists(indexed_word array(n2w(j+1))8);split.
- change(eval en listed_address_slot=Some(ValWord(indexed_word array(n2w(j+1))8)));cbn[listed_address_slot eval extra.OPT_MMAP];rewrite Ae,(increment_eval en _ _ _ Ie),word_add_n2w.
unfold indexed_word;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity.
- rewrite(array_slot_number _ _ Fit);lia.
Qed.
End Qz186d.

Module Qz186e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import Qz1d0 Qz1dd Qz1029 Qz1e Qzf Qz9b Qzb Qz197 Qz1e3 Qz30f Qz102a Qz1c Qz186c Qz186d Qz5e9 Qz1a0 Qz2ef Qzc93 Qz174f Qz342 Qz1d1 Qz10e2 Qz7d2 Qz1d6 Qz9d Qzb0 Qz1033 Qzc0 Qz5db Qz5e5 Qz8e Qz509 Qz1db Qz1758.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qz180f Qz1800 Qz17ff Qz17f4 Qzffe Qz2e3 Qz1db Qz1758 Qz157b Qz5d8 Qz310 Qz33f Qz248 Qze0d Qz150c Qz489 Qz5d5 Qz5d6 Qz432 Qz1000 Qz5db Qz255 Qz5cf Qz5ce Qz24e Qz2e9 Qz7b4 Qz180e Qz1755.
Local Abbreviation body:=(before_mark process_message_binding(transaction_after_fresh false)).
Definition listed_write(p:prog 64):=match p with
|Store(Op _ [Var Local k;_])_=>bool_decide(k=strlit "al_addrs")|_=>false end.
Definition cut_builder:=before_mark process_message_binding address_output_builder.
Definition after_rows:=before_mark process_message_binding after_listed_rows.
Local Example cut_builder_code:cut_builder=
Seq first_address_store(Dec(strlit "nkeys") One(panLang.Const(n2w 0))(Dec warm_index One(panLang.Const(n2w 0))(Seq listed_address_loop after_rows))).
Proof. reflexivity. Qed.
Local Example cut_after_rows:collect_sites listed_write after_rows=[].
Proof. reflexivity. Qed.
Local Example cut_binding:exists args,binding_before_sites(bind_key(strlit "al_addrs"))listed_write body=
Some(DecCall(strlit "al_addrs") One(strlit "alloc")args cut_builder).
Proof. eexists;reflexivity. Qed.
Local Example clean_listed:forallb(excluded_entry listed_write Qz1800.clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma cut_store_destination {F}(en u:state 64 F)array (a:word 64):
mapped en ->has_word en(strlit "al_addrs")array ->w2n a<w2n array ->
lreach cut_builder en listed_address_store u ->
exists dst,eval u listed_address_slot=Some(ValWord dst) /\w2n array<=w2n dst.
Proof.
intros M A Low At;rewrite cut_builder_code in At.
destruct(lreach_seq _ _ _ _ _ At)as[(Bad & _)|[Left|(v & Put & Rest)]];[discriminate Bad| |].
{ destruct(lreach_first _ _ _ _ Left)as[(Bad & _)|(q & w & Edge & _)];[discriminate Bad|inversion Edge]. }
pose proof(scalar_copy_destination en v (Var Local(strlit "al_addrs")) _ array M A Put)as D.
pose proof(ordinary_cell _ D)as(_ & Limit);pose proof(mapped_preserved _ _ _ _ Put M)as Mv.
destruct(lreach_dec _ _ _ _ _ _ _ Rest)as[(Bad & _)|(nkeys & V & Rest1)];[discriminate Bad|].
cbn[eval]in V;injection V as <-.
destruct(lreach_dec _ _ _ _ _ _ _ Rest1)as[(Bad & _)|(idx & V & Rest2)];[discriminate Bad|].
cbn[eval]in V;injection V as <-.
destruct(lreach_seq _ _ _ _ _ Rest2)as[(Bad & _)|[Loop|(z & _ & Tail)]];[discriminate Bad| |].
- eapply(listed_store_cursor _ _ array a Low);[|exact Loop].
split;[exact Mv|split].
+ apply bind_other;[discriminate|apply bind_other;[discriminate|unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Put));exact A]].
+ exists 0;split;[apply bind_same|change(w2n array+8<=33806089704)in Limit;change(w2n array+8<18446744073709551616);lia].
- pose proof(ProofBatch0073.Qz174f.selected_lexical_site _ _ _ _ listed_write Tail eq_refl)as InTail.
rewrite cut_after_rows in InTail;contradiction.
Qed.

Local Lemma listed_lexical {F}(m u:state 64 F):code m=guest_table ->
reached body m listed_address_store u ->lreach body m listed_address_store u.
Proof.
intros Cm R;destruct(activation_split _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Cm;induction Rp;[exact clean_root|].
exact(exclusion_step no_mark clean clean_calls _ _ _ _(path_code _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst [[tag [k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(path_code _ _ Cm _ _ Rp)as Cs.
pose proof(excluded_body listed_write clean clean_listed s f args b ls rt Cs Enter Cl)as Eb.
pose proof(excluded_reach listed_write clean clean_listed b(set_locals ls(dec_clock s))_ _ Cs Eb(lreach_reached _ _ _ _ Lb))as Mk.
discriminate Mk.
Qed.
Theorem listed_store_above {F}(m u:state 64 F)h0 (a:word 64):
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->w2n a<w2n h0 ->
reached body m listed_address_store u ->
exists dst,eval u listed_address_slot=Some(ValWord dst) /\w2n h0<=w2n dst.
Proof.
intros M H Lim Low Site.
pose proof(listed_lexical m u (proj1 M) Site)as Lex.
destruct cut_binding as(args & B).
destruct(binding_before_sites_sound _ _ _ _ m u _ B Lex eq_refl)as(mid & Before & Rest).
pose proof(lreach_reached _ _ _ _(caller_path_lexical _ _ _ _ _ Before))as At.
pose proof(path_mapped _ _ _ _ M At)as Mm.
destruct(observed_output_floor tracked_observer body m mid _ (w2n h0)tracked_observer_checked (proj1 M)
body_floor_checked ltac:(exists h0;split;[exact H|lia]) At eq_refl)as(hp & Heap & Lo & Hi).
destruct(lreach_deccall _ _ _ _ _ _ _ _ Rest)as[(Bad & _)|(pc & ls & rt & val & last & Enter & Run & Sh & Tail)];[discriminate Bad|].
pose proof(tracked_return mid last (strlit "alloc") args pc ls rt val hp (proj1 Mm) eq_refl Enter Run Heap)as ->.
set(en:=set_var(strlit "al_addrs")(ValWord hp)(set_locals(locals mid)last))in *.
assert(Me:mapped en)by(exact(mapped_preserved _ _ _ _ Run Mm)).
destruct(cut_store_destination en u hp a Me ltac:(apply bind_same) ltac:(lia) Tail)as(dst & Val & Range).
exists dst;split;[exact Val|lia].
Qed.

Theorem ordinary_listed_store {F}(m:state 64 F)h0 bo arr pl rows n bs cells:
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->
transaction_request_invariant bo arr pl rows n bs cells m ->
preserves_phrase (before_mark mark_aa(transaction_after_fresh false)) m
(frozen bo arr pl rows n bs cells m h0)listed_address_store.
Proof.
intros M H Lim Im u r t At Live Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(Qze0d.reached_byte_order _ _ _ _ At)as Bu.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Live)as Core.
pose proof(reached_aa_store m _ _ u At)as Site.
unfold listed_address_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval u listed_address_slot)as[[[dst]| | ]|]eqn:A in Run;
destruct(eval u (panLang.Load One(increment(strlit "acc")(n2w 0))))as[value|]in Run;
try solve[injection Run as _ <-;exact Live].
rewrite(proj2 Mu)in Run;destruct(mem_stores _ _ _ _)as[mem|]eqn:W in Run;injection Run as _ <-;[|exact Live].
apply frozen_of_core;apply(frozen_step_low bo arr pl rows n bs cells m h0 Im H u _ Core);[exact Mu|exact Bu|reflexivity|].
intros a Low;destruct(listed_store_above m u h0 a M H Lim Low Site)as(d & E & Range).
change(eval u listed_address_slot=Some(ValWord dst))in A;rewrite A in E;injection E as <-.
exact(Qzc0.stores_above _ _ _ _ _ Range W a Low).
Qed.
End Qz186e.

Module Qz186f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz208 Qz3ce Qz351 Qz509.
Import Qzc8f Qzc94 Qzc8e Qzc91 Qz150c Qz1e3 Qz70 Qz34e Qza14 Qza0 Qz30c.
Import Qz7ca Qz1812 Qz1865 Qz1757 Qz1755 Qz1866 Qz1754 Qz150d.
Import Qz5f6 Qz17f4 Qz186a Qz1800 Qz1dd Qz17ff Qz180f Qz2e3 Qz30f Qz17f5 Qz1758 Qz186e Qz489 Qz505 Qz1d1 Qz157f Qz17f3 Qz1810 Qze0d Qz143a Qz24e.
Definition environment_message_cut:=Eval vm_compute in before_mark mark_msg environment_allocation.
Definition environment_message_sites:=Eval vm_compute in spine_sites prefix_leaf mark_msg environment_message_cut.
Definition environment_store q:=match q with panLang.Store a _=>fresh_target a || listed_write q|_=>false end.
Definition environment_writer f:=allocator_site f || bool_decide(f=strlit "memcpy") || bool_decide(f=strlit "keccak256").
Example checked_environment_message_spine:
forallb(piece_ok prefix_leaf (fun f=>prefix_reader f || environment_writer f))(spine_pieces mark_msg environment_message_cut)=true /\
forallb(fun q=>negb(residual_leaf q) || environment_store q)environment_message_sites=true /\
first_mark mark_msg environment_allocation=Some msg_node.
Proof. vm_compute;repeat split;reflexivity. Qed.

Section Environment.
Context {F:Type}(start e:state 64 F)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Variable h:word 64.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells e h).
Local Abbreviation inv:=(transaction_request_invariant bo arr pl rows n bs cells).
Theorem environment_message_frozen a:
mapped start ->(exists c,cells c) ->reached Qz15.entry_call start environment_allocation e ->
caller_path mark_msg msg_node a environment_allocation e ->inv e ->heap_ptr_at e h ->w2n h<=w2n heap_limit ->
(forall q,List.In q environment_message_sites ->environment_store q=true ->preserves_phrase environment_message_cut e P q) ->
(forall q f args,List.In q environment_message_sites ->(f=strlit "memcpy" \/ f=strlit "keccak256") ->
calls_here q f args ->preserves_invocation environment_message_cut e P q f args) ->P a.
Proof.
intros M Cells At Path Ie H0 Limit Stores Writers.
pose proof(path_mapped _ _ _ _ M At)as Mm.
destruct checked_environment_message_spine as(Check & Only & _).
assert(Ok:spine_ok environment_message_cut e P mark_msg environment_message_cut).
{ apply(spine_check_sound environment_message_cut e P (frozen_same bo arr pl rows n bs cells e h)
prefix_leaf _ mark_msg _ Check).
- intros q In Leaf;unfold prefix_leaf in Leaf;destruct(arithmetic_read_only prefix_reader q)eqn:Ro.
+ intros u r v A Pu E _;apply(frozen_same bo arr pl rows n bs cells e h u v);[|exact Pu].
exact(arithmetic_read_only_sound prefix_reader prefix_read_env q Ro u v r(path_code _ _(proj1 Mm)_ _ A)E).
+ apply(Stores q In);apply List.forallb_forall with(x:=q)in Only;[|exact In];cbn beta in Only;cbn [orb] in Leaf;rewrite Leaf in Only;exact Only.
- intros q f args In Cal Here;cbn beta in Cal;destruct(prefix_reader f)eqn:Rd.
+ intros u b ls rt r v A Pu(vs & Args & Look & Tick)E _.
pose proof(path_code _ _(proj1 Mm)_ _ A)as Cu;rewrite Cu in Look.
apply(frozen_same bo arr pl rows n bs cells e h u v);[|exact Pu].
exact(prefix_read_env f Rd vs b ls rt Look(set_locals ls(dec_clock u))v r Cu E).
+ unfold environment_writer in Cal;destruct(allocator_site f)eqn:Alloc.
* intros u b ls rt r t Rloc Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm Rloc)as Mu.
pose proof(reached_byte_order _ _ _ _ Rloc)as Bu.
assert(Family:List.In f factory_names).
{ unfold allocator_site in Alloc;repeat rewrite Bool.orb_true_iff in Alloc;rewrite !bool_decide_spec in Alloc.
destruct Alloc as[[[->| ->]| ->]| ->];cbn[factory_names map List.In];tauto. }
destruct(factory_returns u t f args b ls rt r(proj1 Mu)Family Enter Run Flow)as(ret & ->).
pose proof(frozen_core_at bo arr pl rows n bs cells e h u Mu Bu Pu)as Cu.
pose proof Cu as(_ & _ & (hu & Hu & _ & Hi) & _).
destruct(allocator_effect u t f args b ls rt ret hu Alloc Mu Enter Run Hu Hi)as(Grow & Low & Keys).
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
apply frozen_of_core;apply(frozen_step bo arr pl rows n bs cells e h Ie H0 u t hu Cu Hu);[| |exact Grow|exact Low|exact Keys].
-- exact(mapped_preserved _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
-- rewrite Byte;exact Bu.
* apply(Writers q f args In);[|exact Here];cbn in Cal;apply Bool.orb_true_iff in Cal;rewrite !bool_decide_spec in Cal;exact Cal. }
apply(cut_path_preserves_head environment_message_cut e P mark_msg (frozen_frame bo arr pl rows n bs cells e h)
(fun _ _ _ _ _=>eq_refl)(fun _ _ _=>eq_refl)(fun _ _ _ _ _ _=>eq_refl) msg_node a _ e Path (reached_root _ _) Ok).
apply frozen_of_core;split;[exact Mm|split;[reflexivity|split;[exists h;split;[exact H0|lia]|split]]];intros;reflexivity.
Qed.


End Environment.
End Qz186f.

Module Qz1870.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz208 Qz3ce Qz351 Qz509.
Import Qzc8f Qzc94 Qzc8e Qzc91 Qz150c Qz1e3 Qz70 Qz34e Qza14 Qza0 Qz30c.
Import Qz7ca Qz1812 Qz1865 Qz1757 Qz1755 Qz1866 Qz1754 Qz150d.
Import Qz5f6 Qz17f4 Qz186a Qz1800 Qz1dd Qz17ff Qz180f Qz2e3 Qz30f Qz17f5 Qz1758 Qz186e Qz489 Qz505 Qz1d1 Qz157f Qz17f3 Qz1810 Qze0d Qz143a Qz24e.
Import alignment.
Import Qz186f Qz96 Qz1029 Qz953 Qz7d2 Qz5d5 Qz5d6 Qz5d4 Qz7b4 Qz248 Qz24e Qzc0 Qz1df Qz9b Qzb0 Qz2e9 Qze82 Qz5dc Qz489 Qz78e Qz785.
Local Abbreviation body:=environment_message_cut.
Example environment_clean_root:excludes_site no_mark clean body=true.
Proof. vm_compute;reflexivity. Qed.
Example environment_floor_checked:output_tail_floor_check body=true.
Proof. vm_compute;reflexivity. Qed.
Example environment_fresh_checked:fr [] body=true.
Proof. vm_compute;reflexivity. Qed.
Section Stores.
Context {F:Type}(m:state 64 F)(h0:word 64).
Hypothesis Cm:code m=guest_table.
Hypothesis H0:heap_ptr_at m h0.
Hypothesis L0:w2n h0<=w2n heap_limit.

Lemma fresh_store_in_root a v u:reached body m(panLang.Store a v)u ->fresh_target a=true ->lreach body m(panLang.Store a v)u.
Proof.
intros R Ft;destruct(activation_split _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Cm;induction Rp;[exact environment_clean_root|].
exact(exclusion_step no_mark clean clean_calls _ _ _ _(path_code _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst [[tag [k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(path_code _ _ Cm _ _ Rp)as Cs.
pose proof(excluded_body fresh_mark clean clean_fresh s f args b ls rt Cs Enter Cl)as Eb.
pose proof(excluded_reach fresh_mark clean clean_fresh b(set_locals ls(dec_clock s))_ _ Cs Eb(lreach_reached _ _ _ _ Lb))as Mk.
cbn[fresh_mark]in Mk;congruence.
Qed.

Lemma fresh_store_base a v u:reached body m(panLang.Store a v)u ->fresh_target a=true ->
exists dst,eval u a=Some(ValWord dst) /\w2n h0<=w2n dst.
Proof.
intros R Ft;pose proof(fresh_store_in_root a v u R Ft)as Lr.
assert(HA:forall y sh f args tl(s:state 64 F),lreach body m(DecCall y sh f args tl)s ->tracked_alloc f=true ->
exists hp,heap_ptr_at s hp /\w2n h0<=w2n hp<=w2n heap_limit).
{ intros y sh f args tl s Ls Tf.
destruct(observed_output_floor tracked_observer body m s(DecCall y sh f args tl)(w2n h0)tracked_observer_checked Cm
environment_floor_checked ltac:(exists h0;split;[exact H0|split;[lia|exact L0]])(lreach_reached _ _ _ _ Ls)Tf)as(hp & Hp & Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(fresh_sound body m(w2n h0)Cm HA [] _ u environment_fresh_checked(fun x I=>match I with end)Lr)as(env & Fq & Ok).
cbn[fr]in Fq;rewrite Ft in Fq;cbn[negb orb]in Fq.
destruct(fresh_addr_inv env a Fq)as[(x & -> & In)|(x & w & -> & In & Fc)].
- destruct(Ok _ In)as(p & Lp & Span);exists p;split;[cbn[eval];exact Lp|lia].
- destruct(Ok _ In)as(p & Lp & Lo & Hi).
assert(Off:fixed_offset x(Op asm.Add[Var Local x;panLang.Const w])=Some(w2n w))
by(cbn[fixed_offset];destruct(decide(x=x))as[_|N];[reflexivity|contradiction N;reflexivity]).
exists(p+n2w(w2n w))%w;split;[exact(fixed_address x _ _ u p Off Lp)|].
rewrite frame_slot_offset;[lia|change(w2n heap_limit)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia].
Qed.

Local Abbreviation P:=(fun bo arr pl rows n bs cells=>frozen bo arr pl rows n bs cells m h0).
Lemma frozen_fresh_store bo arr pl rows n bs cells a v:
mapped m ->transaction_request_invariant bo arr pl rows n bs cells m ->
fresh_target a=true ->preserves_phrase body m(frozen bo arr pl rows n bs cells m h0)(panLang.Store a v).
Proof.
intros Mm Im Ft u r t At Pu Run _.
pose proof(path_mapped _ _ _ _ Mm At)as Mu.
pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(fresh_store_base a v u At Ft)as(dst & A & Lo).
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(eval u v)as[val|];[|injection Run as _ <-;exact Pu].
cbn[ValWord]in Run;rewrite(proj2 Mu)in Run.
destruct(mem_stores _ _ _ _)as[mem|]eqn:W;injection Run as _ <-;[|exact Pu].
apply frozen_of_core;apply(frozen_step_low bo arr pl rows n bs cells m h0 Im H0 u _ Cu);[exact Mu|exact Bu|reflexivity|].
intros a0 Low;exact(stores_above _ _ _ _ _ Lo W a0 Low).
Qed.
End Stores.
End Qz1870.

Module Qz1871.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qz9b Qzc4 Qz12c Qz1a0 Qzf Qzd Qzb Qz1e Qz2ef Qz15 Qz1d0 Qz3d5 Qz1e2 Qzc7 Qz99 Qzaf Qz3d0 Qzbfe Qzb5.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.
Import Qz208 Qz3ce Qz351 Qz509.
Import Qzc8f Qzc94 Qzc8e Qzc91 Qz150c Qz1e3 Qz70 Qz34e Qza14 Qza0 Qz30c.
Import Qz7ca Qz1812 Qz1865 Qz1757 Qz1755 Qz1866 Qz1754 Qz150d.
Import Qz5f6 Qz17f4 Qz186a Qz1800 Qz1dd Qz17ff Qz180f Qz2e3 Qz30f Qz17f5 Qz1758 Qz186e Qz489 Qz505 Qz1d1 Qz157f Qz17f3 Qz1810 Qze0d Qz143a Qz24e.
Import alignment.
Import Qz186f Qz96.
Import Qz17ff Qz1800 Qz17f4 Qz17f5 Qz1758 Qz17fe Qz1029 Qz953 Qz7d2 Qz5d5 Qz5d6 Qz5d4 Qz7b4 Qz248 Qz24e Qzc0 Qz1df Qz9b Qzb0 Qz2e9 Qze82 Qz5dc Qz489 Qz78e Qz785 Qz257 Qz10b3 Qz14b3 Qz3c6 Qz422 Qz424 Qz647 Qz428 Qz180b Qz13b Qzd5 Qz45e Qz11.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qz180c Qz1870 Qz17fe Qz150d.
Local Abbreviation body:=environment_message_cut.
Example sponge_keys_kept:forallb(fun k=>forallb(Qz257.entry_ok k sponge_allow)(functions guestAst) &&
keeps_key k sponge_allow body)(map strlit ["keccak_st";"keccak_pad"])=true.
Proof. vm_compute;reflexivity. Qed.
Example call_clean_root:excludes_site no_mark call_clean body=true.
Proof. vm_compute;reflexivity. Qed.
Example body_writers_tracked:fw [] body=true.
Proof. vm_compute;reflexivity. Qed.
Section Sites.
Context {F:Type}(m:state 64 F)(h0:word 64).
Hypothesis Cm:code m=guest_table.
Hypothesis H0:heap_ptr_at m h0.
Hypothesis L0:w2n h0<=w2n heap_limit.

Lemma writer_call_in_root q u:reached body m q u ->call_mark q=true ->lreach body m q u.
Proof.
intros R Mk;destruct(activation_split _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark call_clean p=true).
{ clear -Rp Cm;induction Rp;[exact call_clean_root|].
exact(exclusion_step no_mark call_clean call_clean_calls _ _ _ _(path_code _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:call_clean f=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst [[tag [k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(path_code _ _ Cm _ _ Rp)as Cs.
pose proof(excluded_body call_mark call_clean call_clean_marks s f args b ls rt Cs Enter Cl)as Eb.
pose proof(excluded_reach call_mark call_clean call_clean_marks b(set_locals ls(dec_clock s))_ _ Cs Eb(lreach_reached _ _ _ _ Lb))as Mk'.
congruence.
Qed.

Lemma writer_dest_fresh q f args u x:reached body m q u ->calls_here q f args ->dest_base f args=Some x ->memb x call_names=true ->
exists p,FLOOKUP(locals u)x=Some(ValWord p) /\w2n h0<=w2n p<=w2n heap_limit.
Proof.
intros R Here Db Mx.
assert(Mk:call_mark q=true)by(destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[call_mark];rewrite Db;exact Mx).
pose proof(writer_call_in_root q u R Mk)as Lr.
assert(HA:forall y sh f args tl(s:state 64 F),lreach body m(DecCall y sh f args tl)s ->tracked_alloc f=true ->
exists hp,heap_ptr_at s hp /\w2n h0<=w2n hp<=w2n heap_limit).
{ intros y sh f0 args0 tl s Ls Tf.
destruct(observed_output_floor tracked_observer body m s(DecCall y sh f0 args0 tl)(w2n h0)tracked_observer_checked Cm
environment_floor_checked ltac:(exists h0;split;[exact H0|split;[lia|exact L0]])(lreach_reached _ _ _ _ Ls)Tf)as(hp & Hp & Span).
exists hp;split;[exact Hp|exact Span]. }
destruct(writer_sound body m(w2n h0)Cm HA [] q u body_writers_tracked(fun x I=>match I with end)Lr)as(env & Fq & Ok).
assert(D:dest_ok env f args=true).
{ destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];cbn[fw]in Fq;apply andb_true_iff in Fq;tauto. }
unfold dest_ok in D;rewrite Db,Mx in D;cbn[negb orb]in D.
unfold memb in D;apply existsb_exists in D as(k & In & E);apply bool_decide_spec in E;subst k.
exact(Ok x In).
Qed.

End Sites.
Section FrozenWriters.
Context {F:Type}(m:state 64 F)(h0:word 64)(bo arr pl rows n bs:word 64)(cells:word 64->Prop).
Hypothesis Mm:mapped m.
Hypothesis H0:heap_ptr_at m h0.
Hypothesis L0:w2n h0<=w2n heap_limit.
Hypothesis Im:transaction_request_invariant bo arr pl rows n bs cells m.
Hypothesis Sponge:forall c a,cells c ->catalog_read_word m h0 bs pl rows n bo arr c a ->w2n sponge_frontier<=w2n a.
Variables (st pad:word 64).
Hypothesis Layout:keccak_scratch_layout m st pad sponge_frontier.
Local Abbreviation P:=(frozen bo arr pl rows n bs cells m h0).
Local Abbreviation R:=(fun a=>exists c,cells c /\catalog_read_word m h0 bs pl rows n bo arr c a).
Lemma read_below a:R a ->w2n a+8<=w2n h0.
Proof. intros(c & Hc & Rd);exact(frozen_below bo arr pl rows n bs cells m h0 Im H0 c a Hc Rd). Qed.
Lemma read_above a:R a ->w2n sponge_frontier<=w2n a.
Proof. intros(c & Hc & Rd);exact(Sponge c a Hc Rd). Qed.

(* The sponge globals at every state reached from the cut body are those of m. *)
Lemma reached_sponge q u:reached body m q u ->keccak_scratch_layout u st pad sponge_frontier.
Proof.
intros At;pose proof sponge_keys_kept as K;cbn[map forallb]in K;repeat rewrite Bool.andb_true_iff in K.
destruct K as((Cs & Bs) & (Cp & Bp) & _).
destruct(reached_keeps_key _ _ Cs body m q u(proj1 Mm)Bs At)as(_ & Gs).
destruct(reached_keeps_key _ _ Cp body m q u(proj1 Mm)Bp At)as(_ & Gp).
destruct Layout as(Ks & Kp & Rest);split;[rewrite Gs;exact Ks|split;[rewrite Gp;exact Kp|exact Rest]].
Qed.

(* The memcpy destinations into al_keys: the access-list index premise, kept explicit. *)
Definition memcpy_index_ok q args:=forall u,reached body m q u ->forall vs dv nv,extra.OPT_MMAP(eval u)args=Some vs ->
nth_error vs 0=Some(ValWord dv) ->nth_error vs 2=Some(ValWord nv) ->
(forall d rest x ak,args=d::rest ->exp_base d=Some x ->FLOOKUP(locals u)x=Some(ValWord ak) ->w2n ak<=w2n dv) /\
w2n dv+w2n nv<=dimword 64 /\w2n nv+32<dimword 64.

Lemma frozen_memcpy_site q args:site_shape q=true ->calls_here q(strlit "memcpy")args ->memcpy_index_ok q args ->
preserves_invocation body m P q(strlit "memcpy")args.
Proof.
intros In Here Idx u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu;pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(writer_returns u t(strlit "memcpy")args b ls rt r(proj1 Mu)ltac:(cbn[fresh_writers map List.In];tauto)Enter Run Flow)as(ret & ->).
pose proof(proj1(writer_site_shape q _ args In Here)eq_refl)as Sh.
destruct args as[|d rest];[discriminate Sh|];unfold memcpy_shape in Sh;destruct(exp_base d)as[x|]eqn:Ex;[|discriminate Sh].
assert(Db:dest_base(strlit "memcpy")(d::rest)=Some x)by(unfold dest_base;rewrite(proj2(bool_decide_spec _)eq_refl);exact Ex).
destruct(writer_dest_fresh m h0(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p & Lx & Lo & Hi).
pose proof(memcpy_keep u t(d::rest)b ls rt ret(w2n h0)(proj1 Mu)Enter
ltac:(intros vs dv nv Av D0 N2;destruct(Idx u At vs dv nv Av D0 N2)as(Base & Room & Fit);
split;[pose proof(Base d rest x p eq_refl Ex Lx);lia|exact(conj Room Fit)])Run)as Keep.
assert(Fn:FLOOKUP guest_table(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(function_body guestFn_memcpy,One)))
by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & L & _);rewrite(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L)in Run.
pose proof(writer_keys hash_member _ guestFn_memcpy u t ls _(proj1 Mu)memcpy_keys Run)as K.
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
apply frozen_of_core;apply(frozen_step_reads m h0 bo arr pl rows n bs cells u t Cu).
- exact(mapped_preserved _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
- rewrite Byte;exact Bu.
- destruct Cu as(_ & _ & (top & Top & Span) & _);exists top;split;[unfold heap_ptr_at;rewrite(K _(or_introl eq_refl));exact Top|exact Span].
- intros a Ra;exact(Keep a(read_below a Ra)).
- intros k Kin;exact(K k(or_intror Kin)).
Qed.

Lemma frozen_keccak_site q args:site_shape q=true ->calls_here q(strlit "keccak256")args ->
preserves_invocation body m P q(strlit "keccak256")args.
Proof.
intros In Here u b ls rt r t At Pu Enter Run Flow.
pose proof(path_mapped _ _ _ _ Mm At)as Mu;pose proof(reached_byte_order _ _ _ _ At)as Bu.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Cu.
destruct(writer_returns u t(strlit "keccak256")args b ls rt r(proj1 Mu)ltac:(cbn[fresh_writers map List.In];tauto)Enter Run Flow)as(ret & ->).
pose proof(proj2(writer_site_shape q _ args In Here)(or_introl eq_refl))as Sh.
destruct args as[|a1[|a2[|a3[|a4 rest]]]];try discriminate Sh;destruct a3 as[|[] x| | | | | | | | | | | | | |];try discriminate Sh.
assert(Db:dest_base(strlit "keccak256")[a1;a2;Var Local x]=Some x)by(vm_compute;reflexivity).
destruct(writer_dest_fresh m h0(proj1 Mm)H0 L0 q _ _ u x At Here Db Sh)as(p & Lx & Lo & Hi).
pose proof(reached_sponge q u At)as(Ks & Kp & As & Ap & Sp1 & Sp2).
change(w2n sponge_frontier)with 2701132496 in Sp2.
pose proof(keccak_keep u t _ b ls rt ret st pad R(proj1 Mu)Enter Ks Kp As Ap
ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)
ltac:(intros a Ra;pose proof(read_above a Ra)as Ab;change(w2n sponge_frontier)with 2701132496 in Ab;lia)
ltac:(intros vs o Av N2;rewrite(out_dest u x a1 a2 p vs o Lx Av N2);
split;[change(w2n heap_limit)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia|intros a Ra;pose proof(read_below a Ra);lia])
Run)as Keep.
assert(Fn:FLOOKUP guest_table(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(function_body guestFn_keccak256,One)))
by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & L & _);rewrite(mapped_body _ _ _ _ _ _ _ _ _(proj1 Mu)Fn L)in Run.
pose proof(writer_keys hash_member _ guestFn_keccak256 u t ls _(proj1 Mu)keccak_keys Run)as K.
destruct(evaluate_invariants _ _ _ _ Run)as(_ & _ & Byte & _).
apply frozen_of_core;apply(frozen_step_reads m h0 bo arr pl rows n bs cells u t Cu).
- exact(mapped_preserved _ _ _ _ Run(Mu:mapped(set_locals ls(dec_clock u)))).
- rewrite Byte;exact Bu.
- destruct Cu as(_ & _ & (top & Top & Span) & _);exists top;split;[unfold heap_ptr_at;rewrite(K _(or_introl eq_refl));exact Top|exact Span].
- exact Keep.
- intros k Kin;exact(K k(or_intror Kin)).
Qed.

End FrozenWriters.
End Qz1871.

Module Qz1872.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import Qz1d0 Qz1dd Qz1029 Qz1e Qzf Qz9b Qzb Qz197 Qz1e3 Qz30f Qz102a Qz1c Qz186c Qz186d Qz5e9 Qz1a0 Qz2ef Qzc93 Qz174f Qz342 Qz1d1 Qz10e2 Qz7d2 Qz1d6 Qz9d Qzb0 Qz1033 Qzc0 Qz5db Qz5e5 Qz8e Qz509 Qz1db Qz1758.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Import Qz180f Qz1800 Qz17ff Qz17f4 Qzffe Qz2e3 Qz1db Qz1758 Qz157b Qz5d8 Qz310 Qz33f Qz248 Qze0d Qz150c Qz489 Qz5d5 Qz5d6 Qz432 Qz1000 Qz5db Qz255 Qz5cf Qz5ce Qz24e Qz2e9 Qz7b4 Qz180e Qz1755.
Import Qz186f Qz1870 Qz186a Qz5f6 Qz186e.
Local Abbreviation body:=environment_message_cut.
Definition cut_builder:=before_mark mark_msg address_output_builder.
Definition after_rows:=before_mark mark_msg after_listed_rows.
Local Example cut_builder_code:cut_builder=
Seq first_address_store(Dec(strlit "nkeys") One(panLang.Const(n2w 0))(Dec warm_index One(panLang.Const(n2w 0))(Seq listed_address_loop after_rows))).
Proof. reflexivity. Qed.
Local Example cut_after_rows:collect_sites listed_write after_rows=[].
Proof. reflexivity. Qed.
Local Example cut_binding:exists args,binding_before_sites(bind_key(strlit "al_addrs"))listed_write body=
Some(DecCall(strlit "al_addrs") One(strlit "alloc")args cut_builder).
Proof. eexists;reflexivity. Qed.
Local Example clean_listed:forallb(excluded_entry listed_write Qz1800.clean)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Lemma cut_store_destination {F}(en u:state 64 F)array (a:word 64):
mapped en ->has_word en(strlit "al_addrs")array ->w2n a<w2n array ->
lreach cut_builder en listed_address_store u ->
exists dst,eval u listed_address_slot=Some(ValWord dst) /\w2n array<=w2n dst.
Proof.
intros M A Low At;rewrite cut_builder_code in At.
destruct(lreach_seq _ _ _ _ _ At)as[(Bad & _)|[Left|(v & Put & Rest)]];[discriminate Bad| |].
{ destruct(lreach_first _ _ _ _ Left)as[(Bad & _)|(q & w & Edge & _)];[discriminate Bad|inversion Edge]. }
pose proof(scalar_copy_destination en v (Var Local(strlit "al_addrs")) _ array M A Put)as D.
pose proof(ordinary_cell _ D)as(_ & Limit);pose proof(mapped_preserved _ _ _ _ Put M)as Mv.
destruct(lreach_dec _ _ _ _ _ _ _ Rest)as[(Bad & _)|(nkeys & V & Rest1)];[discriminate Bad|].
cbn[eval]in V;injection V as <-.
destruct(lreach_dec _ _ _ _ _ _ _ Rest1)as[(Bad & _)|(idx & V & Rest2)];[discriminate Bad|].
cbn[eval]in V;injection V as <-.
destruct(lreach_seq _ _ _ _ _ Rest2)as[(Bad & _)|[Loop|(z & _ & Tail)]];[discriminate Bad| |].
- eapply(listed_store_cursor _ _ array a Low);[|exact Loop].
split;[exact Mv|split].
+ apply bind_other;[discriminate|apply bind_other;[discriminate|unfold has_word;rewrite(proj1(store_keeps_bindings _ _ _ _ Put));exact A]].
+ exists 0;split;[apply bind_same|change(w2n array+8<=33806089704)in Limit;change(w2n array+8<18446744073709551616);lia].
- pose proof(ProofBatch0073.Qz174f.selected_lexical_site _ _ _ _ listed_write Tail eq_refl)as InTail.
rewrite cut_after_rows in InTail;contradiction.
Qed.

Local Lemma listed_lexical {F}(m u:state 64 F):code m=guest_table ->
reached body m listed_address_store u ->lreach body m listed_address_store u.
Proof.
intros Cm R;destruct(activation_split _ _ _ _ R)as[Lr|(p & s & f & args & b & ls & rt & Rp & Here & Enter & Lb)];[exact Lr|exfalso].
assert(Cp:excludes_site no_mark clean p=true).
{ clear -Rp Cm;induction Rp;[exact environment_clean_root|].
exact(exclusion_step no_mark clean clean_calls _ _ _ _(path_code _ _ Cm _ _ Rp)H IHRp). }
assert(Cl:clean f=true).
{ destruct p;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];cbn[excludes_site no_mark negb andb]in Cp;
try(apply andb_true_iff in Cp;tauto).
destruct o as[[dst [[tag [k h]]|]]|];try exact Cp;apply andb_true_iff in Cp;tauto. }
pose proof(path_code _ _ Cm _ _ Rp)as Cs.
pose proof(excluded_body listed_write clean clean_listed s f args b ls rt Cs Enter Cl)as Eb.
pose proof(excluded_reach listed_write clean clean_listed b(set_locals ls(dec_clock s))_ _ Cs Eb(lreach_reached _ _ _ _ Lb))as Mk.
discriminate Mk.
Qed.
Theorem listed_store_above {F}(m u:state 64 F)h0 (a:word 64):
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->w2n a<w2n h0 ->
reached body m listed_address_store u ->
exists dst,eval u listed_address_slot=Some(ValWord dst) /\w2n h0<=w2n dst.
Proof.
intros M H Lim Low Site.
pose proof(listed_lexical m u (proj1 M) Site)as Lex.
destruct cut_binding as(args & B).
destruct(binding_before_sites_sound _ _ _ _ m u _ B Lex eq_refl)as(mid & Before & Rest).
pose proof(lreach_reached _ _ _ _(caller_path_lexical _ _ _ _ _ Before))as At.
pose proof(path_mapped _ _ _ _ M At)as Mm.
destruct(observed_output_floor tracked_observer body m mid _ (w2n h0)tracked_observer_checked (proj1 M)
environment_floor_checked ltac:(exists h0;split;[exact H|lia]) At eq_refl)as(hp & Heap & Lo & Hi).
destruct(lreach_deccall _ _ _ _ _ _ _ _ Rest)as[(Bad & _)|(pc & ls & rt & val & last & Enter & Run & Sh & Tail)];[discriminate Bad|].
pose proof(tracked_return mid last (strlit "alloc") args pc ls rt val hp (proj1 Mm) eq_refl Enter Run Heap)as ->.
set(en:=set_var(strlit "al_addrs")(ValWord hp)(set_locals(locals mid)last))in *.
assert(Me:mapped en)by(exact(mapped_preserved _ _ _ _ Run Mm)).
destruct(cut_store_destination en u hp a Me ltac:(apply bind_same) ltac:(lia) Tail)as(dst & Val & Range).
exists dst;split;[exact Val|lia].
Qed.

Theorem ordinary_listed_store {F}(m:state 64 F)h0 bo arr pl rows n bs cells:
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->
transaction_request_invariant bo arr pl rows n bs cells m ->
preserves_phrase body m
(frozen bo arr pl rows n bs cells m h0)listed_address_store.
Proof.
intros M H Lim Im u r t At Live Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(Qze0d.reached_byte_order _ _ _ _ At)as Bu.
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Live)as Core.
pose proof At as Site.
unfold listed_address_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval u listed_address_slot)as[[[dst]| | ]|]eqn:A in Run;
destruct(eval u (panLang.Load One(increment(strlit "acc")(n2w 0))))as[value|]in Run;
try solve[injection Run as _ <-;exact Live].
rewrite(proj2 Mu)in Run;destruct(mem_stores _ _ _ _)as[mem|]eqn:W in Run;injection Run as _ <-;[|exact Live].
apply frozen_of_core;apply(frozen_step_low bo arr pl rows n bs cells m h0 Im H u _ Core);[exact Mu|exact Bu|reflexivity|].
intros a Low;destruct(listed_store_above m u h0 a M H Lim Low Site)as(d & E & Range).
change(eval u listed_address_slot=Some(ValWord dst))in A;rewrite A in E;injection E as <-.
exact(Qzc0.stores_above _ _ _ _ _ Range W a Low).
Qed.

Example remaining_environment_store:
filter(fun q=>environment_store q && negb(fresh_mark q)) environment_message_sites=[listed_address_store].
Proof. vm_compute;reflexivity. Qed.
Theorem environment_stores {F}(m:state 64 F)h bo arr pl rows n bs cells:
mapped m ->heap_ptr_at m h ->w2n h<=w2n heap_limit ->transaction_request_invariant bo arr pl rows n bs cells m ->
forall q,List.In q environment_message_sites ->environment_store q=true ->
preserves_phrase body m(frozen bo arr pl rows n bs cells m h)q.
Proof.
intros M H L I q Member Store;destruct(fresh_mark q)eqn:Fresh.
- destruct q;try discriminate Fresh;exact(Qz1870.frozen_fresh_store m h (proj1 M) H L bo arr pl rows n bs cells _ _ M I Fresh).
- assert(Only:List.In q (filter(fun q=>environment_store q && negb(fresh_mark q))environment_message_sites)).
{ apply filter_In;split;[exact Member|rewrite Store,Fresh;reflexivity]. }
rewrite remaining_environment_store in Only;destruct Only as[<-|[]];exact(ordinary_listed_store m h bo arr pl rows n bs cells M H L I).
Qed.
End Qz1872.

Module Qz1873.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qz432 Qz8b.
Import Qz5d0 Qz5da Qz5ca.


Import Qz5db Qz2ef.
Import Qz5dc Qz5e3.
Import Qz5e8 Qz5e7 Qz3c6 Qz428 Qz422 Qz424 Qz429 Qz5e9 Qz1ba.
Import Qz5ea Qz11 Qz22 Qz5de Qz137.
Import Qz5f0 Qz45e.
Import Qz20 Qz19d Qz96 Qzb Qzb1.
Import asm.
Import Qz5f1 Qz5f2 Qz8a Qz2f5 Qz5e4.
Import Qz5f3 Qz5f4 Qz1029 Qz5cd Qz1036 Qz102a Qz1033 Qz342 Qz174f Qz180c Qz1800 Qz157f Qz180d Qz180e Qzffe Qz8e Qz197.
Import Qz157b Qz1db Qz180f Qz17f4 Qz1758 Qz15 Qz150d Qz1755 Qz7d2 Qz1a0 Qz10e2 Qzc93 Qz1810 Qz489.
Import Qz1811 Qz186f Qz1870 Qz1871 Qz1872 Qz186a Qz5f6.
Local Abbreviation body:=environment_message_cut.
Definition cut_key_tail:=before_mark mark_msg key_allocation_tail.
Definition cut_key_fields:=before_mark mark_msg fields_after_key_copies.
Example copy_binding:exists args,binding_before_sites(bind_key(strlit "al_keys"))key_copy_leaf body=
Some(DecCall(strlit "al_keys") One(strlit "alloc")args cut_key_tail).
Proof. eexists;reflexivity. Qed.
Example cut_key_shape:cut_key_tail=Dec(strlit "k")One(panLang.Const(n2w 0))
(Seq(panLang.Assign Local(strlit "i")(panLang.Const(n2w 0)))(Seq(While key_outer_guard key_outer_body)cut_key_fields)).
Proof. reflexivity. Qed.
Example cut_key_end:collect_sites key_copy_leaf cut_key_fields=[].
Proof. reflexivity. Qed.
Lemma installed_copy_site {F}(en u:state 64 F)keys high:
mapped en ->has_word en(strlit "al_keys")keys ->w2n keys<=w2n heap_limit ->lreach cut_key_tail en(copy_site high)u ->
exists k,has_word u(strlit "al_keys")keys /\has_word u(strlit "k")(n2w k) /\key_cursor_room keys k.
Proof.
intros M A Fit At;rewrite cut_key_shape in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Bad & _)|(k & V & Rest)];[destruct high;discriminate Bad|].
cbn[eval]in V;injection V as <-.
destruct(lreach_seq _ _ _ _ _ Rest)as[(Bad & _)|[Left|(mid & SetI & After)]];[destruct high;discriminate Bad| |].
{ pose proof(copy_leaf_in _ _ _ _ Left)as Bad;change(List.In(copy_site high)[])in Bad;contradiction. }
destruct(assignment_state _ _ _ _ SetI)as(iv & _ & ->).
destruct(lreach_seq _ _ _ _ _ After)as[(Bad & _)|[Loop|(z & _ & Tail)]];[destruct high;discriminate Bad| |].
- eapply(copy_outer_site en _ u keys high);[|exact Loop].
split;[exact M|split;[apply bind_other;[discriminate|apply bind_other;[discriminate|exact A]]|split]].
+ exists 0;split;[apply bind_other;[discriminate|apply bind_same]|unfold key_cursor_room;change heapEnd with 33806089704;change(w2n heap_limit)with 2952790016 in Fit;lia].
+ reflexivity.
- pose proof(copy_leaf_in _ _ _ _ Tail)as Bad;rewrite cut_key_end in Bad;contradiction.
Qed.
Theorem reached_copy_cursor {F}(m u:state 64 F)h0 high:
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->reached body m(copy_site high)u ->
exists keys k,has_word u(strlit "al_keys")keys /\has_word u(strlit "k")(n2w k) /\key_cursor_room keys k.
Proof.
intros M H Lim At.
assert(Mark:call_mark(copy_site high)=true)by(destruct high;reflexivity).
pose proof(writer_call_in_root m(proj1 M)(copy_site high)u At Mark)as Lex.
destruct copy_binding as(args & B).
destruct(binding_before_sites_sound _ _ _ _ m u _ B Lex ltac:(destruct high;reflexivity))as(mid & Before & Rest).
pose proof(lreach_reached _ _ _ _(caller_path_lexical _ _ _ _ _ Before))as Access.
pose proof(path_mapped _ _ _ _ M Access)as Mm.
destruct(observed_output_floor tracked_observer body m mid _ (w2n h0)tracked_observer_checked (proj1 M)
environment_floor_checked ltac:(exists h0;split;[exact H|lia]) Access eq_refl)as(keys & Ptr & _ & Fit).
destruct(lreach_deccall _ _ _ _ _ _ _ _ Rest)as[(Bad & _)|(pc & ls & rt & val & last & Enter & Run & _ & Tail)];[destruct high;discriminate Bad|].
pose proof(tracked_return mid last (strlit "alloc") args pc ls rt val keys (proj1 Mm) eq_refl Enter Run Ptr)as ->.
exists keys;apply(installed_copy_site (set_var(strlit "al_keys")(ValWord keys)(set_locals(locals mid)last))u keys high);[exact(mapped_preserved _ _ _ _ Run Mm)|apply bind_same|exact Fit|exact Tail].
Qed.

Example ordinary_copy_sites:filter memcpy_site environment_message_sites=[copy_site false;copy_site true].
Proof. vm_compute;reflexivity. Qed.
Theorem ordinary_copy_indices {F}(m:state 64 F)h0 q args:
mapped m ->heap_ptr_at m h0 ->w2n h0<=w2n heap_limit ->List.In q environment_message_sites ->calls_here q(strlit "memcpy")args ->
Qz1871.memcpy_index_ok m q args.
Proof.
intros M H Lim In Here.
assert(On:memcpy_site q=true)by(destruct q;cbn[calls_here]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
assert(E:List.In q(filter memcpy_site environment_message_sites))by(apply filter_In;auto).
rewrite ordinary_copy_sites in E;assert(P:exists high,q=copy_site high)by(destruct E as[<-|[<-|[]]];[exists false|exists true];reflexivity).
destruct P as(high & ->);assert(A:args=copy_args high)by(destruct high;exact(eq_sym(proj2 Here))).
subst args;intros u Site vs dv nv V A N;destruct(reached_copy_cursor m u h0 high M H Lim Site)as(keys & k & Keys & K & Room).
exact(copy_bounds_from_cursor u keys k high vs dv nv Keys K Room V A N).
Qed.

Import Qz17fe Qz1756 Qz1755 Qz17f4 Qz17ff Qz17f3 Qze0d.
Example environment_shapes:forallb site_shape environment_message_sites=true.
Proof. vm_compute;reflexivity. Qed.
Theorem environment_message_frozen_frame {F}(start e a:state 64 F)h bo arr pl rows n bs cells st pad:
mapped start ->reached Qz15.entry_call start environment_allocation e ->caller_path mark_msg msg_node a environment_allocation e ->
heap_ptr_at e h ->w2n h<=w2n heap_limit ->(exists c,cells c) ->
transaction_request_invariant bo arr pl rows n bs cells e ->
(forall c x,cells c ->catalog_read_word e h bs pl rows n bo arr c x ->w2n sponge_frontier<=w2n x) ->
keccak_scratch_layout e st pad sponge_frontier ->frozen bo arr pl rows n bs cells e h a.
Proof.
intros M At Path H L Cells Ie Sp Lay;pose proof(path_mapped _ _ _ _ M At)as Me.
apply(environment_message_frozen start e bo arr pl rows n bs cells h a M Cells At Path Ie H L).
- exact(environment_stores e h bo arr pl rows n bs cells Me H L Ie).
- intros q f args Member [->| ->] Here;pose proof environment_shapes as Good;apply List.forallb_forall with(x:=q) in Good;try exact Member.
+ exact(Qz1871.frozen_memcpy_site e h bo arr pl rows n bs cells Me H L Ie q args Good Here
(ordinary_copy_indices e h q args Me H L Member Here)).
+ exact(Qz1871.frozen_keccak_site e h bo arr pl rows n bs cells Me H L Ie Sp st pad Lay q args Good Here).
Qed.
End Qz1873.

Module Qz1874.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz14d4 Qz13fc Qz14fe Qz14fd Qz14ff Qz150a Qz150b Qz1459 Qzd71 Qzc9d Qzca8 Qz3ce Qz1d0 Qz1a0 Qz96 Qz45f Qz30c Qz7ca Qza0 Qz9d9 Qz9d Qz45e Qz1e Qz15 Qzf Qzd Qz1dd Qz2ef Qz7cd Qz9b Qzaf Qz957 Qz257 Qz84f Qzd39 Qz432 Qzd16 Qza07 Qzd0b.
Open Scope N_scope.

Import Qz819 Qzc4 Qz12c Qz150d Qz17f6 Qz17f7.

Import Qz17f8 Qz1d4 Qz1006 Qz1755 Qz17fa Qzfff Qz78e.

Import Qz17fc Qzd16 Qza07 Qzd6a.
Import Qz17fb Qzc42 Qza0c Qza12 Qz1457 Qz1448 Qzd78 Qzd7e Qz848 Qzc45 Qz84d Qz1509 Qz13fc.
Import Qz17fd Qzd7b Qz145a Qzf0f Qz14ff.
Import Qz17fe Qz180e.
Import Qz1861 Qz1459 Qz150a Qz849.
Definition block_header_floor {F}(s:state 64 F)bs low:=
forall row tab,List.In row(block_rows++[account_index_table]) ->
gas_cell s bs(record_offset row)=Word tab ->low<=w2n tab.
Lemma bound_row_header {F}(s:state 64 F)bs rows items low:
List.Forall2(represents_block_row s bs)rows items ->
(forall row tab,List.In row rows ->gas_cell s bs(record_offset row)=Word tab ->low<=w2n tab) ->
forall item,List.In item items ->low<=w2n(table_address item).
Proof.
intros P;induction P as[|row item more rest (Slot & _) Rel IH];intros Bound q In;[contradiction|].
destruct In as[<-|Next];[apply(Bound row _ (or_introl eq_refl)(proj2 Slot))|].
apply IH;[intros r t Member;apply(Bound r t (or_intror Member))|exact Next].
Qed.
Theorem prefix_catalog_read_floor {F}(s:state 64 F)hp bs pl rows n bo arr cell low:
heap_ptr_at s hp ->prior_withdrawal_catalog s bo arr pl rows n bs cell ->
low<=w2n pl ->w2n bs<=w2n bo ->block_header_floor s bs low ->
forall dst,catalog_read_word s hp bs pl rows n bo arr cell dst ->low<=w2n dst.
Proof.
intros Hp C Pl Bs Headers dst Read.
pose proof C as((_ & _ & PEnd & _) & (idx & h & key & log0 & hdr & tab0 & _ & _ & _ & _ & _ & _ & _ & Gap & Out & _) & Idx & _).
pose proof Idx as(hh & log & buf & items & r & Old & _ & _ & _ & _ & _ & Rows & Group & _ & _ & Key & _ & Order & Ready & _).
unfold heap_ptr_at in Old;rewrite Hp in Old;injection Old as <-.
destruct Out as(_ & BoEnd & _).
assert(PlFit:w2n pl+64<dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BoFit:w2n bo+72<dimword 64)by(pose proof(w2n_lt arr);lia).
destruct Read as[off Off|off Off|a Inside|q b len a R Seg Inside Owner|dir parts records zones floor b len a Directory Views Address Floor Protected Piece Inside].
- destruct Off as[->| ->];rewrite frame_slot_offset by lia;lia.
- destruct Off as[->| ->];rewrite frame_slot_offset by lia;lia.
- unfold contained_word in Inside;lia.
- pose proof(instance_segment_after_header s hp q R b len Seg)as Bound;unfold contained_word in Inside.
assert(L:low<=w2n(table_address q));[|lia].
destruct Owner as[(j & k & its & Gr & Rw & In)|[Name|(tab & arrays & Slot & ->)]].
+ exact(bound_row_header s bs _ _ low Rw Headers q In).
+ rewrite Key in Name;injection Name as E;rewrite <-E;lia.
+ apply(Headers account_index_table tab);[apply in_or_app;right;now left|exact Slot].
- pose proof(catalog_read_piece_floor s hp dir parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Directory))))) Address b len Piece);unfold contained_word in Inside;lia.
Qed.
Import Qz84b Qzc44 Qzd73 Qz114a Qz15 Qzcf9 Qz7ca Qz30c Qz2ef Qz1e3 Qz26 Qz459 Qz1dd Qz1864.




Lemma header_floor_frame {F}(s t:state 64 F)bs low:
(forall off,off+8<=80 ->gas_cell t bs off=gas_cell s bs off) ->
block_header_floor s bs low ->block_header_floor t bs low.
Proof.
intros Keep Floor r tab In Slot;apply(Floor r tab In);rewrite <-Keep;[exact Slot|].
apply in_app_or in In as[Old|[<-|[]]];[exact(planned_offsets _ _ block_rows_checked _ Old)|reflexivity].
Qed.
End Qz1874.

Module Qz1875.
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
Import Qz15 Qz1d0 Qz248 Qz459 Qz1e Qz5ef Qz45e Qz45d Qz428 Qz462 Qz45c Qz45a Qz16e4 Qz102e Qz16e5 Qz351 Qz509 Qzb Qzf Qzd Qzb0 Qz9b Qz2e9 Qzc7 Qz2ef.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Qz11 Qz7a5 Qz7a6 Qz8a6 Qz2be Qzff8 Qz432 Qz633 Qz30f Qz5d7 Qz5d6 Qz306 Qz26 Qz45f Qz257 Qz1dd Qz1e3 Qza1 Qz348 Qz30c.
Import Qz174e Qz157b Qz16e6 Qz45e Qz428 Qz45d.
Import Qz5f6.
Example ordinary_init_exclusion:
forallb(excluded_entry environment_mark before_digit_output_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma before_ordinary_workspaces {F} a b (s dest:state 64 F) p:
code s=guest_table ->environment_mark(Seq a b)=false ->excludes_site environment_mark before_digit_output_calls a=true ->environment_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ ordinary_init_exclusion _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Import Qz8a6 Qz8a5 Qz1a0.

Import Qz1e3.
Theorem initialized_environment_sponge_after {F}(s u:state 64 F)(target:prog 64)(last:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->reached Qz15.entry_call s environment_allocation u ->reached environment_allocation u target last ->
keccak_scratch_layout last sponge_state_address sponge_pad_address sponge_frontier.
Proof.
intros M Base Path More;set(p:=environment_allocation)in *.
assert(Mark:environment_mark p=true)by reflexivity.
destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel) end.
cbn [extra.OPT_MMAP] in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as PC LS RT;subst.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_ordinary_workspaces first_initializer _ entry u p C eq_refl eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(before_ordinary_workspaces sha_start _ a u p Ca eq_refl eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(before_ordinary_workspaces sponge_start _ b u p Cb eq_refl eq_refl Mark T2) as (c & Sponge & T3).
pose proof(fixed_runtime_scratch_layout entry a b c M Base Mem Sha Sponge target last (reached_trans _ _ _ _ _ _ T3 More))as Layout.
exact Layout.
Qed.
Theorem initialized_environment_sponge {F}(s u:state 64 F):
mapped s ->base_addr s=n2w sourceBase ->reached Qz15.entry_call s environment_allocation u ->
keccak_scratch_layout u sponge_state_address sponge_pad_address sponge_frontier.
Proof. intros M B R;exact(initialized_environment_sponge_after s u environment_allocation u M B R(reached_root _ _)). Qed.

Import Qz1873 Qz186a Qz186f Qz1837 Qz1db Qz1d1 Qz1874 Qz1755 Qz17fe Qz150d Qz17ff.





Import Qz96 Qz819 Qz12c Qze0d Qz17f3.
Theorem environment_anchor_geometry {F}(start e a:state 64 F)bo arr pl rows n bs cells:
let inv:=transaction_request_invariant bo arr pl rows n bs cells (F:=F) in
mapped start ->base_addr start=n2w sourceBase ->(exists c,cells c) ->
reached Qz15.entry_call start environment_allocation e ->caller_path mark_msg msg_node a environment_allocation e ->
w2n sponge_frontier<=w2n pl ->w2n bs<=w2n bo ->block_header_floor e bs (w2n sponge_frontier) ->inv e ->
exists mv,heap_ptr_at a mv /\w2n mv<=w2n heap_limit /\inv a /\
(forall c x,cells c ->catalog_read_word a mv bs pl rows n bo arr c x ->w2n sponge_frontier<=w2n x) /\
keccak_scratch_layout a sponge_state_address sponge_pad_address sponge_frontier /\
(forall h,heap_ptr_at e h ->w2n h<=w2n mv).
Proof.
intros inv M B Cells At Path Pl Bs Fl Ie.
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(cut_path_reaches _ _ _ _ _ Path)as R.
pose proof(path_mapped _ _ _ _ Me R)as Ma;pose proof(reached_byte_order _ _ _ _ R)as Ba.
destruct(transaction_environment_heap start e environment_allocation M B eq_refl At)as(h & H & _ & L & _).
assert(Flo:forall c x,cells c ->catalog_read_word e h bs pl rows n bo arr c x ->w2n sponge_frontier<=w2n x).
{ intros c x C Read;exact(prefix_catalog_read_floor e h bs pl rows n bo arr c _ H (proj2 Ie c C) Pl Bs Fl x Read). }
pose proof(environment_message_frozen_frame start e a h bo arr pl rows n bs cells _ _ M At Path H L Cells Ie Flo
(initialized_environment_sponge start e M B At))as Fa.
pose proof(frozen_inv bo arr pl rows n bs cells e h Cells Me Ie H a Ma Ba Fa)as Ia.
destruct(frozen_core_at bo arr pl rows n bs cells e h a Ma Ba Fa)as(_ & _ & (mv & Top & Grows & Lim) & Reads & _).
exists mv;split;[exact Top|split;[exact Lim|split;[exact Ia|split;[|split;[exact(initialized_environment_sponge_after start e msg_node a M B At R)|]]]]].
2:{ intros hh HH;unfold heap_ptr_at in HH,H;rewrite H in HH;injection HH as <-;exact Grows. }
assert(FaH:block_header_floor a bs (w2n sponge_frontier)).
{ apply(header_floor_frame e a bs _);[|exact Fl].
destruct Cells as(c & C);pose proof(proj2 Ie c C)as(_ & _ &(hh & log & buf & items & r & Old & _ & _ & _ & _ & _ & _ & _ & _ & Bounds & _) & _).
pose proof(Bounds bs 80 (or_introl(conj eq_refl eq_refl)))as Bound.
intros off Fit;unfold gas_cell;apply(Reads c _ C);apply read_block;unfold contained_word;rewrite frame_slot_offset by(pose proof(w2n_lt hh);lia);lia. }
intros c x C Read;exact(prefix_catalog_read_floor a mv bs pl rows n bo arr c _ Top (proj2 Ia c C) Pl Bs FaH x Read).
Qed.
End Qz1875.

Module Qz1876.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qz13fc Qz309 Qz257 Qz45e Qz1ee Qz465 Qz1e Qz2ef Qza0 Qz30f Qz1d0 Qz822 Qzf Qzafe Qz15 Qz1a0 Qzdfe Qz508 Qz9b.

Open Scope N_scope.

Local Definition empty_account_family (f:mlstring):=
existsb(fun g=>bool_decide(f=strlit g))["acct_empty";"acct_new";"alloc";"trap_with"].

Example empty_catalog_globals:
forallb(fun k=>forallb(Qz257.entry_ok k empty_account_family)(functions guestAst) &&
keeps_key k empty_account_family empty_sender_call)
[strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem returning_empty_account_heap_frame {F}(start s t:state 64 F)hp:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start empty_sender_call s ->
heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->w2n sponge_frontier<=w2n hp ->
evaluate(empty_sender_call,s)=(None,t) ->
exists top,table_heap_frame s t hp top /\
(forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Proof.
intros M B At Ptr A Limit Front Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Range:heap_in_range s).
{ exists hp;split;[exact Ptr|unfold valid_heap_mark;change(w2n hp<=scratchStart)in Limit;
assert(sourceBase<=w2n sponge_frontier)by(vm_compute;discriminate);split;[lia|exact(conj Limit A)]]. }
destruct(heap_run_post Qz15.entry_call start 0 (proj1 M) B (source_release_marks start M B)
(empty_sender_call,s)At eq_refl _ _ Run Logic.I (N.le_0_l _)Range)as(next & P & _ & _ & Align).
destruct(returning_local_call s t (Some(strlit "a"))(strlit "acct_empty")_ Run)
as(pc & ls & rt & rv & z & (vs & Args & Look & Nz) & Body & Frame & L).
rewrite(proj1 Ms)in Look.
destruct(tx_heap_env_sound(w2n hp)(strlit "acct_empty") eq_refl vs pc ls rt Look (dec_clock s) z _ Ms
ltac:(exists hp;split;[exact Ptr|lia]) Body)as(other & Q & Size & Upper).
assert(Q':heap_ptr_at t other)by(change(heap_ptr_at(state_frame t)other);rewrite Frame;exact Q).
unfold heap_ptr_at in Q',P;rewrite Q' in P;injection P as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).

assert(Names:forall k,List.In k [strlit "bs";strlit "ts";strlit "bal_accounts";builder_index_name false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof empty_catalog_globals as Keys;rewrite List.forallb_forall in Keys;specialize(Keys k In).
apply Bool.andb_true_iff in Keys as(C & Key).
exact(run_keeps_key _ _ C (empty_sender_call,s)(proj1 Ms)Key _ _ Run). }
exists other;split;[|exact Names].
constructor;try assumption;try lia.
- apply Names;left;reflexivity.
- apply Names;right;left;reflexivity.
- intros a End;apply(empty_sender_call_frame s t hp Ms Ptr Limit Run);lia.
Qed.
End Qz1876.

Module Qz1877.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qzb0 Qz9b Qz1a0 Qz1e Qzb Qz197 Qz640 Qz5cb Qz3d4 Qz1e2.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qz969 Qz508 Qz1d5 Qzb1 Qz2c1 Qz432.
Import Qz257 Qzafe Qza03 Qzcf3 Qzcf4 Qzc81 Qz382.
Import Qzb1b.
Import alignment.
Import Qza0 Qz383 Qz7f5 Qzed Qz822 Qz1876 Qzdfe.
Theorem optional_return_table_frame {F}(s t:state 64 F) ret:
mapped s ->evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
exists args ls result z,extra.OPT_MMAP(eval s)[loc "addr"]=Some args /\lookup_code guest_table(strlit "get_account_optional")args=Some(function_body guestFn_get_account_optional,(ls,One)) /\
evaluate(function_body guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) /\
forall hp,heap_ptr_at z hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
exists stop,table_heap_frame z t hp stop.
Proof.
intros Map Run;rewrite get_account_shape in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(args & pc & ls & rt & val & z & last & A & L & Get & Tail & ->).
assert(Fn:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
rewrite(proj1 Map)in L;pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- _ <-|discriminate LL].
exists args,ls,val,z;split;[exact A|split;[exact L|split;[exact Get|]]]. intros hp Hp Align Hi.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(returning_sequence(If empty_sender_test empty_sender_call panLang.Skip)_ _ _ _ eq_refl Tail)as(u & Test & End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
destruct(if_or_skip _ _ _ _ Test)as[(flag & _ & _ & Call)| ->].
- assert(M:mapped b)by exact(mapped_preserved _ _ _ _ Get Map).
destruct(credit_check_sound _ (unrelated_heap_floor(w2n hp)) _ (tx_heap_env_sound(w2n hp)) empty_sender_call eq_refl b u None M (ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Call Logic.I)as(stop & H & Bounds).
destruct(returning_local_call b u (Some(strlit "a"))(strlit "acct_empty")_ Call)
as(pc & ls' & rt & rv & z' & (vs & Args & Look & Nz) & Body & Frame & Local).
rewrite(proj1 M)in Look.
assert(Empty:FLOOKUP guest_table(strlit "acct_empty")=Some([],(function_body guestFn_acct_empty,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Empty in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ <-|discriminate Look].
assert(Ali:@credit_effect aligned_heap_global F (function_body guestFn_acct_empty)).
{ set(fns:=add_arena_routine allocator_only (strlit "acct_new")).
refine(credit_check_sound _ unrelated_heap_alignment fns _ (function_body guestFn_acct_empty) ltac:(vm_compute;reflexivity)).
exact(@extend_credit_env aligned_heap_global unrelated_heap_alignment F allocator_only(strlit "acct_new")allocator_aligned_heap). }
destruct(Ali (set_locals ls'(dec_clock b)) z' _ M (ex_intro _ hp(conj Hp Align))Body Logic.I)as(h & P & Al).
assert(P':heap_ptr_at u h)by(change(heap_ptr_at(state_frame u)h);rewrite Frame;exact P).
unfold heap_ptr_at in H,P';rewrite H in P';injection P' as <-.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom & _ & Byte & _).
exists stop;constructor;try assumption;try reflexivity.
+ pose proof empty_catalog_globals as Keys;rewrite List.forallb_forall in Keys.
specialize(Keys (strlit "bs") (or_introl eq_refl));apply Bool.andb_true_iff in Keys as(C & Key).
exact(run_keeps_key _ _ C (empty_sender_call,b)(proj1 M)Key _ _ Call).
+ exact(run_keeps_key _ _ (proj1 message_transaction_pointer) (empty_sender_call,b)(proj1 M) eq_refl _ _ Call).
+ intros a Below;apply(empty_sender_call_frame b u hp M Hp Hi Call);lia.
- exists hp;constructor;try assumption;try reflexivity;lia.
Qed.
End Qz1877.

Module Qz1878.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qzdc7 Qz5ca.
Import Qzdc9 Qzdcb Qzdc8 Qzdcc Qz817 Qz80b Qz80c Qz5c9.
Import Qzdcd Qz3c6 Qzdd4 Qzdd1 Qz531.
Import Qz2ef Qz1da.
Import Qz22 Qz1df Qz2c0 Qzdda.
Import Qz1801 Qz1803 Qz1802 Qzddc.
Import Qz11 Qz648 Qz422 Qz424 Qz5e7 Qz2f5.
Import Qz1804 Qz7ba Qz1805 Qz3de Qz3d1 Qza1.
Import Qz3d6 Qz1806 Qz1807 Qz428.
Import Qz1808 Qz3dd Qz3d9.
Import Qz1809 Qz3d8.
Import Qz180a Qz429.
Import Qz180b.


Definition preceding_journal_words (aa top:word 64) (old:word_heap):heap_assertion.
Proof.
refine {|cells:=fun a=>w2n aa<=w2n a /\w2n a+8<=w2n top;
holds:=fun m=>forall a,w2n aa<=w2n a ->w2n a+8<=w2n top ->m a=old a|}.
intros m m' Same H a Lower Upper;rewrite(Same a(conj Lower Upper));exact(H a Lower Upper).
Defined.


Import Qz8a Qz4cb.
End Qz1878.

Module Qz1879.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qzdc7 Qz5ca.
Import Qzdc9 Qzdcb Qzdc8 Qzdcc Qz817 Qz80b Qz80c Qz5c9.
Import Qzdcd Qz3c6 Qzdd4 Qzdd1 Qz531.
Import Qz2ef Qz1da.
Import Qz22 Qz1df Qz2c0 Qzdda.
Import Qz1801 Qz1803 Qz1802 Qzddc.
Import Qz11 Qz648 Qz422 Qz424 Qz5e7.
Import Qz1804 Qz7ba Qz1805 Qz3de Qz3d1 Qza1.
Import Qz3d6 Qz1806 Qz1807 Qz428.
Import Qz1808 Qz3dd Qz3d9.
Import Qz1809 Qz3d8.
Import Qz180a Qz429.
Import Qz180b.
Import Qz1878 Qz8a Qz2f5.
Import Qz45e.



Definition creation_sender_frame {F}(start:state 64 F):=forall s aa ak hp,
reached Qz15.entry_call start create_branch s ->has_word s(strlit "aa")aa ->has_word s(strlit "ak")ak ->
heap_ptr_at s hp ->destination_tables s aa ak hp ->forall vs pc ls rt result z,
extra.OPT_MMAP(eval s)[loc "sender"]=Some vs ->lookup_code(code s)(strlit "get_account")vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) ->
forall a,w2n aa<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory s a.
End Qz1879.

Module Qz187a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qzb0 Qz9b Qz1a0 Qz1e Qzb Qz197 Qz640 Qz5cb Qz3d4 Qz1e2.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qz969 Qz508 Qz1d5 Qzb1 Qz2c1 Qz382 Qz432.
Import Qz505 Qza1 Qzc7.
Definition sender_tx_table (off:N):exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w off)]).
Definition sender_record_read:=panLang.Call(Some(None,None))(strlit "htab_set")[sender_tx_table 8;loc "addr";Const(n2w 1)]:prog 64.
Definition sender_overlay_args:=[sender_tx_table 16;loc "addr"].
Example sender_lookup_reads:arithmetic_reader 8(strlit "htab_get")=true.
Proof. vm_compute;reflexivity. Qed.
End Qz187a.

Module Qz187b.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qzdc7 Qz5ca.
Import Qzdc9 Qzdcb Qzdc8 Qzdcc Qz817 Qz80b Qz80c Qz5c9.
Import Qzdcd Qz3c6 Qzdd4 Qzdd1 Qz531.
Import Qz2ef Qz1da.
Import Qz22 Qz1df Qz2c0 Qzdda.
Import Qz1801 Qz1803 Qz1802 Qzddc.
Import Qz11 Qz648 Qz422 Qz424 Qz5e7.
Import Qz1804 Qz7ba Qz1805 Qz3de Qz3d1 Qza1.
Import Qz3d6 Qz1806 Qz1807 Qz428.
Import Qz1808 Qz3dd Qz3d9.
Import Qz1809 Qz3d8.
Import Qz180a Qz429.
Import Qz180b.
Import Qz1878 Qz8a Qz2f5.
Import Qz45e.

Import Qz1879 Qz187a Qzafe.
Import Qz1bd Qz195 Qz96b Qz96e Qz14b3.


Lemma sender_tx_table_read {F}(s:state 64 F) ts off tab:FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) ->
leaf_table_slot s ts off tab ->eval s(sender_tx_table off)=Some(ValWord tab).
Proof.
intros Ptr [Dom W];unfold gas_cell in W;change(eval s(panLang.Load One(gas_addr(strlit "ts")off))=Some(ValWord tab)).
cbn [eval];rewrite(gas_address_eval s _ ts off Ptr);cbn [ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _) as[Yes|No];[rewrite W;reflexivity|contradiction].
Qed.
End Qz187b.

Module Qz187c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qzb0 Qz9b Qz1a0 Qz1e Qzb Qz197 Qz640 Qz5cb Qz3d4 Qz1e2.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qz969 Qz508 Qz1d5 Qzb1 Qz2c1 Qz382 Qz432.
Import Qz558 Qz551 Qz1b0 Qz191 Qz556 Qz192 Qz9c Qzb4 Qz8e Qz1d0.
Import Qza0 Qz96a Qz5a1 Qz57f Qz198 Qz1bd Qz1ad Qz199 Qz99 Qz1c1 Qz554.
Import Qz96b Qz524 Qz1c0.
Import Qz3c6 Qz545 Qz195 Qz12c.
Import alignment byte.
Import Qz14b3 Qz52e Qz559 Qz542.
Definition sender_search_cells (tab keys stride nodes key:word 64)(live:word 64->Prop)(a:word 64):Prop:=
(exists i,In i [0;8;32;40;56] /\a=(tab+n2w i)%w) \/
(exists j off,live j /\In off [8;16;24] /\a=node_field_word nodes j(n2w off)) \/
(exists i,i<20 /\a=byte_align(key+n2w i)%w) \/
(exists j i,live j /\i<20 /\a=byte_align(sender_leaf_key keys stride j+n2w i)%w).
Definition sender_search_view {F}(s:state 64 F) tab keys stride nodes root key live tag (accept:word 64->word 64->Prop):=
leaf_table_slot s tab 0(n2w 20) /\leaf_table_slot s tab 8 stride /\leaf_table_slot s tab 32 keys /\
leaf_table_slot s tab 40 nodes /\leaf_table_slot s tab 56 root /\ordered_nodes s nodes(n2w 160)live tag /\live root /\
forall leaf,live leaf ->lookup_path(lookup_next s nodes key tag)(fun j=>j=n2w 0 \/tag j=n2w 160)root leaf ->
leaf<>n2w 0 /\~different_keys s(sender_leaf_key keys stride leaf)key 20 /\accept nodes leaf.
Lemma sender_search_view_index {F}(s:state 64 F) tab keys stride nodes root key live tag accept:
sender_search_view s tab keys stride nodes root key live tag accept ->resident_sender_index s tab key accept.
Proof. intros V;exists keys,stride,nodes,root,live,tag;exact V. Qed.
Lemma sender_search_frame {F}(s t:state 64 F) tab keys stride nodes root key live tag accept:
memaddrs t=memaddrs s ->be t=be s ->
(forall a,sender_search_cells tab keys stride nodes key live a ->memory t a=memory s a) ->
sender_search_view s tab keys stride nodes root key live tag accept ->sender_search_view t tab keys stride nodes root key live tag accept.
Proof.
intros Dom Endian Keep (Size & Stride & Keys & Ns & Root & Order & Top & Member).
assert(Header:forall i v,In i [0;8;32;40;56] ->leaf_table_slot s tab i v ->leaf_table_slot t tab i v).
{ intros i v Listed [D W];split;[rewrite Dom;exact D|unfold gas_cell;rewrite Keep;[exact W|left;exists i;auto]]. }
assert(Nodes:forall j off,live j ->In off [8;16;24] ->memory t(node_field_word nodes j(n2w off))=memory s(node_field_word nodes j(n2w off))).
{ intros j off J O;apply Keep;right;left;exists j,off;auto. }
assert(Field:forall j off val,live j ->In off [8;16;24] ->valid_field s nodes j off val ->valid_field t nodes j off val).
{ intros j off val Live L [W D];split;[unfold node_link;rewrite Nodes by assumption;exact W|rewrite Dom;exact D]. }
assert(Tree:ordered_nodes t nodes(n2w 160)live tag).
{ intros j Live;destruct(Order j Live)as(V & B & Kids);split;[apply Field;[exact Live|cbn;tauto|exact V]|split;[exact B|]].
intros Diff;destruct(Kids Diff)as(l & h & L & H & Rest);exists l,h;split;[apply Field;[exact Live|cbn;tauto|exact L]|split;[apply Field;[exact Live|cbn;tauto|exact H]|exact Rest]]. }
assert(Query:forall i,i<20 ->loaded_byte t(key+n2w i)%w=loaded_byte s(key+n2w i)%w).
{ intros i Small;unfold loaded_byte,mem_load_byte;rewrite Dom,Endian,Keep;[reflexivity|right;right;left;exists i;auto]. }
assert(Walk:forall j leaf,lookup_path(lookup_next t nodes key tag)(fun n=>n=n2w 0 \/tag n=n2w 160)j leaf ->live j ->
lookup_path(lookup_next s nodes key tag)(fun n=>n=n2w 0 \/tag n=n2w 160)j leaf).
{ intros j leaf Path;induction Path as[j Stop|j c leaf Go Step Path IH];intros J;[constructor;exact Stop|].
destruct(Order j J)as(_ & Bound & Kids).
assert(Branch:tag j<>n2w 160)by(intro Eq;apply Go;right;exact Eq).
destruct(Kids Branch)as(l & h & [L _] & [H _] & Ll & Lh & _).
assert(Bits:w2n(tag j)/8<20).
{ change(w2n(tag j)<=160)in Bound;assert(w2n(tag j)<>160)by(intro Eq;apply Branch;rewrite <-(n2w_w2n(tag j)),Eq;reflexivity);lia. }
unfold lookup_next,key_bit in Step;rewrite Query in Step by exact Bits.
destruct(loaded_byte s(key+n2w(w2n(tag j)/8))%w)as[x|]eqn:X in Step;[|discriminate].
cbn[option_map]in Step;destruct(byte_hit (w2n x) (w2n(tag j) mod 8))eqn:Bit in Step;
unfold node_word in Step;rewrite Nodes in Step by(exact J||cbn;tauto);unfold node_link in L,H;rewrite ?L,?H in Step;injection Step as <-.
all: eapply path_edge;[exact Go|unfold lookup_next,key_bit;rewrite X;cbn[option_map];rewrite Bit;unfold node_word;rewrite L||rewrite H;reflexivity|apply IH;assumption]. }
unfold sender_search_view;split;[apply Header;[cbn;tauto|exact Size]|split;[apply Header;[cbn;tauto|exact Stride]|split;[apply Header;[cbn;tauto|exact Keys]|split;[apply Header;[cbn;tauto|exact Ns]|split;[apply Header;[cbn;tauto|exact Root]|split;[exact Tree|split;[exact Top|]]]]]]].
intros j J Path;destruct(Member j J (Walk root j Path Top))as(NZ & Equal & Perm);split;[exact NZ|split;[|exact Perm]].
intros(i & x & y & Bound & X & Y & Diff);apply Equal;exists i,x,y;rewrite Query in Y by exact Bound.
unfold loaded_byte,mem_load_byte in X;rewrite Dom,Endian,Keep in X by(right;right;right;exists j,i;auto);auto.
Qed.
End Qz187c.

Module Qz187d.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qz1d0 Qz1dd Qz248 Qz30f Qz310 Qz312 Qz2c4 Qz33e Qz15 Qz1e2 Qza1.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qz33f Qz340 Qz1dd Qzb.
Import Qz341 Qz342 Qz2e4 Qz1d5 Qz1d1.
Import Qz34d Qz34f Qz1d4 Qz1db.
Import Qz350 Qz351.
Import Qz8e Qz12c Qz352 Qzb0 Qzb4 Qz353 Qzaf Qz9b Qzd7 Qza1 Qz355 Qz4b0 Qzc4 Qz96 Qzd5 Qz1e Qz2e2 Qz348 Qz1d6.
Import Parameters.
Import lemmas.
Import Qz4b1 Qzd9 Qz128.
Import Qz9d Qz4b2 Qz4b6 Qz9c Qzc0 Qz4b5 Qz3c4 Qz3d0 Qz3cf.
Import Qz4b7.
Import Qz4b8.
Import Qz506 Qz1ee Qz3d4 Qz1d9 Qz311 Qz2c1 Qz382 Qz432 Qz258 Qz383 Qzed.
Import Qz99 Qz507 Qz3bb Qz1f2 Qzc1 Qzc8 Qzd2.
Import Qz24e Qz2e3 Qz1f0 Qz209 Qz508 Qz1f4 Qz3cd Qz50a Qz509.
Import Qz50b Qz50c Qz353 Qz255 Qz256 Qz50d Qz34a Qz423 Qz34d.
Import Qz50e Qz1e3.
Import Qz50f.
Import Qz197 Qzc7 Qz19f Qz51e Qz5bf Qz5c2 Qz5c6 Qz5b4 Qz525 Qz5be Qz5c7 Qz5c0 Qz1c0 Qz1a0 Qz51c Qz51f Qz524 Qz1bd.
Import alignment.
Import Qz5cb Qz257 Qz2da Qz55b Qz1b3 Qzc.
Local Opaque guest_table guestAst evaluate.
Import Qz5cc Qz5cd Qzbf.
Import Qz5ce.
Import Qz5bf Qz5c6.
Import Qz5cf Qzdc7 Qz5ca.
Import Qzdc9 Qzdcb Qzdc8 Qzdcc Qz817 Qz80b Qz80c Qz5c9.
Import Qzdcd Qz3c6 Qzdd4 Qzdd1 Qz531.
Import Qz2ef Qz1da.
Import Qz22 Qz1df Qz2c0 Qzdda.
Import Qz1801 Qz1803 Qz1802 Qzddc.
Import Qz11 Qz648 Qz422 Qz424 Qz5e7.
Import Qz1804 Qz7ba Qz1805 Qz3de Qz3d1 Qza1.
Import Qz3d6 Qz1806 Qz1807 Qz428.
Import Qz1808 Qz3dd Qz3d9.
Import Qz1809 Qz3d8.
Import Qz180a Qz429.
Import Qz180b.
Import Qz1878 Qz8a Qz2f5.
Import Qz45e.

Import Qz1879 Qz187a.
Import Qz1bd Qz195 Qz96b Qz96e Qz14b3.
Import Qz187b Qzafe.
Import Qz187c.
Import Qz96d.
Definition sender_protected_pair {F}(s:state 64 F) (key:word 64)(protect:word 64->Prop):=
exists ts readtab overlay rk rs rn rr rl rt ok os on_ oroot ol ot,
FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) /\leaf_table_slot s ts 8 readtab /\leaf_table_slot s ts 16 overlay /\
sender_search_view s readtab rk rs rn rr key rl rt
(fun n i=>let lane:=node_field_word n i(n2w 8) in memory s lane=Word(n2w 1) \/ ~protect lane /\lane<>(ts+n2w 16)%w /\~sender_search_cells overlay ok os on_ key ol lane) /\
sender_search_view s overlay ok os on_ oroot key ol ot (fun _ _=>True).
Lemma sender_protected_read_hit {F}(s en u:state 64 F) key (protect:word 64->Prop):
mapped s ->mapped en ->has_word en(strlit "addr")key ->memory en=memory s ->globals en=globals s ->be en=be s ->
sender_protected_pair s key protect ->evaluate(sender_record_read,en)=(None,u) ->
globals u=globals en /\(forall a,protect a ->memory u a=memory en a) /\
(forall args ls result z,extra.OPT_MMAP(eval u)sender_overlay_args=Some args ->
lookup_code guest_table(strlit "htab_get")args=Some(function_body guestFn_htab_get,(ls,Comb[One;One])) ->
evaluate(function_body guestFn_htab_get,set_locals ls(dec_clock u))=(Some(panSem.Return result),z) ->
exists value,result=panSem.RStruct[ValWord(n2w 1);value]).
Proof.
intros M Me Key Mem Globals Endian Pair Write.
destruct Pair as(ts & readtab & overlay & rk & rs & rn & rr & rl & rt_ & ok & os & on_ & oroot & ol & ot &
Ts & [D8 W8] & [D16 W16] & Read & Overlay).
assert(Dom:memaddrs en=memaddrs s).
{ rewrite(proj2 Me);symmetry;exact(proj2 M). }
assert(Gts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord ts)) by(rewrite Globals;exact Ts).
assert(R8:eval en(sender_tx_table 8)=Some(ValWord readtab)).
{ apply(sender_tx_table_read en ts 8 readtab Gts);split;[rewrite Dom;exact D8|unfold gas_cell;rewrite Mem;exact W8]. }
destruct(evaluate_invariants _ _ _ _ Write) as(DomU & _ & EndU & _).
destruct(ordinary_call_exit _ _ _ _ _ Write Logic.I) as(args & pc & ls & rt & val & z & A & L & SetRun & _ & ->).
change(extra.OPT_MMAP(eval en)[sender_tx_table 8;loc "addr";Const(n2w 1)]=Some args) in A;cbn [extra.OPT_MMAP] in A.
change(eval en(loc "addr")=Some(ValWord key)) in Key;rewrite R8,Key in A;injection A as <-.
assert(Fn:FLOOKUP guest_table(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(function_body guestFn_htab_set,One))) by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetRun with evaluate(_,?st)=_=>set(entry:=st) in * end.
lazymatch type of Read with sender_search_view _ _ _ _ _ _ _ _ _ ?accept =>
assert(View:sender_search_view entry readtab rk rs rn rr key rl rt_ accept)
by(apply(sender_search_frame s entry _ _ _ _ _ _ _ _ _ Dom Endian);[intros a _;exact(f_equal(fun m=>m a)Mem)|exact Read]) end.
pose proof(sender_search_view_index _ _ _ _ _ _ _ _ _ _ View)as Index.
destruct(resident_sender_set_exact entry z readtab key (Word(n2w 1)) val _ Me eq_refl eq_refl eq_refl Index SetRun)
as(G & nodes & leaf & Lane & New & Keep).
assert(Stable:forall a,protect a \/ a=(ts+n2w 16)%w \/sender_search_cells overlay ok os on_ key ol a ->memory z a=memory s a).
{ intros a Watched;destruct(classical_dec(a=node_field_word nodes leaf(n2w 8)))as[->|Apart].
- destruct Lane as[Old|(Low & Miss & Sep)];[exact(eq_trans New(eq_sym Old))|].
destruct Watched as[Pr|[E|Cell]];contradiction.
- rewrite(Keep a Apart);exact(f_equal(fun m=>m a)Mem). }
split;[exact G|split].
- intros a Pr;rewrite Mem;apply Stable;left;exact Pr.
- intros qs qls result done_ QA QL Query.
set(after:=set_locals(locals en)z) in *.
assert(Over:sender_search_view after overlay ok os on_ oroot key ol ot (fun _ _=>True)).
{ apply(sender_search_frame s after _ _ _ _ _ _ _ _ _ (eq_trans DomU Dom)(eq_trans EndU Endian));[|exact Overlay].
intros a Cell;apply Stable;right;right;exact Cell. }
assert(R16:eval after(sender_tx_table 16)=Some(ValWord overlay)).
{ apply(sender_tx_table_read after ts);[change(globals after) with(globals z);rewrite G;exact Gts|].
split;[rewrite DomU,Dom;exact D16|change(memory z(ts+n2w 16)%w=Word overlay);rewrite Stable by (right;left;reflexivity);exact W16]. }
change(extra.OPT_MMAP(eval after)[sender_tx_table 16;loc "addr"]=Some qs) in QA;cbn [extra.OPT_MMAP] in QA.
change(eval after(loc "addr")=Some(ValWord key)) in Key;rewrite R16,Key in QA;injection QA as <-.
assert(Fg:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One]))) by(vm_compute;reflexivity).
unfold lookup_code in QL;rewrite Fg in QL;destruct(_ && _)%bool in QL;[injection QL as <-|discriminate QL].
lazymatch type of Query with evaluate(_,?st)=_=>apply(resident_sender_lookup st done_ overlay key result (mapped_preserved _ entry _ _ SetRun Me) eq_refl eq_refl (sender_search_view_index after _ _ _ _ _ _ _ _ _ Over) Query) end.
Qed.
Import Qz187a Qz505.
Theorem optional_sender_hit_full {F}(s t:state 64 F) ret:
code s=guest_table ->evaluate(function_body guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->
exists u vs ls rv z,evaluate(sender_record_read,s)=(None,u) /\extra.OPT_MMAP(eval u)sender_overlay_args=Some vs /\
lookup_code guest_table(strlit "htab_get")vs=Some(function_body guestFn_htab_get,(ls,Comb[One;One])) /\
evaluate(function_body guestFn_htab_get,set_locals ls(dec_clock u))=(Some(panSem.Return rv),z) /\
(forall value,rv=panSem.RStruct[ValWord(n2w 1);value] ->ret=value /\memory_globals t=memory_globals u).
Proof.
intros C Run;destruct(returning_sequence sender_record_read _ _ _ _ eq_refl Run) as(u & Write & Read).
destruct(returned_bind_state _ _ _ _ _ _ _ _ Read) as(vs & pc & ls & rt & rv & z & last & A & L & Get & Tail & ->).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Write) C) as Cu;rewrite Cu in L.
assert(Fn:FLOOKUP guest_table(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_get,Comb[One;One]))) by(vm_compute;reflexivity).
pose proof L as LL;unfold lookup_code in LL;rewrite Fn in LL;destruct(_ && _)%bool in LL;[injection LL as <- _ <-|discriminate LL].
exists u,vs,ls,rv,z;split;[exact Write|split;[exact A|split;[exact L|split;[exact Get|]]]].
intros value ->.
pose proof(arithmetic_reader_sound 8 (strlit "htab_get") sender_lookup_reads vs _ ls _ L (set_locals ls(dec_clock u)) z _ Cu Get) as Data.
rewrite(evaluate_eqn(Seq _ _)) in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Tail.
cbn [evaluate_body eval set_var set_locals locals] in Tail;rewrite FLOOKUP_UPDATE in Tail.
cbn in Tail;rewrite(evaluate_eqn(panLang.Return _)) in Tail;cbn [evaluate_body eval set_var set_locals locals] in Tail;rewrite FLOOKUP_UPDATE in Tail.
cbn in Tail;destruct(_<=?_) in Tail;[injection Tail as -> <-|discriminate Tail];split;[reflexivity|exact Data].
Qed.
End Qz187d.

Module Qz187e.
Import finite_map alist.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzf Qzd Qzb0 Qz9b Qz1a0 Qz1e Qzb Qz197 Qz640 Qz5cb Qz3d4 Qz1e2.
Open Scope N_scope.
Local Opaque guest_table guestAst evaluate.

Import Qz969 Qz508 Qz1d5 Qzb1 Qz2c1 Qz432.
Import Qz257 Qzafe Qza03 Qzcf3 Qzcf4 Qzc81 Qz382.
Import Qzb1b.
Import alignment.
Import Qza0 Qz383 Qz7f5 Qzed Qz822 Qz1876 Qzdfe.
Import Qz1487 Qz1877 Qz187d Qz150d Qz187a Qz187c Qze0d Qz17ff Qz186a Qz157b.
Definition creation_globals:=strlit "keccak_st"::strlit "keccak_pad"::decoder_catalog_globals.
Example empty_keeps_creation_globals:forallb(fun k=>forallb(Qz257.entry_ok k empty_account_family)(functions guestAst) &&
keeps_key k empty_account_family empty_sender_call)creation_globals=true.
Proof. vm_compute;reflexivity. Qed.
Theorem optional_return_globals {F}(s t:state 64 F)ret args ls result z:
mapped s ->evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
extra.OPT_MMAP(eval s)[loc "addr"]=Some args ->lookup_code guest_table(strlit "get_account_optional")args=Some(function_body guestFn_get_account_optional,(ls,One)) ->
evaluate(function_body guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) ->
forall k,List.In k creation_globals ->FLOOKUP(globals t)k=FLOOKUP(globals z)k.
Proof.
intros M Run A L Get k Member;rewrite get_account_shape in Run.
destruct(returned_bind_state _ _ _ _ _ _ _ _ Run)as(vs & pc & ls' & rt & val & mid & last & Args & Look & Call & Tail & ->).
assert(vs=args)by congruence;subst vs;rewrite(proj1 M),L in Look;inversion Look;subst pc ls' rt.
change(evaluate(function_body guestFn_get_account_optional,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid)) in Call;rewrite Get in Call;inversion Call;subst val mid.
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end.
destruct(returning_sequence(If empty_sender_test empty_sender_call panLang.Skip)_ _ _ _ eq_refl Tail)as(u & Test & End).
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval u _)in End;[|discriminate End];destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
destruct(if_or_skip _ _ _ _ Test)as[(flag & _ & _ & Ec)| ->];[|reflexivity].
pose proof empty_keeps_creation_globals as Keys;apply List.forallb_forall with(x:=k) in Keys;[|exact Member];apply Bool.andb_true_iff in Keys as(C & Good).
exact(run_keeps_key _ _ C (empty_sender_call,b)(proj1(mapped_preserved _ _ _ _ Get M))Good _ _ Ec).
Qed.
Theorem account_overlay_frame {F}(s t:state 64 F)ret key hp protect:
mapped s ->has_word s(strlit "addr")key ->heap_ptr_at s hp ->aligned 3 hp ->w2n hp<=w2n heap_limit ->
sender_protected_pair s key protect ->evaluate(function_body guestFn_get_account,s)=(Some(panSem.Return ret),t) ->
(exists stop,heap_ptr_at t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n heap_limit) /\
(forall a,protect a ->w2n a+8<=w2n hp ->memory t a=memory s a) /\
forall k,List.In k creation_globals ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros M Key Hp Al Fit Pair Run.
destruct(optional_return_table_frame s t ret M Run)as(args & ls & r & z & A & L & Get & Post).
pose proof(optional_return_globals s t ret args ls r z M Run A L Get)as G.
cbn [extra.OPT_MMAP]in A;change(eval s(loc "addr")=Some(ValWord key))in Key;rewrite Key in A;injection A as <-.
assert(Fo:FLOOKUP guest_table(strlit "get_account_optional")=Some([(strlit "addr",One)],(function_body guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fo in L;destruct(_ && _)%bool in L;[injection L as <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Addr:has_word en(strlit "addr")key)by(unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(optional_sender_hit_full en z r(proj1 M)Get)as(u & qs & qls & rv & zq & Mark & QA & QL & Query & Hit).
destruct(sender_protected_read_hit s en u key protect M M Addr eq_refl eq_refl eq_refl Pair Mark)as(Gu & Older & Found).
destruct(Found qs qls rv zq QA QL Query)as(value & ->).
destruct(Hit value eq_refl)as(_ & Ez).
assert(Gz:globals z=globals s)by(exact(eq_trans(f_equal snd Ez)Gu)).
destruct(Post hp ltac:(unfold heap_ptr_at;rewrite Gz;exact Hp)Al Fit)as(stop & [_ Top Al' Span _ _ _ _ End]).
split;[exists stop;auto|split].
- intros a Pr Lo;rewrite End by exact Lo;rewrite(f_equal fst Ez : memory z=memory u);exact(Older a Pr).
- intros k In;rewrite(G k In),Gz;reflexivity.
Qed.

Import Qz17fe Qz180c Qz1755 Qz1d0.
Definition creation_watched {F}(m:state 64 F)h0 bs pl rows n bo arr(cells:word 64->Prop)(a:word 64):=
w2n h0<=w2n a \/exists c,cells c /\catalog_read_word m h0 bs pl rows n bo arr c a.
Theorem creation_call_from_sender_pair {F}(m u:state 64 F)h0 bo arr pl rows n bs cells minimum key:
heap_ptr_at m h0 ->transaction_request_invariant bo arr pl rows n bs cells m ->
has_word u(strlit "sender")key ->sender_protected_pair u key(creation_watched m h0 bs pl rows n bo arr cells) ->
creation_call_at m h0 bo arr pl rows n bs cells u minimum.
Proof.
intros H0 Im Name Pair t b ls rt val(vs & Args & Look & Tick)Run Cut Mu Bu Pu hu Hu Au Lu.
cbn [extra.OPT_MMAP]in Args;change(eval u(Var Local(strlit "sender"))=Some(ValWord key)) in Name;rewrite Name in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mu),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Addr:has_word en(strlit "addr")key)by(unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(account_overlay_frame en t val key hu _ Mu Addr Hu Au Lu Pair Run)as((top & Top & Al & Span) & W & G).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Bt & _).
pose proof(frozen_core_at bo arr pl rows n bs cells m h0 u Mu Bu Pu)as Core.
assert(Low:w2n h0<=w2n hu).
{ destruct Core as(_ & _ & (h & Old & Range) & _);unfold heap_ptr_at in Hu,Old;rewrite Hu in Old;injection Old as <-;lia. }
split.
- apply frozen_of_core;apply(frozen_step_reads m h0 bo arr pl rows n bs cells u t Core).
+ exact(mapped_preserved _ _ _ _ Run Mu).
+ exact(eq_trans Bt Bu).
+ exists top;split;[exact Top|lia].
+ intros a Rd;destruct Rd as(c & C & R);apply(W a (or_intror(ex_intro _ c(conj C R)))).
pose proof(frozen_below bo arr pl rows n bs cells m h0 Im H0 c a C R);lia.
+ intros k K;exact(G k (or_intror(or_intror K))).
- split;[intros a Lo;apply(W a (or_introl Lo))|split;[exists top;auto|]].
exact(conj D(conj Bt(conj(G _ (or_introl eq_refl))(G _ (or_intror(or_introl eq_refl)))))).
Qed.

Lemma resident_lookup_word {F}(u:state 64 F) key minimum x:
mapped u ->has_word u(strlit "sender")key ->sender_protected_pair u key (fun a=>a=x) ->
creation_lookup_word u minimum x.
Proof.
intros Mu Name Pair t b ls rt val(vs & Args & Look & Tick)Run Cut hu Hu Au Lu Below.
cbn [extra.OPT_MMAP]in Args;change(eval u(Var Local(strlit "sender"))=Some(ValWord key)) in Name;rewrite Name in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "get_account")=Some([(strlit "addr",One)],(function_body guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mu),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st) in * end.
assert(Addr:has_word en(strlit "addr")key)by(unfold en,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(account_overlay_frame en t val key hu _ Mu Addr Hu Au Lu Pair Run)as((top & Top & Al & Span) & W & G).
exact(W x eq_refl Below).
Qed.
End Qz187e.

Module Qz187f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qz9b Qzb0 Qzf Qzb.
Open Scope N_scope.
Import panLang.
Import Qz381 Qzff Qz99 Qz9a Qz2e9 Qz382 Qzed Qz1e.
Import Qzd.
Import Qz383 Qz8a Qz100 Qz159 Qzf2.
Import Qz384 Qz385 Qz1d0 Qz3b6 Qzf5 Qz2ff Qz2f3 Qzf3 Qz2f4 Qz21f Qz6f Qzf6.
Local Opaque evaluate.
Import Qz343 Qzc7 Qz250.
Import Ast.
Import Qz128 Qz137 Qz3de.
Import lemmas.
Import Qz8e.
Import alist.
Import panProps.
Import Qzb1 Qz3ab Qz3b2 Qz9d Qzb2 Qzc.
Import asm.
Import Qz3df Qzc4 Qz9c Qz136 Qzd5.
Import Qz3e0 Qz3e1.
Import Qz163 Qz22 Qz11 Qzf2 Qz76 Qz2c0 Qz3d6 Qza1 Qz32d.
Import Qzb4 Qz96.
Import Qz112 Qz3e4 Qzf0 Qz3e3.
Import Parameters.
Import Qz3e5 Qz3e7 Qz3e6 Qz3e8 Qz3e9.
Import Qz3ea.
Local Opaque guest_table.
Import Qz3eb Qz3ec Qz3ed.
Import Qz3ee.
Local Opaque guest_table.
Import Qz3ef Qz3f0 Qz3aa Qz258.
Import Qz3f1 Qz3f4 Qzcb.
Import Qz3f6 Qz3f5 Qz3f7 Qz3f8 Qz1d1 Qz332 Qz32c Qzaf.
Import Qz3f9 Qz452 Qz455 Qz456.
Import Qz457 Qz458 Qz41f Qz44f.
Import Qz248 Qz459 Qz45e Qz45d Qz428 Qz45c Qz45a Qz15 Qz462 Qz26 Qz45f.
Import Qz306 Qz307 Qz308.
Import Qz463 Qz30f Qz30c Qz309 Qz30a.
Import Qz465 Qz464 Qz5ec Qz348.
Import Qzf Qz1d0 Qz255 Qz1dd Qz256 ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qz257 Qz309.
Import Parameters.
Import Qz30a Qz30b Qz30c Qz30d Qz30e.
Import Qz30f Qz306 Qz307 Qz308 Qz248.
Import Qz1e3 Qz1a0 Qz9b Qz5ce Qz5ed Qz5da Qz5d8 Qz5cf Qz5cc.
Import alignment.
Import Qz5ef Qz45e Qz45d Qz462.
Import Qz5f0 Qz1e2 Qz432 Qz428 Qz5d7 Qz5d6.
Import Qz633 Qz9e1.
Import Qz5d2 Qz5d9 Qz1810 Qz5cb.
Definition precompile_install_mark(p:prog 64):=match p with
|panLang.Call(Some(Some(Global,k),None)) f _=>bool_decide(k=precompile_global) && bool_decide(f=strlit "alloc")
|_=>false end.
Example precompile_floor_checks:
forallb(excluded_entry precompile_install_mark early_calls)(functions guestAst)=true /\
forallb(excluded_entry precompile_install_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma before_array_install {F} a b (s dest:state 64 F) p:
code s=guest_table ->precompile_install_mark(Seq a b)=false ->excludes_site precompile_install_mark early_calls a=true ->precompile_install_mark p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(reach_first _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;[pose proof(excluded_reach _ _ (proj1 precompile_floor_checks) _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Theorem precompile_install_floor {F}(s u:state 64 F) p:mapped s ->base_addr s=n2w sourceBase ->
precompile_install_mark p=true ->reached Qz15.entry_call s p u ->allocated_through(w2n sponge_frontier)(globals u).
Proof.
intros M Base Mark Path;destruct(reach_first _ _ _ _ Path) as [(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:Qz1d0.entry_call _ _ _ _ _ _ |- _=>destruct E as (vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate] end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(function_body guestFn_main)x p u) in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x) in Tail end.
assert(C:code entry=guest_table) by exact(proj1 M).
destruct(before_array_install first_initializer _ entry u p C eq_refl eq_refl Mark Tail) as (a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem) as Ca;rewrite C in Ca.
destruct(before_array_install sha_start _ a u p Ca eq_refl eq_refl Mark T1) as (b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha) as Cb;rewrite Ca in Cb.
destruct(before_array_install sponge_start _ b u p Cb eq_refl eq_refl Mark T2) as (c & Sponge & T3).
pose proof(post_sponge_cursor entry a b c M Base Mem Sha Sponge) as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge) as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed & Early & Marks & Pure).
refine(runtime_heap_floor after_sponge_startup c (w2n sponge_frontier) Cc _ precompile_install_mark (proj2 precompile_floor_checks) Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(excluded_reach _ _ Closed _ _ _ _ Cc Early Visit) as Ex.
destruct q;cbn [calls_here] in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.

Lemma warming_allocation_origin:aa_node=bind_addresses.
Proof. reflexivity. Qed.
Theorem precompile_below_aa {F}(start sn:state 64 F) tab:
mapped start ->base_addr start=n2w sourceBase ->reached Qz15.entry_call start aa_node sn ->heap_ptr_at sn tab ->
exists base,FLOOKUP(globals sn)precompile_global=Some(ValWord base) /\w2n base+360<=w2n tab.
Proof.
intros M B At H;rewrite warming_allocation_origin in At.
destruct(source_address_allocation start sn M B At)as(base & P & hp & Top & R).
unfold heap_ptr_at in H;rewrite H in Top;injection Top as <-;exists base;split;[exact P|lia].
Qed.
End Qz187f.
