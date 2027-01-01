From Candidate Require Import ProofBatch0054 ProofBatch0077 ProofBatch0034 ProofBatch0014 ProofBatch0021 ProofBatch0039 ProofBatch0007 ProofBatch0125 ProofBatch0120 ProofBatch0126 ProofBatch0121 ProofBatch0124 ProofBatch0057 ProofBatch0000 ProofBatch0047 ProofBatch0076 ProofBatch0085 ProofBatch0095 ProofBatch0086 ProofBatch0094 ProofBatch0011 ProofBatch0089 ProofBatch0093 ProofBatch0023 ProofBatch0035 ProofBatch0004 ProofBatch0002 ProofBatch0067 ProofBatch0080 ProofBatch0005 ProofBatch0100 ProofBatch0026 ProofBatch0084 ProofBatch0055 ProofBatch0025 ProofBatch0059 ProofBatch0040 ProofBatch0003 ProofBatch0090 ProofBatch0073 ProofBatch0072 ProofBatch0024 ProofBatch0065 ProofBatch0062 ProofBatch0096 ProofBatch0060 ProofBatch0006 ProofBatch0013 ProofBatch0102 ProofBatch0101 ProofBatch0071 ProofBatch0114 ProofBatch0097 ProofBatch0044 ProofBatch0052 ProofBatch0111 ProofBatch0098 ProofBatch0001 ProofBatch0045 ProofBatch0081 ProofBatch0082 ProofBatch0092 ProofBatch0104 ProofBatch0012 ProofBatch0046 ProofBatch0037 ProofBatch0038 ProofBatch0029 ProofBatch0036 ProofBatch0053 ProofBatch0051 ProofBatch0032 ProofBatch0018 ProofBatch0041 ProofBatch0009 ProofBatch0010 ProofBatch0056 ProofBatch0063 ProofBatch0058 ProofBatch0070 ProofBatch0068 ProofBatch0069 ProofBatch0020 ProofBatch0083 ProofBatch0066 ProofBatch0022 ProofBatch0019 ProofBatch0074 ProofBatch0088 ProofBatch0099 ProofBatch0087 ProofBatch0049 ProofBatch0103 ProofBatch0119 ProofBatch0122 ProofBatch0108 ProofBatch0123 ProofBatch0075 ProofBatch0064 ProofBatch0109 ProofBatch0078 ProofBatch0091 ProofBatch0110.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Stdlib.Sorting Require Permutation.
Module QcUt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas Qdv Qan Qa3 QaH Qai QJ QcSM QhK QiV QcSB QcKo QcUr QcUs Qn6 QWi QfI QfJ QcLL Qim Qi4 QaJ QaR QN QG Qaz Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YiTu(v:N):=(v=93 \/v=71) \/(YiMX v \/v=84).
Section Steady.
Context {F:Type}(start head:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64)(Live:state 64 F->Prop).
Definition YiTv x:=Live x/\ YhM start head bs pl rows n bo arr tx log buf msg fence first Live x/\ Yim bs pl rows n bo arr tx log buf msg fence first x.
Definition YiTw x:=YiTv x/\Yo4 bs tx msg fence first x/\Yp2 head bs msg x.
  Lemma YiTx lower:Yi1o start head lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first YiTw.
Proof.
intros x Past On Time((Lx& (_&_&_&J) &Store) &_)a u Eq Visit Fetch Call Low ev rec tail Chain R.
destruct(Yf0 bs pl rows n bo arr tx log buf msg fence first x a _ Eq(Store ev rec tail Chain))as(Owner&Loc&High&Write).
destruct(YiNc a _ bs pl rows n bo arr tx log buf msg fence first 84 Owner Loc(fun r w i c p v h b n d=>High r w i c p v h b n(or_introl d)) (fun _=>R) (fun E=>False_rect _ ltac:(discriminate E)))as[(ws&item&W&B&P&_)|(Read&_)].
- exact(Yi3P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W B P(proj1(J Past Lx a Eq))R).
- exact(Read eq_refl).
Qed.
End Steady.
Theorem YiTy input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first floor owns(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor ->w2n YG<=w2n bs ->Yjv head msg owns -> (forall x,reached driver head Yce x ->YbC x log) -> (forall x,Live x ->Y7 x bs tx msg fence first owns/\ Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yav x) ->YiMB start head lower bs tx msg fence first(YiTw start head bs pl rows n bo arr tx log buf msg fence first Live)YiTu.
Proof.
intros D start U P Bound Geo Front Query Journal Tables.
set(Active:=YiTw start head bs pl rows n bo arr tx log buf msg fence first Live).
set(builder:=BuilderKeyBuffer buf).
refine(YiTr start head lower bs tx msg fence first Active(fun v=>v=93 \/v=71) (fun v=>YiMX v \/v=84) (YiTr start head lower bs tx msg fence first Active(fun v=>v=93) (fun v=>v=71) (YiTt input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first floor Active D Geo Journal(fun x H=>proj1(proj2(Tables x(proj1(proj1 H)))))) (YiTs input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first floor owns(YiTv start head bs pl rows n bo arr tx log buf msg fence first Live)D U P Bound Geo Front Query(fun x H=>Tables x(proj1 H)))) (YiTr start head lower bs tx msg fence first Active YiMX(fun v=>v=84) (YiMY input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first Active D U P _) (YiMN input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first Active D U P _(YiTx start head bs pl rows n bo arr tx log buf msg fence first Live lower)))).
- intros x Past On Time((Lx& (_&_&_&J) &_) &_)a Eq.
destruct(J Past Lx a Eq)as(_&Base&_&_&Act&Core&_).
exact(conj Base(conj Act Core)).
- intros x Past On Time((Lx& (_&_&_&J) &_) &_)a Eq.
destruct(J Past Lx a Eq)as(_&_&_&_&Act&_);exact Act.
Qed.
End QcUt.
Module QcUu.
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
Import QcD Qe5 QMm QbVx Qas QaE Q8r Qfb Qsv Qae.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiTz {F}(s x y:state 64 F)ws item:Yay x ws item ->Yay y ws item ->Yq8 s x ->Yq8 s y.
Proof.
intros X Y Prior hp w old post H A B.
destruct(live_cache_unique y ws item w post Y B)as(-> & ->).
exact(Prior hp _ _ _ H A X).
Qed.
Lemma YiU0(s x y:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YlR x y ->Yjw x bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yq8 s x ->Yjw y bs pl rows n bo arr tx log buf msg fence first ws kb X/\Yq8 s y.
Proof.
intros Before After Op Pre Prior.
split;[exact(YyU x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Op Pre)|].
destruct Pre as(_&item&address&inner& (Place&Prefix) &_).
pose proof Prefix as((hp&H&A&Cap&_) &_).
destruct Op as(G&D&Byte&K).
refine(YiTz s x y ws item(proj1 Prefix)_ Prior).
refine(proj1(proj2(YgK9 x y ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Place Prefix H _ A(conj(N.le_refl _)Cap)_ D Byte _))).
- unfold Yn;now rewrite G.
- intros;now rewrite G.
- intros a End;apply K;exact(N.le_trans _ _ _ End Cap).
Qed.
End QcUu.
Module QcUv.
Import QcUF QgY QcP QzU.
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
Import QbNd QFa Qas QT QU QaF Qap QaE QaV QcKR QQ Qbc Qay Qct QJ Qab Qaj Qfb Qgz QN QJ8 Qao QcUu.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem YiU1(s t:S)ev rec bs pl rows n bo arr tx log buf msg fence first address lo:let builder:=BuilderKeyBuffer buf in let I:=fun x:state 64 HostMemory.HostMemory=>Yks x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo/\QcP.account_snapshot s x bs tx in eval s Yar=Some(ValWord(n2w 85)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall h y r,reached Yz s(Yh guestFn_op_sstore)h ->Yj h=Yj s ->evaluate(Yh guestFn_op_sstore,h)=(r,y) ->Yah r -> (forall ret,r=Some(panSem.Return ret) ->Yj t=Yj y) ->I y/\Ya9 y ev rec) ->evaluate(Yz,s)=(None,t) ->I t.
Proof.
intros builder I Fetch M Fe Gap Low Before After Body Call.
set(en_d:=Ya2 s(n2w 85)).
pose proof(Yjn Yz s s t _(proj1 M)(reached_root _ _)Fetch Call)as Dispatch.
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t _ k(proj1 M)Fetch Call W)as(z&j&J&Result).
assert(Good:exists r,evaluate(dispatcher,en_d)=(r,z) /\Yah r).
{ destruct Result as[(rv&Run&_)|(exn&h&Run&_)];[eexists;exact(conj Run Logic.I)|eexists;exact(conj Run eq_refl)]. }
destruct Good as(r&Run&Ok).
assert(Found:exists y,Yj z=Yj y/\I y/\Ya9 y ev rec).
{ assert(Hop:Ya en_d(strlit "op")(n2w 85)).
{ unfold Ya,en_d,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YBO Yz s en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exists y;split;[exact Fin|].
refine(Body h y _ Visit Eq Eval Logic.I _).
intros _ _;destruct Result as[(rv&R& -> &_)|(exn&hd&R&_)].
+exact Fin.
+fold en_d in R;rewrite Run in R;discriminate R.
- change(tag=strlit "EvmErr")in Ok;subst tag.
destruct(YBN Yz s en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exists y;exact(conj Fin(Body h y _ Visit Eq Eval eq_refl(fun ret E=>ltac:(discriminate E)))). }
destruct Found as(y&SF& ((prior& (rn&inner&Data) &Bound) &Snap) &Stack).
pose proof Data as(_&_&_&_&RM&_).
pose proof(Ycu y z _ _ _ _ _ _ _ _ _ _ _ _ SF RM)as Rz.
destruct(Yfvq bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner Before After(dispatch_snapshot s bs pl rows n bo arr tx log builder msg fence first) (YiSs s bs pl rows n bo arr tx log builder msg fence first)s t _ ev rec Fetch M Fe Low Gap ltac:(intros z' r' Eval _;change(evaluate(dispatcher,en_d)=(r',z'))in Eval;rewrite Run in Eval;injection Eval as<- <-;split;[exact(Yc2 y z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner Before After SF(ex_intro _ prior(conj(ex_intro _ rn Data)Bound)))|];split;[exact(conj Rz(Yej s y z bs tx SF Snap))|exact(YiU y z ev rec(f_equal(@Yx _)SF)Stack)])Call)as((next& (count&RowsNext) &LowNext) & (_&Finish) &_).
split;[|exact Finish].
exists next;split;[exists count,inner;exact RowsNext|exact LowNext].
Qed.
End QcUv.
Module QcUw.
Import QMm Qbe.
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
Import QbhV QbO9 QyT Qbhh QbUv QbUy QbVJ QbUz QbO5 QEU Qas QT Qcu Qap QaE QaV Qzp QQ Qba Qaq QJ Qfb Qsv QN SiteTracker Qaz Qbz Qad.
Import Q8r QcUu.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem YiU2(h t:state 64 HostMemory.HostMemory)ev bs pl rows n bo arr tx log buf msg fence first kb ws X lower r(J:state 64 HostMemory.HostMemory->Prop):let I:=fun x=>(Yjw x bs pl rows n bo arr tx log buf msg fence first ws kb X/\Yq8 h x) /\J x in(forall x y,YlR x y ->J x ->J y) -> (forall x y,globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Yeh x y(w2n kb)32 \/Yeh x y(w2n(YE bs))52 ->J x ->J y) ->mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=w2n ws ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx -> (forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))) -> (forall site f args x body ls rt v z, (f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage") ->lreach opcode h site x ->YJ site f args ->I x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->I h ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->I t.
Proof.
intros I Operand Buffer M Ev Fr Kb K88 KB Floor Order Before Gap After All Writers Init Run Good Time.
refine(YgJD h t ev I r lower M Ev Fr _ _ Init Run Good Time).
- intros x y _ Op((Pre&Motion) &Aux);split;[|exact(Operand x y Op Aux)].
exact(YiU0 h x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Op Pre Motion).
- intros site f args x body ls rt v z In At Here Pre En Body End.
cbn[YX3 List.map List.In]in In.
assert(Split:prefix_call f=true \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|Other].
2:{ exact(Writers site f args x body ls rt v z Other At Here Pre En Body End). }
destruct Pre as((Pre&Motion) &Aux).
destruct Pre as(RT&item&address&inner& (Place&Prefix) &Loc&High&Clear&Rows&Sep).
set(builder:=BuilderKeyBuffer buf).
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(hp&old&fresh&warm&Ptr&_&Lim&BT&TF&FM&MF&FH&_).
pose proof(Yk9 x ws bs item(proj1 Prefix)Place)as(_&Bound).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n hp<=scratchStart)in Lim;lia).
pose proof(eq_trans(proj2(Yo2 _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YBu At))Ev)as Ex.
destruct(YHi h x z ev kb bs site f args body ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(G&Eff).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split.
2:{ destruct Eff as[S|W];[|exact(Buffer x z G D B W Aux)].
refine(Operand x z(conj G(conj D(conj B _)))Aux).
intros a EndA;apply S;intro Bad;pose proof(Yul ev a Fr Bad);change(w2n a+8<=w2n Yy)in EndA;lia. }
destruct Eff as[S|W].
+refine(YiU0 h x z bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj G(conj D(conj B _))) (conj RT _)Motion).
*intros a EndA;apply S;intro Bad;pose proof(Yul ev a Fr Bad);change(w2n a+8<=w2n Yy)in EndA;lia.
*exists item,address,inner;exact(conj(conj Place Prefix)(conj Loc(conj High(conj Clear(conj Rows Sep))))).
+destruct(YgmY x z bs pl rows n bo arr tx log builder msg fence first ws item kb K88 KB Order Prefix G D B(or_intror W))as(_&_&_&_&Post).
split;[|exact(YiTz h x z ws item(proj1 Prefix)(proj1 Post)Motion)].
split.
*refine(YKm x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 KB Order G D B _ X RT).
intros a _ Away Safe;destruct W as[Early|Block];[exact(Early a Away)|exact(Block a Safe)].
*exists item,address,inner;refine(conj(conj _ Post)(conj Loc(conj High(conj Clear(conj _ Sep))))).
-- apply(Yhg x z ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Place).
intros u L H;destruct W as[Early|Block];[apply Early;right|apply Block;left];destruct Order;lia.
-- destruct W as[Early|Block].
++exact(Y5j x z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner kb K88 ltac:(lia)Before After G D B Early Rows).
++exact(YD2 x z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner(proj1 Order)Gap After G D B Block Rows).
Qed.
End QcUw.
Module QcUx.
Import QcP QJE QaD QcUw QzU Qvo QMm Qbe.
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
Import QbO9 QbUv QbUy QbVJ QbO5 Qas QT Qap QaE QaV QQ Qba Qaq QJ Qfb QN SiteTracker Qaz Qbz.
Import Q8r.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem YiU3(h t:state 64 HostMemory.HostMemory)ev bs pl rows n bo arr tx log buf msg fence first kb ws X lower r address lo:let J:=fun x:state 64 HostMemory.HostMemory=>Yks x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo/\QcP.account_snapshot h x bs tx in let I:=fun x=>(Yjw x bs pl rows n bo arr tx log buf msg fence first ws kb X/\Yq8 h x) /\J x in mapped h ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n kb+32<=w2n ws ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx -> (forall site x,lreach opcode h site x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs))) -> (forall site f args x body ls rt v z, (f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage") ->lreach opcode h site x ->YJ site f args ->I x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->I z) ->I h ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->I t.
Proof.
intros J I M Ev Fr Kb K88 KB Floor Order Before Gap After All Writers Init Run Good Time.
refine(YiU2 h t ev bs pl rows n bo arr tx log buf msg fence first kb ws X lower r J _ _ M Ev Fr Kb K88 KB Floor Order Before Gap After All Writers Init Run Good Time).
- intros x y Op((reg& (rn&items&Facts) &Bound) &Snap).
split.
2:{ pose proof Facts as(_&_&_&_&RM&_).
pose proof Op as(_&D&B&W).
refine(Ych h x y bs tx Snap(Y5z x y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)RM(fun _ _ R=>R)D B _)).
intros p Min End _ Safe;exact(W p End). }
destruct(YzW x y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items Before After Op(ex_intro _ reg(conj(ex_intro _ rn Facts)Bound)))as(next& (count&Result) &Low).
exists next;split;[exists count,items;exact Result|exact Low].
- intros x y G D B W((reg& (rn&items&Facts) &Bound) &Snap).
split.
2:{ pose proof Facts as(_&_&_&_&RM&_).
refine(Ych h x y bs tx Snap(Y5z x y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)RM(fun _ _ R=>R)D B _)).
intros p Min End _ Safe;destruct W as[Early|Block].
- apply Early;right;lia.
- apply Block;specialize(Safe(proj1 Order)Gap);lia. }
assert(Post:YbN y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items).
{ destruct W as[Early|Block].
- exact(Y5j x y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items kb K88 ltac:(lia)Before After G D B Early(ex_intro _ reg(conj(ex_intro _ rn Facts)Bound))).
- exact(YD2 x y bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items(proj1 Order)Gap After G D B Block(ex_intro _ reg(conj(ex_intro _ rn Facts)Bound))). }
destruct Post as(next& (count&Result) &Low).
exists next;split;[exists count,items;exact Result|exact Low].
Qed.
End QcUx.
Module QcUy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QEU Qas QjU Qb2 QT Qap QaE QQ Qba QcUS Qfb QN Qaz Qbz Q8r QcUu.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Lemma YiU4(c t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ev fl a b v ws kb X:mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->YfF c fl ev a b ->Ybi c ev msg ->Yaj bs tx ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->Yjw c bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjw t bs pl rows n bo arr tx log buf msg fence first ws kb X/\ (forall origin,Yq8 origin c ->Yq8 origin t).
Proof.
intros M Fr Ev Sk Car Links Order K88 Fit Before Gap After Run(RT&item&address&inner& (Place&Prefix) &Gaps&Loc&High&Rows&Sep).
pose proof(proj1(Yk9 c ws bs item(proj1 Prefix)Place))as Low.
destruct(YiTF c t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev fl a b v ws item kb first(n2w 0)address(w2n tx)inner M Fr Ev Sk Car Links Order Prefix Low Place K88 Fit Before Gap After Rows Run)as(_&Next&Cache&Placed&_&Keep&_).
split;[|intro origin;exact(YiTz origin c t ws item(proj1 Prefix)(proj1 Cache))].
split;[exact(Keep X RT)|].
exists item,address,inner;exact(conj(conj Placed Cache)(conj Gaps(conj Loc(conj High(conj Next Sep))))).
Qed.
End QcUy.
Module QcUz.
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
Import Qju Qas QT Qx5 QwW Qap QgJ QaE QdJ QQ Qba Qac Qaq QJ QcKD Qfb Qsv QcUy QN SiteTracker Qaz Qbz.
Import Q8r.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem YiU5(h x z:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ev kb a b ws cache X site args body ls rt v:let builder:=BuilderKeyBuffer buf in mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yaj bs tx -> (forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->lreach opcode h site x ->YJ site(strlit "warm_storage_key")args ->Yjw x bs pl rows n bo arr tx log buf msg fence first ws kb X ->QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Yjw z bs pl rows n bo arr tx log buf msg fence first ws kb X/\ (forall origin,Yq8 origin x ->Yq8 origin z).
Proof.
intros builder M Links Ev Fr Kb Low Fit Order All Cache Before Gap After Lex Here Pre En Run.
destruct(proj1(Yhze h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb Low Fit Order All Cache)x site args Lex Here)as(Name&Prefix&c&d&_& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Lex))as Mx.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yxg)as ->.
set(e:=set_locals ls(dec_clock x))in*.
refine(YiU4 e z bs pl rows n bo arr tx log buf msg fence first ev fl c d v ws kb X Mx Fr Name(All site x Lex) (Yi5 x e fl ev c d eq_refl Car)L Order Low Fit Before Gap After Run _).
exact(YyU x e bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre).
Qed.
End QcUz.
Module QcV0.
Import QcP.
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
Import Qju Qx5 QwW QgJ QdJ Qac Qaq QJ QcKD Qsv SiteTracker.
Import QEU Qas QT Qap QaE QQ Qba QcUS Qfb QN Qaz Qbz QzU QcUz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem YiU6(h x z:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first ev kb a b ws cache X site args body ls rt v:let builder:=BuilderKeyBuffer buf in mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yaj bs tx -> (forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->lreach opcode h site x ->YJ site(strlit "warm_storage_key")args ->Yjw x bs pl rows n bo arr tx log buf msg fence first ws kb X ->QJ.entry_call x(strlit "warm_storage_key")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->forall address lo,Yks x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->Yks z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo/\QcP.account_snapshot x z bs tx.
Proof.
intros builder M Links Ev Fr Kb Low Fit Order All Cache Before Gap After Lex Here Pre En Run.
destruct(proj1(Yhze h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb Low Fit Order All Cache)x site args Lex Here)as(Name&Prefix&c&d&_& (fl&Car) &L).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Lex))as Mx.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yxg)as ->.
set(e:=set_locals ls(dec_clock x))in*.
intros address lo Live.
destruct(YYT x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live)as(prior& (rn&items&Facts) &Bound).
destruct(YyU x e bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre)as(_&item&_&_& (Place&Current) &_).
pose proof(proj1(Yk9 e ws bs item(proj1 Current)Place))as Small.
destruct(YiTF e z bs pl rows n bo arr tx log builder msg fence first ev fl c d v ws item kb first(n2w 0)address lo items Mx Fr Name(All site x Lex) (Yi5 x e fl ev c d eq_refl Car)L Order Current Small Place Low Fit Before Gap After(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound))Run)as(Snap& (next& (count&Result) &Floor) &_).
split;[|exact(Ych x e z bs tx(Yej x x e bs tx eq_refl(Yjc x bs tx))Snap)].
exists next;split;[exists count,items;exact Result|exact Floor].
Qed.
End QcV0.
Module QcV1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qju QbZ QbUv QbUy QbVJ QbUz QFa QT Qcu Qap QaE QdG Qzp QdJ QQ Qba Qaq Qec Qab QcL3 QcKr QcLJ QN SiteTracker Qaz Qbz Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem YiU7 {F}(h:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache origin:mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yaj bs tx -> (forall q u,lreach opcode h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->let I:=fun x=>YyG x bs pl rows n bo arr tx log builder msg fence first kb origin in I h ->forall x site args ls,lreach opcode h site x ->YJ site(strlit "get_storage_original")args ->I(set_locals ls(dec_clock x)).
Proof.
intros M Links Ev Fr Kb Low Fit Order All Cache Before Gap After I Init x site args ls Lex Here.
assert(Move:forall u z,Yj z=Yj u ->I u ->I z).
{ intros u z E((Ix&prior&address&lo&items&OK&Rows) &Q).
split.
- split;[exact(Yek u z bs tx E Ix)|].
exists prior,address,lo,items;split;[exact OK|].
exact(Yc2 u z bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After E Rows).
- exact(Yi1y u z bs tx msg fence first origin(Ya0 u z bs tx msg fence first E)Q). }
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Bound:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
assert(Whole:YlE opcode h I YXv).
{ intros q u f argv bdy ls0 rt Visit Call Allowed En z v Run Pre.
pose proof(Move(Yj u)u eq_refl Pre)as Ready.
apply(Move z(Yj z)eq_refl).
unfold YXv in Allowed;apply orb_true_iff in Allowed as[Prefix|Warm].
- pose proof(eq_trans(proj2(Yo2 _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YBu Visit))Ev)as E.
destruct(YHi h u z ev kb bs q f argv bdy ls0 rt v M Kb Bound ltac:(destruct Order;pose proof(w2n_lt tx);lia)Visit Call Prefix En Run E(All q u Visit))as(G&Eff).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Yi1z bs pl rows n bo arr tx log builder msg fence first kb origin u z Low Fit Order Gap After G D B _(proj1 Ready)(proj2 Ready)).
destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(Yul ev ptr Fr Bad);lia.
- apply bool_decide_spec in Warm;subst f.
exact(Yi3H h u z bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache origin q argv bdy ls0 rt v M Links Ev Fr Kb Low Fit Order All Cache Gap After Visit Call Ready En Run). }
exact(Move(Yj x) (set_locals ls(dec_clock x))eq_refl(proj1(YgIi h x I site args(proj1 M)(Move h(Yj h)eq_refl Init)Whole Lex Here))).
Qed.
End QcV1.
Module QcV2.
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
Import Qju Qhe QbaA Q8D QbUv QbUw QbFk QqS Qh0 QZ QT QU QaF Qap QaE QdJ QQ Qba Qai Qaq QJ QbR Qab QcL6 Qd3 QcLG QcL7 QcL2 QcV1 QcLA QcL3 QcKr QY QN SiteTracker QG Qaz Qbz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem YiU8 input ctxt s0 k lower sys h x bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target site args body ls rt(Gd:row_guard):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys opcode h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yz,sys))) ->Ya1 start ws ->w2n ws<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YuW bs tx msg cache ->mapped h ->YgC h tx ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs ->Yaj bs tx -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yst ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhw h bs target ->YbV h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Ycm h ws bs ->w2n kb+128<=w2n ws ->w2n(YE bs)+64<=w2n log ->Y6C h bs pl rows n bo arr tx log builder msg fence first kb cache Gd ->YyG h bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd) ->lreach opcode h site x ->YJ site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->body=Ygf/\ Ya(set_locals ls(dec_clock x))(strlit "addr")target/\ YgC(set_locals ls(dec_clock x))tx/\ Yhw(set_locals ls(dec_clock x))bs target.
Proof.
intros D start Sys At U P Cut Work WS B L Loc M HeadLinks Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW Gap Sep Init Lex Call En.
pose proof(Yi2y h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache Gd M Links Ev Fr Kb K88 KB Order All Cache B Gap L Sep)as Clear.
destruct(Yi3B input ctxt s0 k lower sys h x bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target site args body ls rt Gd D Sys At U P Cut Work WS B L Loc M HeadLinks Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW ltac:(intros u p ol ort v z Visit Enter Read;exact(Clear u Yqv read_args ol Visit ltac:(split;reflexivity)))Lex Call En)as(-> &Addr&Post&_).
split;[reflexivity|split;[exact Addr|split;[exact Post|]]].
destruct(YOl h x site args Lex Call)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
destruct(Yi2f h u bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target Yqv read_args op ol ort M Links Ev Fr Kb K88 KB Order All Safe Ptr Cell Key Cache Placed PW Visit Called Enter)as(-> &Pc&C&K&Arg).
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Visit)Called Enter)as Hit.
assert(E:Yj(set_locals ls(dec_clock x))=Yj z)by(rewrite Resume;reflexivity).
apply(Yiy z _ bs target E).
apply(Yi3A z bs pl rows n bo arr tx log builder msg fence first kb h target Gd).
exact(Yi34 input ctxt s0 k lower sys(set_locals ol(dec_clock u))z bs pl rows n bo arr tx log builder msg fence first kb(h,target,Gd)target ws cache value D Sys(QY.reached_trans _ _ _ _ _ _ At Hit)U P Work WS B L C Pc Loc Order K Arg(YiU7 h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache(h,target,Gd)M Links Ev Fr Kb K88 KB Order All Cache B Gap L Init u Yqv read_args ol Visit Called) (Clear u Yqv read_args ol Visit Called)Read Cut).
Qed.
End QcV2.
Module QcV3.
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
Import QbUX Qbki QbUj QbUf QU QaE Qaxh QQ QaJ QN Qau Qat QH6 Qae Qad QaxW Qnc QcU.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem YiU9 {F}(s t:state 64 F)tx floor log kb address lo items hp outer registry count target ret:mapped s ->YHr s tx floor log kb address lo items hp outer registry count ->88<=w2n log ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address -> (eval s YFV=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YBS s hp outer target) ->evaluate(YrQ,s)=(Some(panSem.Return ret),t) ->exists stop,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n log ->YD b len x ->memory t x=memory s x.
Proof.
intros M(Count&_&Id&Live&Targets&Ptr&Keys&Inner&_&Cover&Choice)Low Addr K Table Query Run.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&Floor&Each&_) &_).
pose proof(YSc s hp outer(Yo outer)88(proj1 Ro) (or_introl(conj eq_refl eq_refl)))as Top.
set(owns:=fun(d:word 64)n=>(d=log/\n=YP) \/ (88<=w2n d/\24<=n/\w2n d+n<=w2n log)).
assert(JSize:24<=YP)by(vm_compute;discriminate).
assert(Bounds:forall d n,owns d n ->88<=w2n d/\24<=n/\w2n d+n<=w2n hp).
{ intros d n[[-> ->]|(Min&Sz&End)];lia. }
assert(Log:owns log YP)by(left;auto).
assert(Group:forall r,YaT s hp r ->w2n log+YP<=w2n(Yo r) ->Ydn s hp owns[r]).
{ intros r Tr Bound;split;[|intros q u[<-|[]][<-|[]];congruence].
intros q[<-|[]];split;[exact(proj1 Tr)|].
intros d n c k[[-> ->]|(Min&Sz&End)]Seg.
- exact(YeJ2 s hp r log YP Tr Bound _ _ c k(conj eq_refl eq_refl)Seg).
- exact(YeJ2 s hp r d n Tr ltac:(lia)_ _ c k(conj eq_refl eq_refl)Seg). }
destruct Choice as[Miss|(r&I&W&Pair)].
- assert(Q:YBS s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(YgIK s tx hp log kb outer registry target Live Early)|exact Q]. }
destruct(Ygs9 s t hp log outer target kb ret owns[]M H Base Al Fit J Cap Ro Q Table Addr(Group outer Ro Floor)ltac:(intros q[])Bounds Log K Miss Run)as(stop&row&src&Pt&Aligned&Grow&Eq&_&New&_&_&Gt&Unique&Keep&_).
exists stop;split;[exact Pt|split;[exact Aligned|split;[lia|]]];intros b len x Min Size End Cell.
exact(Keep b len x(or_intror(conj Min(conj Size End))) (or_introl End)Cell).
- destruct(Each r I)as(Tr&Earlier&Above&_).
pose proof(YeJS s hp kb r Al Tr Earlier)as Q.
destruct(YgI0 s t hp log r kb ret owns[]M H Fit J Cap Tr Q Pair K(Group r Tr Above)ltac:(intros q[])Bounds Log Run)as(stop&row&Pt&Aligned&Grow&Eq&_&_&Gt&Keep&_).
exists stop;split;[exact Pt|split;[exact Aligned|split;[lia|]]];intros b len x Min Size End Cell.
exact(Keep b len x(or_intror(conj Min(conj Size End))) (or_introl End)Cell).
Qed.
End QcV3.
Module QcV4.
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
Import QaD QbUX Qbki Qbhr QbUk QbUj QbUf QZ QU QPU QQ9 Qvo Qaa QaE Qaxh QQ QcF QcTl QcV3 QcP QazI QaJ QaR QN Qau Qat QH6 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiUA {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X:Y7 s bs tx msg fence first X ->(forall q,List.In q items ->Yau X q) ->mapped s ->YbN s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->YHr s tx floor log kb address lo items hp outer registry count ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address -> (eval s YFV=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YBS s hp outer target) ->evaluate(YrQ,s)=(Some(panSem.Return ret),t) ->88<=w2n bs ->w2n bs+80<=w2n log ->QcP.account_snapshot s t bs tx.
Proof.
intros RX Away M Rows State Addr K Table Query Run Min Before.
pose proof Rows as(prior& (rn&_&_&_&_& (top&old&fresh&warm&Lay) &Owners&Ext&_) &_).
pose proof State as(Count&_&Id&Live&Targets&Ptr&Keys&Inner&_&Cover&Choice).
pose proof Lay as(_&_&_&BT&_&_&_&_&_&_&Bl&_&_&Group0&ND&_).
destruct(YiU9 s t tx floor log kb address lo items hp outer registry count target ret M State ltac:(lia)Addr K Table Query Run)as(endhp&_&_&_&Slab).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(YiRg s t bs tx top old Dom Byte Bl _ _).
- intros i J;unfold Yl;apply(Slab bs 80);try lia.
unfold YD;rewrite Yq by(pose proof(w2n_lt log);lia);lia.
- intros peer InOld.
assert(InA:List.In peer((old++fresh)++warm))by(apply List.in_or_app;left;apply List.in_or_app;now left).
split;[exact(proj1(proj1 Group0 peer InA))|].
intros b0 size a Seg Cell.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Lay as(P&_).
unfold Yn in H,P;rewrite H in P;injection P as<-.
destruct(Ext hp old fresh warm Lay)as(_&Ne).
destruct(YgnD s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items X Lay Ext RX Away)as(Gr&Bounds).
set(owns:=fun b len=>YS bs pl rows n bo arr tx log builder fence first b len \/X b len).
set(active:=(old++fresh)++warm)in*.
assert(Log:owns log YP)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct Choice as[Miss|(r&I&W&Pair)].
+destruct(YeXi s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
assert(Q:YBS s hp outer target).
{ destruct(Query Miss)as[Early|Q];[left;exact(YgIK s tx hp log kb outer registry target Live Early)|exact Q]. }
set(rest:=YTp outer active).
assert(Group:Ydn s hp owns(outer::(items++rest))).
{ apply(YxY s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(YrZ _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yo outer<>Yo q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(YrZ _ _ _)I0)))]. }
destruct(Ygs9 s t hp log outer target kb ret owns(items++rest)M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log K Miss Run)as(stop&row&src&Pt&_&Grow&Id&_&New&_&_&Gt&Unique&Keep&Peers).
refine(Peers peer b0 size a _ Seg Cell).
apply List.in_or_app;right;apply YrZ;split;[exact InA|].
destruct(YeXh s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as(txRow&InTx&CellTx&_).
rewrite(proj2 Slot)in CellTx;injection CellTx as Eq.
rewrite Eq;unfold active in ND;rewrite<-List.app_assoc in ND.
exact(YeXB old(fresh++warm)peer txRow ND InOld(List.in_or_app _ _ _(or_introl InTx))).
+destruct(Each r I)as(Tr&Earlier&_).
destruct(Cover(Yo r)(ex_intro _ r(conj I(conj eq_refl W))))as(q&Iq&Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(Yba s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=YTp r items).
assert(Group:Ydn s hp owns(r::(rest++active))).
{ apply(YxY s hp owns(items++active));[|exact Gr].
intros q[<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(YrZ _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->Yo r<>Yo q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(YrZ _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(YeJS s hp kb r Al Tr Earlier)as Q.
destruct(YgI0 s t hp log r kb ret owns(rest++active)M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)as(stop&row&Pt&_&Grow&Id&_&_&Gt&Keep&Peers).
exact(Peers peer b0 size a(List.in_or_app _ _ _(or_intror InA))Seg Cell).
Qed.
End QcV4.
Module QcV5.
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
Import Qbki QbUf QU Qvo QaE QQ QaR QN Qau Qat QH6 Qae.
Import panProps.
Import Qhr QcD Qhe QnY QEU Qag QZ Qc8w QcV3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiUB {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X ws item:Y7 s bs tx msg fence first X ->(forall q,List.In q items ->Yau X q) ->mapped s ->YbN s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->YHr s tx floor log kb address lo items hp outer registry count ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address -> (eval s YFV=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YBS s hp outer target) ->evaluate(YrQ,s)=(Some(panSem.Return ret),t) ->88<=w2n log ->w2n bs<=w2n log ->Yay s ws item ->Ycm s ws bs -> (forall b len,YV item b len ->YU log YP b len) -> (forall b len,YV item b len ->w2n log<w2n b+len ->X b len) ->Yay t ws item/\Ycm t ws bs.
Proof.
intros RX Away M Rows State Addr K Table Query Run Low Before Live Place Gap High.
destruct(YiU9 s t tx floor log kb address lo items hp outer registry count target ret M State Low Addr K Table Query Run)as(stop&Pt&Al&Grow&Earlier).
pose proof(YhZI s t bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X RX Away M Rows State Addr K Table Query Run)as Keep.
destruct(Yk9 s ws bs item Live Place)as(Min&End).
destruct Live as(h&H&_&_&Base&R).
pose proof State as(_&_&_& (_&_&_&_&Hp&_) &_).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split.
- exists stop;refine(conj Pt(conj Al(conj(proj2 Grow)(conj Base _)))).
refine(Yjd s t hp stop ws item R(proj1 Grow)_ Dom Byte _).
+exact(Yao _ _(proj1 ws_pointer_after_init) (YrQ,s) (proj1 M)eq_refl _ _ Run).
+intros b len x Part Cell.
destruct(Yl7 s hp ws item Base R b len Part)as(Lb&Size&_).
destruct(N.lt_ge_cases(w2n log)(w2n b+len))as[Large|Small].
*destruct Part as[(-> & ->)|Seg];[lia|].
refine(Keep b len x(High b len Seg Large)_ Cell).
destruct(Gap b len Seg);[right|left];assumption.
*exact(Earlier b len x Lb Size Small Cell).
- destruct Place as(l&u&Lo&P).
pose proof R as(_& (_&Slot) &_&Room&_).
pose proof P as(tab&b&i&v&c&S&Bound&_).
unfold Yl in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Lo|].
apply(Yr7 s t ws bs l u tab P S);[now rewrite E|].
intros x Lx Ux.
apply(Earlier ws(w2n bs-w2n ws)x Min ltac:(lia)ltac:(lia));unfold YD;lia.
Qed.
End QcV5.
Module QcV6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaJ Qbkp Qbki Qbkr Qbks QbUf QU Qvo Qyg QaE QQ QaR Qat QH6.
Open Scope N_scope.
Theorem YiUC {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret hp outer registry count X:Y7 s bs tx msg fence first X ->(forall q,List.In q items ->Yau X q) ->mapped s ->YHr s tx prior log kb address lo items hp outer registry count ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->w2n kb+128<=w2n log ->lo<=w2n hp ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address -> (eval s YFV=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YBS s hp outer target) ->evaluate(YrQ,s)=(Some(panSem.Return ret),t) ->Yak t bs pl rows n bo arr tx log builder msg fence first ->YbN s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->Y7 t bs tx msg fence first X/\exists next,YbN t bs pl rows n bo arr tx prior log kb address builder msg fence first lo next/\ (forall q,List.In q next ->Yau X q).
Proof.
intros RX Sep M State Before L After Older Buf Hp Addr K Table Query Run RM Rows.
destruct(YgsW s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X RX Sep RM M Rows State Before L After Older Addr K Table Query Run)as(next& (Ext&RT&Saved) &Old&New).
pose proof(YgsV s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret M Rows State L After Older Addr K Table Query Run)as Owners.
destruct(YgsR s t bs tx prior log kb address lo items hp outer registry count msg fence first _ target ret M RX State L After Older Buf Hp Addr K Table Query Run)as(last&sources&C&Cap&Dir&Targets&Low&Change).
split;[exact RT|exists next;split;[|exact Saved];exists sources;split;[exists last|exact Low]].
refine(conj C(conj Cap(conj Dir(conj Targets(conj RM(conj Owners(conj Ext _))))))).
destruct State as(_&_&_&_&_&_&_&_&_&Cover&_).
assert(Kept:forall p,YgF registry p ->exists q,List.In q next/\Yo q=p).
{ intros p R;destruct(Cover p R)as(r&I& <-);exact(Old r I). }
destruct Change as[(_& ->)|(Two&fresh&A&_& ->)];[exact Kept|].
intros p(src& [<-|I] &Id&Width).
- rewrite<-Id,A;exact(New last C Two).
- exact(Kept p(ex_intro _ src(conj I(conj Id Width)))).
Qed.
End QcV6.
Module QcV7.
Import QEU QcV4 QcP.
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
Import QcD QfZ Qbaf Qhe Qbki QyT QbZ QbVf QFa QZ QU Qvo QaE QQ Qaj QcF QcV5 QcV6 QcKG QaJ QaR Qau Qat QaxX QH6 QaT Qae QbE Qa0 Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
  Theorem YiUD {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first prior kb address items target ret X ws item(lo:N): (forall h,Yn s h ->lo<=w2n h) ->mapped s ->YbN s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address -> (Yci s bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)) ->evaluate(YeJ5,s)=(Some(panSem.Return ret),t) ->Y7 s bs tx msg fence first X -> (forall q,List.In q items ->Yau X q) ->w2n tx+72<=w2n address ->w2n kb+128<=w2n log ->Yak t bs pl rows n bo arr tx log builder msg fence first ->Yay s ws item ->Ycm s ws bs -> (forall b len,YV item b len ->YU log YP b len) -> (forall b len,YV item b len ->w2n log<w2n b+len ->X b len) ->QcP.account_snapshot s t bs tx/\Yay t ws item/\Ycm t ws bs/\ Y7 t bs tx msg fence first X/\ exists next,YbN t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo next/\ (forall q,List.In q next ->Yau X q).
Proof.
intros Lower M R0 B A Addr Key Table Pos Run RX Away Ord Buf RM Live0 Place Gap High.
pose proof(YCQ s bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first lo items ltac:(lia)R0)as R.
destruct(Yhzi s t bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret M R B A Addr Key Table Run)as(en&fin&hp&outer&registry&count&_&Entry&Me&Re&Ad&K&T&Selected&Update&Exit).
pose proof(Ya0 s en bs tx msg fence first Entry X RX)as RE.
assert(RF:Yak fin bs pl rows n bo arr tx log builder msg fence first).
{ exact(Ya0 t fin bs tx msg fence first(eq_sym Exit)_ RM). }
assert(HighLog:lo<=w2n hp).
{ pose proof Selected as(_&_&_& (_&_&_&_&H&_) &_).
apply Lower;unfold Yn;rewrite<-(f_equal(@globals 64 _)Entry:globals en=globals s);exact H. }
assert(Query:eval en YFV=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YBS en hp outer target).
{ intro Miss.
destruct Selected as(_&_&_&Live&_).
pose proof Live as(_&Slot&_&_&H&_&_&_& (Ro&_) &_).
destruct Pos as[Created|[Early|[HighT End]]].
- right;left;exact(YgUg en bs tx msg fence first hp outer target(Yca s en bs tx msg fence first target(Ya0 s en bs tx msg fence first Entry)Created) (proj2 Slot)H Ro).
- exact(or_introl Early).
- right;right;split;[exact HighT|].
destruct(Ya0 s en bs tx msg fence first Entry X RX)as(top&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&_&Tx&_&G&_).
set(active:=(old++fresh)++warm)in*.
assert(Width:Yaw outer=20).
{ destruct(Ybv _ _ _ _(Build_record_table 32 20 24 8)Tx ltac:(cbn[tx_rows List.In];tauto))as(pre&q&post&E&Bind&Size&_).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:Yo outer=Yo q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(Yl en tx 32=Word(Yo q))in Sq;congruence).
rewrite(Yba en hp top outer q(proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
now rewrite Width.
}
split.
{ destruct(Yk9 s ws bs item Live0 Place)as(Low&Fit).
refine(Yej s fin t bs tx Exit _).
refine(Ych s en fin bs tx(Yej s s en bs tx Entry(Yjc s bs tx))_).
exact(YiUA en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X RE Away Me Re Selected Ad K T Query Update ltac:(lia)B). }
destruct(YiUB en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X ws item RE Away Me Re Selected Ad K T Query Update ltac:(lia)ltac:(lia) (Ypm s en ws item Live0(f_equal(@Yx _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)) (Ypg s en ws bs Entry Place)Gap High)as(Curr&Placed).
split;[exact(Ypm fin t ws item Curr(f_equal(@Yx _)Exit)(f_equal(@memaddrs 64 _)Exit)(f_equal(@be 64 _)Exit))|].
split;[exact(Ypg fin t ws bs Exit Placed)|].
destruct(YiUC en fin bs pl rows n bo arr tx log builder msg fence first prior kb address lo items target ret hp outer registry count X RE Away Me Selected B ltac:(lia)A Ord Buf HighLog Ad K T Query Update RF Re)as(Own&next&Rows&Sep).
split;[exact(Ya0 fin t _ _ _ _ _ Exit X Own)|].
exists next;split;[|exact Sep].
refine(Yc2 fin t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo next B A Exit _).
apply(YCQ fin bs pl rows n bo arr tx prior log kb(n2w 0)address builder msg fence first lo next);[|exact Rows].
change(w2n(n2w 0:word 64))with 0;lia.
Qed.
End QcV7.
Module QcV8.
Import QcTu QcP Qcw Qae.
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
Import QcD QfZ Qhe Qc8u QbUp QyT QGR QVT QbZ Q9M QFa QbUO Qas QT QU FirstDirectRows Qan Qvo QaF Qah QaE QQ QbF QtJ Qnz QbA4 Qac Qai QJ QbR Qec Qaj QQN QcV7 Qnu QY QaJ QaR QN Qau Qat QG QaT Qad.
Import QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_set_storage).
Theorem YiUE input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first prior address items target kb ret X sys ws item(lo:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys body s ->Ya1 start ws ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall h,Yn s h ->lo<=w2n h) ->YbN s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items ->Y7 s bs tx msg fence first X ->(forall q,List.In q items ->Yau X q) -> (forall p,Yl s tx 32=Word p ->w2n tx+72<=w2n p) ->w2n kb+128<=w2n log ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb -> ((Yci s bs tx msg fence first target/\Yb0 s bs tx) \/ (account_key_phase true s tx target/\Yfv s bs target/\ (w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)))) ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yak t bs pl rows n bo arr tx log builder msg fence first ->YoV s ws item kb bs pl rows n bo arr tx log builder msg fence first -> (forall b len,YV item b len ->YU log YP b len) -> (forall b len,YV item b len ->w2n log<w2n b+len ->X b len) ->QcP.account_snapshot s t bs tx/\Yay t ws item/\Ycm t ws bs/\ Y7 t bs tx msg fence first X/\ exists next,YbN t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo next/\ (forall q,List.In q next ->Yau X q).
Proof.
intros D start Sys FromSys Work U P Lower Rows RT Away Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint Track.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys FromSys)as Visit.
pose proof Rows as(pr& (rn&Count&Cap&Dir&Hist&Tables&_) &_).
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply Links;rewrite<-Id;exact Slot. }
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(YgHo s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(YgW s account _ _ _ _ _ _ _ _ _ _ _ _ Tables(f_equal(@memory 64 _)Entry) (f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry))as Ta.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Read)as Cut.
set(R:=fun x:state 64 HostMemory=>YbN x bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items).
pose proof(Yc2 s account bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items B L Entry Rows)as Rc.
destruct(YoN s account ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)as(Place&Prefix).
assert(Mode:account_key_phase true account tx target/\Yfv account bs target \/Yfp account tx 8 20 target/\Yfp account bs 72 20 target).
{ destruct Route as[(Created&Ix)|(Phase&Block&Pos)].
- right;exact(YlJ account bs tx msg fence first target(Yca s account bs tx msg fence first target(Ya0 s account bs tx msg fence first Entry)Created) (Yek s account bs tx Entry Ix)).
- left;exact(conj(account_key_phase_frame true s account tx target Entry Phase) (Yi7 s account bs target Entry Block)). }
destruct(YiRo input ctxt s0 k sys account after v lower ws item kb bs pl rows n bo arr tx log builder msg fence first D Sys(QY.reached_trans _ _ _ _ _ _ FromSys At)U P Read ltac:(lia)Work Sponge target Mode Arg Prefix Place)as(Placed&New).
pose proof(proj2(YiS9 input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge Ta target Mode Arg))as Sacc.
assert(Both:R after/\Ymb account after bs tx msg fence first(fun _ _=>True) /\ (Yci en bs tx msg fence first target \/w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64))).
{ destruct Route as[(Created&Ix)|(Phase&Block&Pos)].
- pose proof(Yca s account bs tx msg fence first target(Ya0 s account bs tx msg fence first Entry)Created)as Ca.
destruct(YlJ account bs tx msg fence first target Ca(Yek s account bs tx Entry Ix))as(Kp&Kb).
pose proof(YhZF(fun _ _=>True)input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge target Kp Kb Arg Ta)as Pass.
split.
{ exact(YgZL input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items D(QY.reached_trans _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge B L target Kp Kb Arg Rc). }
split;[exact Pass|left].
apply(Yca after en bs tx msg fence first target(Ya0 after en bs tx msg fence first Frame)).
exact(Yca account after bs tx msg fence first target(fun Y R=>proj1(Pass Y R))Ca).
- split.
{ exact(YgIV input ctxt s0 k account after v lower bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items D(QY.reached_trans _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge B L target(account_key_phase_frame true s account tx target Entry Phase) (Yi7 s account bs target Entry Block)Arg Rc). }
split;[|right;exact Pos].
exact(YhZE(fun _ _=>True)input ctxt s0 k account after v lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Visit At)U P Read ltac:(lia)Sponge target(account_key_phase_frame true s account tx target Entry Phase) (Yi7 s account bs target Entry Block)Arg Ta). }
destruct Both as(Ra&Pass&Pos).
destruct(Pass X(Ya0 s account _ _ _ _ _ Entry X RT))as(RaX&Keep).
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn2&_&_& (hp&outer&members&_&_&Id& (Ts2&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts2 Slot). }
pose proof(Yc2 after en bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items B L Frame Ra)as Re.
assert(EnFloor:forall h,Yn en h ->lo<=w2n h).
{ intros h Ptr.
destruct Ta as(hp&_&_&_&H&_&Lim&_).
assert(Bound:lo<=w2n hp).
{ apply Lower;unfold Yn;rewrite<-(f_equal(@globals 64 _)Entry:globals account=globals s);exact H. }
destruct(Yie(Yh guestFn_get_account_optional)account after lo v(proj1(path_mapped _ _ _ _ M At))ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (ex_intro _ hp(conj H(conj Bound Lim)))Read)as(top&Pt&Enough&_).
unfold Yn in Ptr;rewrite(f_equal(@globals 64 _)Frame:globals en=globals after)in Ptr.
rewrite Ptr in Pt;now injection Pt as<-. }
destruct(YiUD en fin bs pl rows n bo arr tx log builder msg fence first prior kb address items target ret X ws item lo EnFloor Me Re B L Ad K Ox Pos Tail(Ya0 after en _ _ _ _ _ Frame X RaX)Away Ord Buf(Ya0 t fin _ _ _ _ _(eq_sym Exit)_ RM) (Ypm after en ws item(proj1 New) (f_equal(@Yx _)Frame)(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame)) (Ypg after en ws bs Frame Placed)Disjoint Track)as(Slookup&Live&Pl&Own&next&Result&Gap).
split.
{ refine(Yej s fin t bs tx Exit _).
refine(Ych s account fin bs tx(Yej s s account bs tx Entry(Yjc s bs tx))_).
exact(Ych account en fin bs tx(Yej account after en bs tx Frame Sacc)Slookup). }
split;[exact(Ypm fin t ws item Live(f_equal(@Yx _)Exit)(f_equal(@memaddrs 64 _)Exit)(f_equal(@be 64 _)Exit))|].
split;[exact(Ypg fin t ws bs Exit Pl)|].
split;[exact(Ya0 fin t _ _ _ _ _ Exit X Own)|].
exists next;split;[|exact Gap].
exact(Yc2 fin t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo next B L Exit Result).
Qed.
Theorem YiUF input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first prior address items target kb ret X sys ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys body s ->Ya1 start ws ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbN s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)items ->Y7 s bs tx msg fence first X ->(forall q,List.In q items ->Yau X q) -> (forall p,Yl s tx 32=Word p ->w2n tx+72<=w2n p) ->w2n kb+128<=w2n log ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb -> ((Yci s bs tx msg fence first target/\Yb0 s bs tx) \/ (account_key_phase true s tx target/\Yfv s bs target/\ (w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)))) ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yak t bs pl rows n bo arr tx log builder msg fence first ->YoV s ws item kb bs pl rows n bo arr tx log builder msg fence first -> (forall b len,YV item b len ->YU log YP b len) -> (forall b len,YV item b len ->w2n log<w2n b+len ->X b len) ->Yay t ws item/\Ycm t ws bs/\ Y7 t bs tx msg fence first X/\ exists next,YbN t bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first(w2n tx)next/\ (forall q,List.In q next ->Yau X q).
Proof.
intros D start Sys FromSys Work U P Rows RT.
intros Sep Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint Track.
refine(proj2(YiUE input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first prior address items target kb ret X sys ws item(w2n tx)D Sys FromSys Work U P _ Rows RT Sep Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint Track)).
intros h H.
destruct RT as(top&_&_&_&Pt&_&_&BT&TF&FM&MF&FH&_).
unfold Yn in H,Pt;rewrite Pt in H;injection H as<-;lia.
Qed.
End QcV8.
Module QvC.
Import QcP.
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
Import Qml QcD QfZ QbZ QeK Qas QT QU Qan QaF QaE QtJ Qnz Qai QJ QbR Qec QcV8 Qfb QaJ QaR QG Qad QZ QN QbOo QbFl QzU Qvo Qat.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qae.
Local Opaque guestAst.
  Lemma YiUG {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first(w2n tx)L ->Yks s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->exists keep,YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo keep/\ forall q,List.In q keep ->List.In q L.
Proof.
intros(prior& (rn&A) &_) (other&Live&Floor).
destruct(YfzC s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior other(ex_intro _ rn(ex_intro _ L A))Live)as(small&Meet&Spec).
destruct Meet as(m&all&Key&Cap&Dir&Hist&RM&OH&_).
destruct A as(_&_&_&_&_&_&Ext&Cv).
destruct(YfZU small L)as(keep&I).
exists keep;split.
- exists small;split;[exists m|intros p Reg;exact(Floor p(proj2(proj1(Spec p)Reg)))].
refine(conj Key(conj Cap(conj Dir(conj Hist(conj RM(conj OH(conj _ _))))))).
+intros hp old fresh warm Lay.
destruct(Ext hp old fresh warm Lay)as((Each&Pair) &Ne).
assert(Sub:forall q,List.In q(keep++(old++fresh)++warm) ->List.In q(L++(old++fresh)++warm)).
{ intros q Hit;apply in_or_app;apply in_app_or in Hit as[Left|Right];[left;exact(proj1(proj1(I q)Left))|now right]. }
split;[split|].
*intros q Hit;exact(Each q(Sub q Hit)).
*intros q r A B;exact(Pair q r(Sub q A)(Sub r B)).
*intros q r A;exact(Ne q r(proj1(proj1(I q)A))).
+intros p Reg;destruct(Cv _(proj1(proj1(Spec p)Reg)))as(q&Hit&Eq).
exists q;split;[apply I;rewrite Eq;auto|exact Eq].
- intros q Hit;exact(proj1(proj1(I q)Hit)).
Qed.
Local Abbreviation body:=(Yh guestFn_set_storage).
Theorem YiUH input ctxt s0 k lower s t bs pl rows n bo arr tx log buf msg fence first X target kb ret sys ws address(lo:N):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys body s ->Ya1 start ws ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall p,Yl s tx 32=Word p ->w2n tx+72<=w2n p) ->w2n kb+128<=w2n log ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb -> ((Yci s bs tx msg fence first target/\Yb0 s bs tx) \/ (account_key_phase true s tx target/\Yfv s bs target/\ (w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)))) ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yak t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall h,Yn s h ->lo<=w2n h) ->Yjw s bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yks s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo ->Yks t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo/\QcP.account_snapshot s t bs tx.
Proof.
intros D start Sys FromSys Work U P Links Buf Sponge B L Addr Key Route Run Time RM Lower(RT&item&addr&inner&Cache&Gaps&Disjoint&High&Rows&Away)Prior.
assert(addr=address).
{ pose proof Rows as(_& (_&_&_& (hp&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &_) &_).
pose proof Prior as(_& (_&_&_&_& (_&row&_&_&_&Eq& (_& (_&Cell) &_) &_) &_) &_).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst addr.
set(builder:=BuilderKeyBuffer buf).
pose proof(proj2 Cache)as Prefix.
set(Full:=fun b len=>X b len \/YoH ws item b len).
assert(RX:Y7 s bs tx msg fence first Full).
{ refine(YeA s bs tx msg fence first Full _(Yi6 s bs tx msg fence first _ _ RT(YG4 s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix))_).
intros b len[Pkt|Part];[now left|right;now right]. }
destruct(YiUG s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner Rows Prior)as(keep&Start&Sub).
destruct(YiUE input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first first address keep target kb ret Full sys ws item lo D Sys FromSys Work U P Lower Start RX(fun q Hit=>Away q(Sub q Hit))Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint(fun b len Seg _=>or_intror(or_intror Seg)))as(Snap&_&_&_&next& (reg& (count&Result) &Floor) &_).
split;[|exact Snap];exists reg;split;[exists count,next;exact Result|exact Floor].
Qed.
End QvC.
Module QcV9.
Import QcP QvC QzU.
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
Import QVT Q8D QbZ QbFk QqS QEU Qas QT QU Qvo QaF QaE Qba Qai QJ QbR Q8r Qd3 QcUf Qn9 QcUe Qfb Qsv QN Qau Qat QG Qaz Qbz Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiUI body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys body c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yaj bs tx ->Yhw c bs addr ->Ya c(strlit "addr")addr ->88<=w2n kb ->w2n kb+128<=w2n bs -> (body=Yh guestFn_get_storage_original \/ (body=Ygf/\w2n(YE bs)+64<=w2n log/\YgC c tx/\ FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)))) ->evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) ->Yjw c bs pl rows n bo arr tx log buf msg fence first ws kb X -> (forall address lo,Yks c bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo ->Yks t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo/\QcP.account_snapshot c t bs tx) /\ Yjw t bs pl rows n bo arr tx log buf msg fence first ws kb X/\Yq8 c t.
Proof.
intros D start Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init.
set(builder:=BuilderKeyBuffer buf).
enough(Read: (forall lo item address inner,YoV c ws item kb bs pl rows n bo arr tx log builder msg fence first ->YuW bs tx msg item ->YbN c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner -> (forall c k,YV item c k ->YU log YP c k) -> (forall r,List.In r inner ->Yau(YV item)r) ->QcP.account_snapshot c t bs tx/\Ycb c t bs tx msg fence first/\ YbN t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner/\ exists post,YoV t ws post kb bs pl rows n bo arr tx log builder msg fence first/\ YuW bs tx msg post/\forall hp,Yn c hp ->Yo7 hp item post)).
{ split.
{ intros address lo Prior.
destruct Init as(_&item&active&inner&Cache&Gaps&Loc&High&Rows&Sep).
assert(active=address).
{ pose proof Rows as(_& (_&_&_& (hp&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &_) &_).
pose proof Prior as(_& (_&_&_&_& (_&row&_&_&_&Eq& (_& (_&Cell) &_) &_) &_) &_).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst active.
destruct(YiUG c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner Rows Prior)as(keep&Start&Sub).
assert(Clear:forall r,List.In r keep ->Yau(YV item)r).
{ intros q I b len u size Seg;exact(Sep q(Sub q I)b len u size(or_intror(or_intror Seg))). }
destruct(Read lo item address keep Cache Gaps Start Loc Clear)as(Snap&_& (reg& (count&Result) &Floor) &_).
split;[|exact Snap];exists reg;split;[exists count,keep;exact Result|exact Floor]. }
pose proof(fun i a l p g r j o=>proj2(Read(w2n tx)i a l p g r j o))as Only;clear Read;rename Only into Read.
split.
- exact(YiQn c t bs pl rows n bo arr tx log buf msg fence first ws kb X ltac:(lia)L Init Read).
- destruct Init as(_&item&address&inner&Cache&Gaps&Loc&High&Rows&Sep).
assert(Clear:forall r,List.In r inner ->Yau(YV item)r).
{ intros q I b len u size Seg;exact(Sep q I b len u size(or_intror(or_intror Seg))). }
destruct(Read item address inner Cache Gaps Rows Loc Clear)as(_&_&it&Pc&_&Grow).
exact(YiQs c t ws item it(proj1(proj2 Cache))(proj1(proj2 Pc))Grow). }
- intros lo item address inner(Place&Prefix)Loc Rows Log Sep.
pose proof(Yk9 c ws bs item(proj1 Prefix)Place)as(_&Bound).
destruct Choice as[->|(-> &Gap&Links&Sk)].
+exact(YiTZ(Yh guestFn_get_storage_original)input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb addr ws item v first(n2w 0)address lo inner D(or_introl eq_refl)Sys At U P Work ltac:(lia)B L Prefix Place Loc Order Key Addr K88 ltac:(lia)Rows Log Sep Run Cut).
+exact(YiTa input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb addr ws item v first(n2w 0)address lo inner D Sys At U P Work ltac:(lia)B L Prefix Place Loc Order Key Addr K88 KB Gap Links Sk Rows Log Sep Run Cut).
Qed.
Theorem YiUJ body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys body c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yaj bs tx ->Yhw c bs addr ->Ya c(strlit "addr")addr ->88<=w2n kb ->w2n kb+128<=w2n bs -> (body=Yh guestFn_get_storage_original \/ (body=Ygf/\w2n(YE bs)+64<=w2n log/\YgC c tx/\ FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)))) ->evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) ->Yjw c bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjw t bs pl rows n bo arr tx log buf msg fence first ws kb X/\Yq8 c t.
Proof.
intros D start Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init.
exact(proj2(YiUI body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log buf msg fence first kb addr ws v X D Sys At U P Work B L Order Key Addr K88 KB Choice Run Cut Init)).
Qed.
End QcV9.
Module QcVA.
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
Import Qhr QYN QyT QbNd QFa Qas QT Qag QU QaF Qap QaE QaV QcKR QQ Qbc Qay Qct QJ Qab Qaj Qfb QtD Qgz Qnc QN QJ8 Qao Q8r Qju QcUu.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiUK(s t:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:let builder:=BuilderKeyBuffer buf in let I:=fun x=>Yjw x bs pl rows n bo arr tx log buf msg fence first ws kb X/\Yq8 s x in eval s Yar=Some(ValWord(n2w 85)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) -> (forall h y r,reached Yz s(Yh guestFn_op_sstore)h ->Yj h=Yj s ->evaluate(Yh guestFn_op_sstore,h)=(r,y) ->Yah r -> (forall ret,r=Some(panSem.Return ret) ->Yj t=Yj y) ->I y/\Ya9 y ev rec) ->evaluate(Yz,s)=(None,t) ->I t.
Proof.
intros builder I Fetch M Fe Gap Low Before After Ws Body Call.
set(en_d:=Ya2 s(n2w 85)).
pose proof(Yjn Yz s s t _(proj1 M)(reached_root _ _)Fetch Call)as Dispatch.
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t _ k(proj1 M)Fetch Call W)as(z&j&J&Result).
assert(Good:exists r,evaluate(dispatcher,en_d)=(r,z) /\Yah r).
{ destruct Result as[(rv&Run&_)|(exn&h&Run&_)];[eexists;exact(conj Run Logic.I)|eexists;exact(conj Run eq_refl)]. }
destruct Good as(r&Run&Ok).
assert(Found:exists y,Yj z=Yj y/\I y/\Ya9 y ev rec).
{ assert(Hop:Ya en_d(strlit "op")(n2w 85)).
{ unfold Ya,en_d,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YBO Yz s en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exists y;split;[exact Fin|].
refine(Body h y _ Visit Eq Eval Logic.I _).
intros _ _;destruct Result as[(rv&R& -> &_)|(exn&hd&R&_)].
+exact Fin.
+fold en_d in R;rewrite Run in R;discriminate R.
- change(tag=strlit "EvmErr")in Ok;subst tag.
destruct(YBN Yz s en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exists y;exact(conj Fin(Body h y _ Visit Eq Eval eq_refl(fun ret E=>ltac:(discriminate E)))). }
destruct Found as(y&SF& ((RT&item&address&inner& (Place&Prefix) &Loc&High&Clear&Rows&Sep) &Motion) &Stack).
set(Q:=fun x:S=>memaddrs x=memaddrs y/\be x=be y/\ (forall name,List.In name Yjt ->FLOOKUP(globals x)name=FLOOKUP(globals y)name) /\ (forall a,w2n a+8<=scratchStart ->memory x a=memory y a)).
assert(Keep:forall u v,YW3 u v ->(forall a,w2n a+8<=scratchStart ->memory v a=memory u a) ->Q u ->Q v).
{ intros u v Frame Write(Dom&Byte&Keys&Words).
assert(Data:memaddrs v=memaddrs u/\be v=be u/\ (forall name,List.In name Yjt ->FLOOKUP(globals v)name=FLOOKUP(globals u)name)).
{ destruct Frame as[E|(_&D&B&K&_)];[|exact(conj D(conj B K))].
split;[exact(f_equal(@memaddrs 64 _)E)|split;[exact(f_equal(@be 64 _)E)|]].
intros;now rewrite(f_equal(@globals 64 _)E:globals v=globals u). }
destruct Data as(D&B&K).
split;[now rewrite D|split;[now rewrite B|split]].
- intros name A;now rewrite K,Keys by exact A.
- intros a H;now rewrite Write,Words by exact H. }
destruct(Yfvq bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner Before After Q Keep s t _ ev rec Fetch M Fe Low Gap ltac:(intros z' r' Eval _;change(evaluate(dispatcher,en_d)=(r',z'))in Eval;rewrite Run in Eval;injection Eval as<- <-;split;[exact(Yc2 y z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner Before After SF Rows)|];split;[refine(Keep y z(or_introl SF)_ _);[intros;now rewrite(f_equal(@memory 64 _)SF:memory z=memory y)|unfold Q;repeat split;intros;reflexivity]|exact(YiU y z ev rec(f_equal(@Yx _)SF)Stack)])Call)as(Next& (Dm&Byte&Keys&Words) &_).
assert(PC:YbV t ws item kb bs pl rows n bo arr tx log builder msg fence first).
{ refine(YzN ws item kb bs pl rows n bo arr tx log builder msg fence first y t _ _ Dm Byte Words Prefix).
+intros name A;apply Keys;apply in_or_app;now left.
+rewrite(Yao _ _(proj1 ws_pointer_after_init) (Yz,s)(proj1 M)eq_refl _ _ Call).
pose proof(proj1 Prefix)as(_&_&_&_&_&Wy&_).
exact(eq_trans Ws(eq_sym Wy)).
}
split;[|exact(YiTz s y t ws item(proj1 Prefix)(proj1 PC)Motion)].
split;[exact(Yji y t bs tx msg fence first X RT Dm Byte Keys Words)|].
exists item,address,inner;refine(conj(conj _ PC)(conj Loc(conj High(conj Clear(conj Next Sep))))).
- apply(Yhg y t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Place).
pose proof Prefix as(_&_&_&hp&_&_&_& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
change(w2n hp<=scratchStart)in Max;intros;apply Words;lia.
Qed.
End QcVA.
Module QcVB.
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
Import QT Qav QaM Qkm Qaq QjJ SiteTracker QbVg.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Definition no_setter:=excludes_site(fun _=>false)(fun f=>negb(bool_decide(f=strlit "set_storage"))).
Lemma YiUL {F} p(s:state 64 F)q u args:lreach p s q u ->YJ q(strlit "set_storage")args ->no_setter p=true ->False.
Proof.
intros Lex Here Absent.
assert(B:no_setter q=true).
{ clear Here;induction Lex as[|a b c d L IH Step];[exact Absent|].
destruct Step;unfold no_setter in*;cbn[excludes_site]in IH;try apply andb_true_iff in IH as[_ IH];try apply andb_true_iff in IH as[U V];try exact IH;try assumption;destruct(negb _);assumption. }
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];unfold no_setter in B;cbn[excludes_site]in B;repeat match type of B with context[match ?o with _=>_ end]=>destruct o end;discriminate B.
Qed.
Fixpoint setter_tail(p:prog 64):option(prog 64):=if YgJg p then Some p else match p with|Dec _ _ _ b=>setter_tail b|DecCall _ _ f _ b=>if bool_decide(f=strlit "set_storage")then None else setter_tail b|Seq a b=>if no_setter a then setter_tail b else None|_=>None end.
Lemma YiUM {F} p:forall(s x:state 64 F)q args,setter_tail p=Some YgJi ->lreach p s q x ->YJ q(strlit "set_storage")args ->caller_path YgJg YgJi x p s/\ q=panLang.Call(Some(None,None))(strlit "set_storage")YgJh.
Proof.
assert(Base:forall a(s x:state 64 F)q args,a=YgJi ->lreach a s q x ->YJ q(strlit "set_storage")args ->caller_path YgJg YgJi x a s/\ q=panLang.Call(Some(None,None))(strlit "set_storage")YgJh).
{ intros a s x q args ->Lex Here.
destruct(YdW _ _ _ _ _ Lex)as[[->_]|[L|(u&_&L)]];[contradiction| |].
- destruct(YeOY _ _ _ _ _ _ L)as[[-> ->]|(? & ? & ? & ? & ? & ? & ? & ? & ? & ? &Bad&_)];[split;[constructor|];reflexivity|discriminate Bad].
- exfalso;exact(YiUL _ _ _ _ _ L Here eq_refl). }
induction p;intros st sx prog0 actual Check Lex Here;cbn[setter_tail]in Check;try discriminate Check.
all:try(destruct(YgJg _)eqn:Mark in Check; [apply(f_equal(fun o=>match o with Some v=>v|None=>YgJi end))in Check;cbn in Check;rename Check into E;exact(Base _ _ _ _ _ E Lex Here)|]).
all:try discriminate Check.
- destruct(Ymr _ _ _ _ _ _ _ Lex)as[[->_]|(v&E&Sh&L)];[contradiction|].
destruct(IHp _ _ _ _ Check L Here)as(Path&Eq).
split;[eapply after_dec;eassumption||reflexivity|exact Eq].
- destruct(no_setter p1)eqn:No in Check;[|discriminate Check].
destruct(YdW _ _ _ _ _ Lex)as[[->_]|[L|(u&A&L)]];[contradiction|exfalso;exact(YiUL _ _ _ _ _ L Here No)|].
destruct(IHp2 _ _ _ _ Check L Here)as(Path&Eq).
split;[eapply Yxi;eassumption|exact Eq].
- destruct(bool_decide _)eqn:No in Check;[discriminate Check|].
destruct(Yfy _ _ _ _ _ _ _ _ Lex)as[[->_]|(b&ls&rt&v&u&E&Run&Sh&Rt&L)].
+destruct Here as[Eq _];rewrite Eq in No;discriminate No.
+destruct(IHp _ _ _ _ Check L Here)as(Path&Eq).
split;[eapply after_bind;eassumption||reflexivity|exact Eq].
Qed.
Lemma YiUN:setter_tail(Yh guestFn_op_sstore)=Some YgJi.
Proof. vm_compute;reflexivity. Qed.
End QcVB.
Module QcVC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiP QhA.
Import lemmas.
Import panLang.
Import Qag.
Import Parameters.
Import alignment.
Import QaX Qc7.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QfM Qe7 QaNv QNn QaNw Qnb QaNx QaNz QPX Qt3 QaT QaQ QaZf QbV QaZg Qa9 Qat QED QdY Qag QhX QiN Qaaw Qaax Qab1 QEC QRR Qab2 Qc7 QhW.
Import SourceSemantics.
Example witness_withdrawal_globals:forallb(fun k=>forallb(Qag.entry_ok k Yr6)(functions guestAst)&&keeps_key k Yr6 after_block_read)Yys=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst Yi.
End QcVC.
Module QcVD.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY.
Import list.
Import QJ Qdc ProtectedGlobal QaM.
Import extra.
Import Parameters.
Import QaY.
Definition mpt_ssz_start:=discard "ssz_init" [].
Import Qaxc Qaxd Qab QbVg.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
End QcVD.
Module QcVE.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY.
Import list.
Import QJ Qdc ProtectedGlobal QaM.
Import extra.
Import Parameters.
Import QaY.
Definition mpt_ssz_start:=discard "ssz_init" [].
Import Qaxc Qaxd Qab QbVg.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Import QcVD.
Local Opaque guestAst.
Definition YiUO:=Seq(discard "pc_add"[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))):prog 64.
End QcVE.
Module QcVF.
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
Import Qa9 Qat QT QN Qha Qab QaT QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qef QEH.
Import SiteTracker.
Import Permutation.
Import lemmas.
Import QiN QaQ.
Import QEC Qic.
Import SourceSemantics.
Local Opaque guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Import QcVE Qam QaK QaO QeL QCv.
Lemma YiUP {F}(s t:state 64 F)frame ret:code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord frame) ->evaluate(YiUO,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\forall a,a<>frame ->memory t a=memory s a.
Proof.
intros C Ev Run;destruct(YaSq _ _ _ _ _ _ s t ret C(proj2 YaSs)Run)as(rv&u&Pc&Finish).
pose proof(Ykz _ _ _ _ Finish)as Frame.
lazymatch type of Pc with evaluate(_,?x)=_=>set(en:=x)in*end.
change(FLOOKUP(globals en)(strlit "ev")=Some(ValWord frame))in Ev.
unfold Yh in Pc;cbn[guestFn_pc_add body]in Pc.
destruct(Yc4 _ _ _ _ _ _ Pc)as(v&Write&Return).
destruct(Yvb _ _ _ _ Write)as(value&V);destruct(YB5 _ _ _ _ V)as(x&y&_&_& ->).
destruct(YbT _ _ _ _ _ _(YdQ en _ frame 0 Ev)V Write)as(_&_&Keep).
destruct(Ybr _ _ _ _ Write)as(_&G).
pose proof(Ykz _ _ _ _ Return)as Exit.
assert(E:Yj t=Yj v)by exact(eq_trans Frame Exit).
split;[change(globals(Yj t)=globals en);rewrite E;exact G|].
intros a Ne;change(memory(Yj t)a=memory en a);rewrite E;apply Keep;rewrite(proj1 WORD_ADD_0);congruence.
Qed.
End QcVF.
Module QcVG.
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
Import Qji QT QaO Qam QaG QaV QCv Qf2 Qaf Qaq QJ QgY Qab QcVB Qic Qbh QaJ QN SiteTracker QcVF QbVg QcVE Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Lemma YiUQ {F}(h x z y:state 64 F)site args body ls rt v r:code h=Yi ->evaluate(opcode,h)=(r,y) ->Yah r ->lreach opcode h site x ->YJ site(strlit "set_storage")args ->QJ.entry_call x(strlit "set_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->exists ret u fin,r=Some(panSem.Return ret) /\Yj u=Yj z/\ code u=Yi/\evaluate(YiUO,u)=(Some(panSem.Return ret),fin) /\ Yj y=Yj fin.
Proof.
intros C Run Good Lex Here En Writer.
destruct(YiUM _ _ _ _ _ YiUN Lex Here)as(Path&Eq).
subst site;destruct Here as(_& <-).
pose proof(YN _ _ C _ _(Y8 _ _ _ _ Lex))as Cx.
destruct(evaluate(YgJi,x))as[out fin]eqn:Tail.
destruct(Ykq _ _ _ _ _ Path _ _ Tail)as(last&Eval&Exit).
rewrite Run in Eval;injection Eval as<- <-.
unfold YgJi in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
rewrite fix_clock_evaluate in Tail.
destruct En as(vs&Args&Look&Tick).
match type of Tail with context[evaluate(?call,x)]=>rewrite(evaluate_eqn call)in Tail end.
cbn[evaluate_body]in Tail;rewrite Args,Look in Tail.
destruct(clock x=?0)eqn:Zero;[apply N.eqb_eq in Zero;contradiction|].
rewrite fix_clock_evaluate,Writer in Tail.
destruct(negb _)in Tail;[injection Tail as Bad _;subst r;contradiction|].
set(u:=set_locals(locals x)z).
change(evaluate(YiUO,u)=(r,fin))in Tail.
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Writer)Cx)).
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- exists ret,u,fin;exact(conj eq_refl(conj eq_refl(conj Cu(conj Tail Exit)))).
- change(tag=strlit "EvmErr")in Good;subst tag.
exfalso;exact(YjH(YiUO,u)Cu ltac:(vm_compute;reflexivity)_ _ Tail exn eq_refl).
Qed.
Lemma YiUR {F}(z u fin t:state 64 F)ret ev bs pl rows n bo arr tx log builder msg fence first:Yj u=Yj z ->code u=Yi ->evaluate(YiUO,u)=(Some(panSem.Return ret),fin) ->Yj t=Yj fin ->YF fin ev ->scratchStart<=w2n ev ->Yak t bs pl rows n bo arr tx log builder msg fence first ->Yak z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros U C Run T Act Low Tables.
assert(G:globals fin=globals u).
{ destruct(YaSq _ _ _ _ _ _ u fin ret C(proj2 YaSs)Run)as(rv&endpc&Pc&Finish).
unfold Yh in Pc;cbn[guestFn_pc_add body]in Pc.
destruct(Yc4 _ _ _ _ _ _ Pc)as(v&Write&Return).
pose proof(eq_trans(Ykz _ _ _ _ Finish)(Ykz _ _ _ _ Return))as Eq.
change(globals(Yj fin)=globals u);rewrite Eq;exact(proj2(Ybr _ _ _ _ Write)). }
unfold YF in Act;rewrite G in Act.
destruct(YiUP u fin ev ret C Act Run)as(_&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Ycu u z bs pl rows n bo arr tx log builder msg fence first(eq_sym U)_).
pose proof(Ycu t fin bs pl rows n bo arr tx log builder msg fence first(eq_sym T)Tables)as Post.
pose proof Post as(hp&old&fresh&warm&Ptr&A&Bound&_).
refine(YXQ fin u bs pl rows n bo arr tx log builder msg fence first hp hp Post Ptr _ A(conj(N.le_refl _)Bound)_ _(eq_sym D)(eq_sym B)_).
- unfold Yn;rewrite<-G;exact Ptr.
- now rewrite G.
- now rewrite G.
- intros a H;symmetry;apply Words;change(w2n hp<=scratchStart)in Bound;intro E;subst a;lia.
Qed.
End QcVG.
Module QcVH.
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
Import Qml QcD QfZ QbZ QeK Qas QT QU Qan QaF QaE QtJ Qnz Qai QJ QbR Qec QcV8 Qfb QaJ QaR QN QG Qad QZ QcKr Q8r QcUu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_set_storage).
Theorem YiUS input ctxt s0 k lower s t bs pl rows n bo arr tx log buf msg fence first X target kb ret sys ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys body s ->Ya1 start ws ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall p,Yl s tx 32=Word p ->w2n tx+72<=w2n p) ->w2n kb+128<=w2n log ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb -> ((Yci s bs tx msg fence first target/\Yb0 s bs tx) \/ (account_key_phase true s tx target/\Yfv s bs target/\ (w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)))) ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yak t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Yjw s bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjw t bs pl rows n bo arr tx log buf msg fence first ws kb X/\ (forall origin,Yq8 origin s ->Yq8 origin t).
Proof.
intros D start Sys FromSys Work U P Links Buf Sponge B L Addr Key Route Run Time RM(RT&item&address&inner&Cache&Gaps&Disjoint&High&Rows&Away).
set(builder:=BuilderKeyBuffer buf).
pose proof(proj2 Cache)as Prefix.
set(Full:=fun b len=>X b len \/YoH ws item b len).
assert(RX:Y7 s bs tx msg fence first Full).
{ refine(YeA s bs tx msg fence first Full _(Yi6 s bs tx msg fence first _ _ RT(YG4 s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix))_).
intros b len[Pkt|Part];[now left|right;now right]. }
destruct(YiUF input ctxt s0 k lower s t bs pl rows n bo arr tx log builder msg fence first first address inner target kb ret Full sys ws item D Sys FromSys Work U P Rows RX Away Links Buf Sponge B L Addr Key Route Run Time RM Cache Disjoint(fun b len Seg _=>or_intror(or_intror Seg)))as(Live&Placed&Own&next&Result&Gap).
split;[|intro origin;exact(YiTz origin s t ws item(proj1 Prefix)Live)].
split;[exact(YeA t bs tx msg fence first X Full Own(fun b len Pkt=>or_introl Pkt))|].
exists item,address,next;refine(conj(conj Placed _)(conj Gaps(conj Disjoint(conj High(conj Result Gap))))).
destruct Prefix as(_&Sep&KeyGap&_).
refine(YRo t ws item kb bs pl rows n bo arr tx log builder msg fence first Live Sep KeyGap _).
refine(YeA t bs tx msg fence first _ _(Yi6 t bs tx msg fence first _ Full RM Own)_).
intros b len[Part|Part];[now left|right;now right].
Qed.
Lemma YiUT {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kb:Yi1v s bs pl rows n bo arr tx log builder msg fence first kb(fun addr _=>w2n tx+72<=w2n addr) ->forall p,Yl s tx 32=Word p ->w2n tx+72<=w2n p.
Proof.
intros(_&prior&addr&lo&inner&Floor&reg& (rn&_&_&Dir&_) &_)p At.
destruct Dir as(hp&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
rewrite At in Slot;injection Slot as Eq;now rewrite Eq,Id.
Qed.
End QcVH.
Module QcVI.
Import QcP QvC Qae QzU.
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
Import Qjr QbZd QfZ QbaA QbZ QbaP Qh0 Qas QZ QT Qan QaF Qap QmG QaE Qf8 QQ QtJ Qnz Qai Qaq QJ QbR Qec QcL3 QcKr Qfb Qsv QcVH QY QaJ QN SiteTracker QG Qad.
Import Q8r.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiUU input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let s:=set_locals ls(dec_clock x)in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->w2n kb+128<=w2n log ->mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->Yst ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "set_storage")args ->QJ.entry_call x(strlit "set_storage")args p ls rt ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YyG x bs pl rows n bo arr tx log builder msg fence first kb(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) ->evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->Yak z bs pl rows n bo arr tx log builder msg fence first ->Yjw x bs pl rows n bo arr tx log buf msg fence first ws kb X -> (forall address lo,(forall hp,Yn x hp ->lo<=w2n hp) ->Yks x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo ->Yks z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo/\QcP.account_snapshot x z bs tx) /\ Yjw z bs pl rows n bo arr tx log buf msg fence first ws kb X/\ (forall origin,Yq8 origin x ->Yq8 origin z).
Proof.
intros D start builder s Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L(Input&Mode0)Run Time RM Bundle.
destruct(YRS h x ev cm target kb site args p ls rt Map Fr Ev Kb Fit Safe Ptr Cell At Here En)as(Body&Addr&Key);subst p.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Visit.
pose proof(YyU x s bs pl rows n bo arr tx log buf msg fence first ws kb X B L(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Bundle)as Init.
pose proof Init as(_&_&_&_&_&_&_&_& (_& (_&_&_&_&_&Tables&_) &_) &_).
pose proof(Yek x s bs tx eq_refl(proj1 Input))as Ix.
pose proof(proj2(Yi1y x s bs tx msg fence first(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) (Ya0 x s bs tx msg fence first eq_refl)Mode0))as Query.
change(Ycv bs target \/Yci s bs tx msg fence first target)in Query.
assert(ModeKey:(Yci s bs tx msg fence first target/\Yb0 s bs tx) \/ (account_key_phase true s tx target/\Yfv s bs target/\ (w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)))).
{ destruct Query as[Sep|Created];[right|left;exact(conj Created Ix)].
assert(Mode:Qf8.Yet s bs tx target).
{ destruct Sep as[Early|High];[exact(transfer_low_key s bs pl rows n bo arr tx log builder msg fence first target Tables Ix Early)|now left]. }
destruct(Ygo s bs tx target Ix Mode)as(T&Bl).
refine(conj T(conj Bl _));destruct Sep;[left;lia|now right].
}
split.
{ intros address lo Lower Live.
destruct(YiUH input ctxt s0 k lower s z bs pl rows n bo arr tx log buf msg fence first X target kb v sys ws address lo D Sys(reached_trans _ _ _ _ _ _ Path Visit)Work U Pair(YiUT x bs pl rows n bo arr tx log builder msg fence first kb Input)Room Low B L Addr Key ModeKey Run Time RM Lower Init(YYT x s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Live))as(Next&Snap).
exact(conj Next(Ych x s z bs tx(Yej x x s bs tx eq_refl(Yjc x bs tx))Snap)). }
exact(YiUS input ctxt s0 k lower s z bs pl rows n bo arr tx log buf msg fence first X target kb v sys ws D Sys(reached_trans _ _ _ _ _ _ Path Visit)Work U Pair(YiUT x bs pl rows n bo arr tx log builder msg fence first kb Input)Room Low B L Addr Key ModeKey Run Time RM Init).
Qed.
Theorem YiUV input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let s:=set_locals ls(dec_clock x)in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->w2n kb+128<=w2n log ->mapped h ->YH ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->Yst ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->lreach(Yh guestFn_op_sstore)h site x ->YJ site(strlit "set_storage")args ->QJ.entry_call x(strlit "set_storage")args p ls rt ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YyG x bs pl rows n bo arr tx log builder msg fence first kb(h,target,((fun addr _=>w2n tx+72<=w2n addr):row_guard)) ->evaluate(p,s)=(Some(panSem.Return v),z) ->lower<=clock z ->Yak z bs pl rows n bo arr tx log builder msg fence first ->Yjw x bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjw z bs pl rows n bo arr tx log buf msg fence first ws kb X/\ (forall origin,Yq8 origin x ->Yq8 origin z).
Proof.
intros D start builder s Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Input Run Time RM Bundle.
exact(proj2(YiUU input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log buf msg fence first X target kb ws ev cm site args p ls rt v D Sys Path U Pair Work Room Map Fr Ev Kb Fit Safe Ptr Cell At Here En Low B L Input Run Time RM Bundle)).
Qed.
End QcVI.
Module QcVJ.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import HostMemory.
Import QcD Qqp QT Qav Qce QbH Qdc Qe3 Qfd Qaq QJ Q8r QaS QN Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Definition YiUW(p:prog 64):bool:=match p with|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "get_storage" \/f=strlit "get_storage_original") |_=>false end.
Local Example store_floor_checks:forallb(YaD YiUW writer_family)(functions guestAst)=true/\ check_marks[]opcode=true/\Yg8 opcode=true/\ excludes_site Ynb Yno opcode=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YiUX {F}(s x:state 64 F)low site f args:code s=Yi ->YaJ low(globals s) ->reached opcode s site x ->YJ site f args ->(f=strlit "get_storage" \/f=strlit "get_storage_original") ->YaJ low(globals x).
Proof.
intros Code Init At Here Name.
destruct store_floor_checks as(Table&Marks&Pure&NoInit).
assert(NoReset:forall p z a,reached opcode s p z ->YJ p(strlit "mem_init")a ->False).
{ intros p z a Visit Hit;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaR _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct p;cbn[YJ]in Hit;try contradiction;destruct Hit as[->_];discriminate Off. }
refine(Yom opcode s low Code NoReset YiUW Table Marks Pure Init site x At _).
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];destruct Name as[->| ->];reflexivity.
Qed.
Lemma YiUY {F}(s x y:state 64 F)site f args ws mid:code s=Yi ->reached opcode s site x ->YJ site f args -> (f=strlit "get_storage" \/f=strlit "get_storage_original") ->FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->Yay x ws mid ->Yq8 s x ->Yq8 x y ->Yq8 s y.
Proof.
intros Code At Call Name Same Mid First Second hp w item next H A B.
pose proof Mid as(h&Ptr&Rest).
pose proof A as(h0&P&Al&Cap&Data).
unfold Yn in H,P;rewrite H in P;injection P as<-.
destruct(YiUX s x(w2n hp)site f args Code(ex_intro _ hp(conj H(conj(N.le_refl _)Cap)))At Call Name)as(h1&PH&Low&_).
unfold Yn in Ptr;rewrite Ptr in PH;injection PH as<-.
assert(Eq:w=ws).
{ destruct Data as(_&K&_).
destruct Rest as(_&_&_&Kx&_).
rewrite Same,K in Kx;now injection Kx. }
subst w.
intros b len Min Size Bound Clear.
exact(Second h ws mid next Ptr Mid B b len Min Size(N.le_trans _ _ _ Bound Low) (First hp ws item mid H A Mid b len Min Size Bound Clear)).
Qed.
End QcVJ.
Module QcVK.
Import QcP QaD Qct QaV QcUv QcUx QcV0 QzU Qae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import SourceSemantics.
Import QaD QgA Qlu QD4 QI5 Qe5 QyT Q8D Qdl QbZ QeK QbVf QFa QbFk QqS Qh0 Qas QZ QT QhH QBS QeY QdM Qan Qmj QaF Qap QaG QbD Qah Qzs Qyf QaE Qfp Qs4 QdJ QQ QbF Qac QhV Qai Qaq QJ Qec Qab Qaj QcL6 Qd3 QcV2 QTe QcL2 QcL3 QcKr QfJ Qux Qfb QcUw Qsv QcV9 QcVA QcVG QcS8 QcUz QcVI QcLK Qey QY QaJ QaR QN SiteTracker QG Qaz Qbz QoX QaT Qcp.
Import Q8r QcVJ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem YiUZ input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak addr0 low:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let frames:=(ev,rec)::tail in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yav s ->YcA bs tx msg fence first s ev ->lower<=clock t ->Yxx lower s ev rec ->Yad s ev ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Yf9 bs pl rows n bo arr tx log buf msg fence first s frames -> (exists owns,Y7 s bs tx msg fence first owns/\ forall p r,List.In(p,r)frames ->forall b len,YcF s p b len ->owns b len/\w2n msg+176<=w2n b) ->Ycx s bs tx msg fence first frames ->w2n YG<=w2n bs ->Yak t bs pl rows n bo arr tx log builder msg fence first -> (forall h site x args,reached Yz s opcode h ->lreach opcode h site x ->YJ site(strlit "set_storage")args ->forall hp,Yn x hp ->low<=w2n hp) ->Yks s bs pl rows n bo arr tx first log(n2w 0)addr0 builder msg fence first low -> (Yks t bs pl rows n bo arr tx first log(n2w 0)addr0 builder msg fence first low/\QcP.account_snapshot s t bs tx) /\ ((forall p r,List.In(p,r)frames ->forall b len,YcF t p b len ->YcF s p b len) ->Yf9 bs pl rows n bo arr tx log buf msg fence first t frames/\Yq8 s t).
Proof.
intros D start builder frames Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Res Sponge RuntimeEnd LowAt LiveS.
set(P0:=fun x:state 64 HostMemory.HostMemory=>Yks x bs pl rows n bo arr tx first log(n2w 0)addr0 builder msg fence first low).
pose proof X as(St& (Act&_) &Place).
pose proof(Yi0X input ctxt s0 k s ev rec lower bs pl rows n bo arr tx log builder msg fence first aa ak D Site St Fr L Memory)as Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&Lo&Al&B&Key&Space).
rewrite Bs in B;injection B as<-.
destruct(YfT input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as(Left&Right).
change(w2n hp<=scratchStart)in Lim.
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Storage)Key)as(Order&ws&item&WS&Work&PW&Loc&Placed&Cache&_).
pose proof(YBw s bs pl rows n bo arr tx log buf msg fence first frames ws item kb Storage Owner Res ltac:(lia)Cache)as Init.
pose proof(proj1 Cache)as(_&_&_&_&_&Name&_).
enough(Branch:forall h z r,reached Yz s opcode h ->Yj h=Yj s ->evaluate(opcode,h)=(r,z) ->Yah r -> (forall ret,r=Some(panSem.Return ret) ->Yj t=Yj z) -> ((Yjw z bs pl rows n bo arr tx log buf msg fence first ws kb(YnF s frames) /\Yq8 s z) /\P0 z/\QcP.account_snapshot h z bs tx) /\ Ya9 z ev rec).
{ split.
- refine(YiU1 s t ev rec bs pl rows n bo arr tx log buf msg fence first addr0 low Fetch Ms Fr Gap(YcS s ev rec St)Before After _ Run).
intros h z r At E Body Flow Returned.
destruct(Branch h z r At E Body Flow Returned)as((_&Post&Snap) &Stack).
exact(conj(conj Post(Ych s h z bs tx(Yej s s h bs tx E(Yjc s bs tx))Snap))Stack).
- intro Back.
destruct(YiUK s t ev rec bs pl rows n bo arr tx log buf msg fence first ws kb(YnF s frames)Fetch Ms Fr Gap(YcS s ev rec St)Before After Name(fun h z r At E Body Flow Returned=>let Q:=Branch h z r At E Body Flow Returned in conj(proj1(proj1 Q))(proj2 Q))Run)as(Post&Motion).
split;[|exact Motion].
refine(YiPV t bs pl rows n bo arr tx log buf msg fence first frames ws kb(YnF s frames)Post _).
intros p r In b len Alloc;exists p,r;exact(conj In(Back p r In b len Alloc)). }
intros h z r At E Body Flow Returned.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Body)as Bound.
assert(All:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u Here;pose proof(reached_trans _ _ _ _ _ _ At Here)as Path.
destruct(Ykt input ctxt s0 k s p u D Site Path)as(b&Hb&Sk).
rewrite(Yvm s u _(proj1 Ms)Path),Bs in Hb;injection Hb as<-;exact Sk. }
assert(K:FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb))by(now rewrite(f_equal(@globals _ _)E:globals h=globals s)).
assert(Start:store_scratch s ev rec l z).
{ refine(YiMK s h z ev rec kb bs lower r l Mh Fr Gap K ltac:(lia)ltac:(lia)All(Frames h At E)_ Body Flow ltac:(lia)).
split;[exact(Yho s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))|].
split;[exact(placeP_data s h ev rec l(f_equal(@Yx _)E)(conj St Place))|].
intros p _ _ _ Cell;exact(cellP_data s h ev rec p _(f_equal(@Yx _)E)Cell). }
assert(Writers:forall site args x body ls rt v y,lreach opcode h site x ->YJ site(strlit "set_storage")args ->QJ.entry_call x(strlit "set_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->Yak y bs pl rows n bo arr tx log builder msg fence first).
{ intros site args x body ls rt v y Lex Here En Writer.
destruct(YiUQ h x y z site args body ls rt v r(proj1 Mh)Body Flow Lex Here En Writer)as(ret&u&fin&Result&U0&Cu&Ep&Z).
refine(YiUR y u fin t ret ev bs pl rows n bo arr tx log builder msg fence first U0 Cu Ep(eq_trans(Returned ret Result)Z)_ _ RuntimeEnd).
- unfold YF;rewrite<-(f_equal(@globals 64 _)Z:globals z=globals fin).
exact(proj1(proj1(proj1(proj1(proj1 Start))))).
- pose proof(YcS s ev rec St);lia. }
split;[|exact(proj1(proj1(proj1(proj1 Start))))].
enough(Post:(Yjw z bs pl rows n bo arr tx log buf msg fence first ws kb(YnF s frames) /\Yq8 h z) /\P0 z/\QcP.account_snapshot h z bs tx).
{ destruct Post as((Out&Motion) &LiveZ);exact(conj(conj Out(YiQt s h z z E eq_refl Motion))LiveZ). }
assert(Ev:FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal(@globals _ _)E:globals h=globals s);exact(proj1(proj1 St)). }
change sourceBase with 2701131776 in Lo.
refine(YiU3 h z ev bs pl rows n bo arr tx log buf msg fence first kb ws(YnF s frames)lower r addr0 low Mh Ev Fr K ltac:(lia)Space ltac:(lia)Order Before Buffer After(fun site x Lex=>All site x(Y8 _ _ _ _ Lex))_ _ Body Flow ltac:(lia)).
{ intros site f args x body ls rt v y Choice Lex Here((Pre&Prior) &LiveX&SnapX)En RunY EndY.
set(BundleY:=Yjw y bs pl rows n bo arr tx log buf msg fence first ws kb(YnF s frames)).
assert(Still:BundleY/\ (forall origin,Yq8 origin x ->Yq8 origin y) ->BundleY/\Yq8 h y).
{ intros(R&T);exact(conj R(T h Prior)). }
assert(ReadStep:(f=strlit "get_storage" \/f=strlit "get_storage_original") -> ((forall ad lo,Yks(set_locals ls(dec_clock x))bs pl rows n bo arr tx first log(n2w 0)ad builder msg fence first lo ->Yks y bs pl rows n bo arr tx first log(n2w 0)ad builder msg fence first lo/\QcP.account_snapshot(set_locals ls(dec_clock x))y bs tx) /\ BundleY/\Yq8 x y) ->(BundleY/\Yq8 h y) /\P0 y/\QcP.account_snapshot h y bs tx).
{ intros NameF(Next&R&Transfer).
split.
2:{ destruct(Next addr0 low(YYT x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl LiveX))as(Ry&Sy).
exact(conj Ry(Ych h(set_locals ls(dec_clock x))y bs tx(Yej h x(set_locals ls(dec_clock x))bs tx eq_refl SnapX)Sy)). }
destruct Pre as(_&nowitem&_&_& (_&Prefix) &_).
pose proof(proj1 Prefix)as(_&_&_&_&_&Wsx&_).
assert(Wsh:FLOOKUP(globals h)(strlit "ws")=Some(ValWord ws)).
{ rewrite(f_equal(@globals _ _)E:globals h=globals s);exact Name. }
exact(conj R(YiUY h x y site f args ws nowitem(proj1 Mh) (Y8 _ _ _ _ Lex)Here NameF(eq_trans Wsx(eq_sym Wsh)) (proj1 Prefix)Prior Transfer)). }
pose proof(Ynt s h bs pl rows n bo arr tx log builder msg fence first ev aa ak(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Lh.
pose proof(YcV s h ws item kb bs pl rows n bo arr tx log builder msg fence first E Cache)as Ch.
destruct Choice as[->|[->|Other]].
- split;[apply Still|].
+refine(YiU5 h x y bs pl rows n bo arr tx log buf msg fence first ev kb aa ak ws item(YnF s frames)site args body ls rt v Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Y8 _ _ _ _ Reach))Ch Before Buffer After Lex Here Pre En RunY).
+destruct(YiU6 h x y bs pl rows n bo arr tx log buf msg fence first ev kb aa ak ws item(YnF s frames)site args body ls rt v Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Y8 _ _ _ _ Reach))Ch Before Buffer After Lex Here Pre En RunY addr0 low LiveX)as(Ry&Sy).
exact(conj Ry(Ych h x y bs tx SnapX Sy)).
- pose proof(Yu6 s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YES s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)as(cm&addr&Ptr&Cell&Safe&Read).
assert(Gas:forall p i,Yl h p i=Yl s p i)by(intros p i;change(Yl(Yj h)p i=Yl s p i);now rewrite E).
destruct(Yi2f h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt Mh Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Y8 _ _ _ _ Reach))Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell) (Yiy s h bs addr E Read)Ch(Ypg s h ws bs E Placed)PW Lex Here En)as(-> &_&_&Ready&Arg).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Lex)Here En)as Visit.
apply(ReadStep(or_intror eq_refl));refine(YiUI(Yh guestFn_get_storage_original)input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v(YnF s frames)D Site(reached_trans _ _ _ _ _ _ At Visit)U Pair Work Before After Order Ready Arg ltac:(lia)Space(or_introl eq_refl)RunY _ _).
+rewrite Run;exact Time.
+exact(YyU x c bs pl rows n bo arr tx log buf msg fence first ws kb(YnF s frames)Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre).
- pose proof(Yu6 s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YES s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)as(cm&addr&Ptr&Cell&Safe&Read).
assert(Gas:forall p i,Yl h p i=Yl s p i)by(intros p i;change(Yl(Yj h)p i=Yl s p i);now rewrite E).
set(Gd:=(fun a _=>w2n tx+72<=w2n a):row_guard).
assert(Source:Yi3I s bs pl rows n bo arr tx log builder msg fence first Gd/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log)).
{ destruct Init as(_&it&address&inner& (_&C0) &_&Log&_&Rows&Sep).
destruct(live_cache_unique s ws item ws it(proj1 Cache)(proj1 C0))as(_& ->).
pose proof Rows as(pr& (rn&_&_&Dir&_) &_).
destruct Dir as(hp0&outer&members&_&_&Id& (_& (_&Slot) &_&_&_&_&J&_) &_).
split;[|exact J].
split;[exact(proj1 Storage)|exists ws,item,(n2w 0);split;[exact(proj1 C0)|]].
split;[exact Log|exists first,address,(w2n tx),inner;split].
- apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite<-Id;exact Slot].
- split;[exact Rows|intros q I p len c sz Part;exact(Sep q I p len c sz(or_intror(or_intror Part)))]. }
assert(L0:YgC h tx).
{ apply(proj2(YgX s h tx msg E)).
destruct(Links bs tx Bs Ts)as(_&Marks&_).
split;apply Marks;cbn;tauto. }
assert(Initial:Y6C h bs pl rows n bo arr tx log builder msg fence first kb item Gd).
{ destruct Init as(_&it&address&inner& (_&C0) &_&Log&_&Rows&Sep).
destruct(live_cache_unique s ws item ws it(proj1 Cache)(proj1 C0))as(_& ->).
split;[exact Log|exists first,address,(w2n tx),inner;split].
- pose proof Rows as(pr& (rn&_&_&Dir&_) &_).
destruct Dir as(hp0&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address);[cbn;auto 8|rewrite<-Id;exact Slot].
- split.
+exact(Yc2 s h bs pl rows n bo arr tx first log kb address builder msg fence first(w2n tx)inner Before After E(YCQ s bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first(w2n tx)inner ltac:(lia)Rows)).
+intros q I p len c sz Part;exact(Sep q I p len c sz(or_intror(or_intror Part))). }
assert(Tracked:YyG h bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)).
{ split.
- split;[exact(Yek s h bs tx E(proj2(proj2 Ix)))|].
destruct Initial as(_&prior&a&lo&inner&OK&Rows&_).
exists prior,a,lo,inner;exact(conj OK Rows).
- split;[exact(Ya0 h h bs tx msg fence first eq_refl)|].
destruct(Yfh bs tx msg fence first s h ev E Target)as(p&value&Pm&Cm&KeyAt&_).
rewrite Gas,Ptr in Pm;injection Pm as<-.
rewrite Gas,Cell in Cm;injection Cm as<-;exact KeyAt. }
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(rewrite Run;exact Time).
destruct Other as[->| ->].
2:{ assert(Warm:Ym3 bs pl rows n bo arr tx log builder msg fence first s).
{ exists ev,rec,aa,ak;exact(conj Fr(conj(YcS s ev rec St)(conj Gap(conj(proj1 St)L)))). }
assert(Core:YkS s)by(exists bs,tx;exact(conj Bs(conj Ts(proj2 Ix)))).
pose proof(Yi3K input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first Gd D Site(proj1(proj1 St))Warm Core Links Target U Pair Cut Ms(proj2 Source) (proj1 Source)h At E kb cm addr K(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell))as Calls.
assert(Join:((forall ad lo,(forall hp,Yn x hp ->lo<=w2n hp) ->Yks x bs pl rows n bo arr tx first log(n2w 0)ad builder msg fence first lo ->Yks y bs pl rows n bo arr tx first log(n2w 0)ad builder msg fence first lo/\QcP.account_snapshot x y bs tx) /\ BundleY/\ (forall origin,Yq8 origin x ->Yq8 origin y)) ->(BundleY/\Yq8 h y) /\P0 y/\QcP.account_snapshot h y bs tx).
{ intros(Next&Old);destruct(Next addr0 low(LowAt h site x args At Lex Here)LiveX)as(Ry&Sy).
exact(conj(Still Old)(conj Ry(Ych h x y bs tx SnapX Sy))). }
apply Join;refine(YiUU input ctxt s0 k lower s h x y bs pl rows n bo arr tx log buf msg fence first(YnF s frames)addr kb ws ev cm site args body ls rt v D Site At U Pair Work ltac:(lia)Mh Fr Ev K ltac:(lia)Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell)Lex Here En Sponge Before After _ RunY EndY(Writers site args x body ls rt v y Lex Here En RunY)Pre).
refine(Yi2o h z ev bs pl rows n bo arr tx log builder msg fence first kb(h,addr,Gd)lower r site x args Mh Ev Fr K ltac:(lia)Space ltac:(lia)Order Buffer After(fun q u Reach=>All q u(Y8 _ _ _ _ Reach))_ Tracked Body ltac:(lia)Lex Here).
intros site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 Tx En0 Run0 Low0.
exact(proj1(Calls site0 f0 args0 x0 body0 ls0 rt0 v0 z0 Cases Lex0 Here0 En0 Run0 Low0)Tx). }
destruct(YiU8 input ctxt s0 k lower s h x bs pl rows n bo arr tx log builder msg fence first ev kb aa ak ws item cm addr site args body ls rt Gd D Site At U Pair Cut Work WS Before After Loc Mh L0 Lh Ev Fr K ltac:(lia)Space Order(fun q u Reach=>All q u(Y8 _ _ _ _ Reach))Safe(eq_trans(Gas ev 112)Ptr) (eq_trans(Gas cm 32)Cell) (Yiy s h bs addr E Read)Ch(Ypg s h ws bs E Placed)PW Buffer Initial Tracked Lex Here En)as(-> &Arg&Rem&Ready).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Lex)Here En)as Visit.
apply(ReadStep(or_introl eq_refl));refine(YiUI Ygf input ctxt s0 k lower s c y bs pl rows n bo arr tx log buf msg fence first kb addr ws v(YnF s frames)D Site(reached_trans _ _ _ _ _ _ At Visit)U Pair Work Before After Order Ready Arg ltac:(lia)Space(or_intror(conj eq_refl(conj Buffer(conj Rem(All site x(Y8 _ _ _ _ Lex))))))RunY Cut _).
exact(YyU x c bs pl rows n bo arr tx log buf msg fence first ws kb(YnF s frames)Before After(conj eq_refl(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))Pre).
}
split;[|split;[|exact(Yjc h bs tx)];exact(YYT s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E LiveS)].
split.
2:{ intros hp0 ww prev0 post0 H0 AA0 BB0.
destruct(live_cache_unique h ww prev0 ww post0 AA0 BB0)as(_& ->).
intros b0 len0 Min0 Size0 Bound0 Clear0;exact Clear0. }
refine(YyU s h bs pl rows n bo arr tx log buf msg fence first ws kb(YnF s frames)Before After _ Init).
split;[exact(f_equal(@globals 64 _)E)|split;[exact(f_equal(@memaddrs 64 _)E)|split;[exact(f_equal(@be 64 _)E)|]]].
intros;now rewrite(f_equal(@memory 64 _)E:memory h=memory s).
Qed.
Theorem YiUa input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let frames:=(ev,rec)::tail in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev aa ak ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yav s ->YcA bs tx msg fence first s ev ->lower<=clock t ->Yxx lower s ev rec ->Yad s ev ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Yf9 bs pl rows n bo arr tx log buf msg fence first s frames -> (exists owns,Y7 s bs tx msg fence first owns/\ forall p r,List.In(p,r)frames ->forall b len,YcF s p b len ->owns b len/\w2n msg+176<=w2n b) ->Ycx s bs tx msg fence first frames -> (forall p r,List.In(p,r)frames ->forall b len,YcF t p b len ->YcF s p b len) ->w2n YG<=w2n bs ->Yfz s t bs tx msg fence first ->Yf9 bs pl rows n bo arr tx log buf msg fence first t frames/\Yq8 s t.
Proof.
intros D start builder frames Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Res Back Sponge Regions.
pose proof Storage as(_&_&_&addr0&low&prior&_&R&_).
destruct(Regions(YS bs pl rows n bo arr tx log builder fence first)(proj1 L))as(more&Rt&Sub).
refine(proj2(YiUZ input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak addr0 0 D Site Fetch Run X Fr Gap L U Pair Links Target Time Memory Buf Before Buffer After Storage Owner Res Sponge(YeA t bs tx msg fence first _ more Rt Sub)_(ex_intro _ prior(conj R _)))Back).
- intros;apply N.le_0_l.
- intros q H;apply N.le_0_l.
Qed.
End QcVK.
Module QcVL.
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
Import QgA Qlu Qdl QbZ Qas QdM Qan Qmj QaF QbJ QaG QbD Qah QaE QQ Qbu Qai QJ Qab QiV Qk4 QjV QIa QfJ QcVK Qim Qi4 Qtw Qey QaR QN QG QoX Qcp Q8r.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YiUb input ctxt s0 k lower head x s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->Yj s=Yj x ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yjv head msg owns ->Y7 x bs tx msg fence first owns ->YaC x ev rec tail ->Yo4 bs tx msg fence first x ->Yp2 head bs msg x ->Ym3 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->Yad s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YtB x msg ->Ytn x bs tx msg fence first ->Yav s ->lower<=clock t ->Yxx lower s ev rec ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->Yfz s t bs tx msg fence first ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yf9 bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) -> (forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcF t p b len ->YcF s p b len) ->Yf9 bs pl rows n bo arr tx log buf msg fence first t((ev,rec)::tail) /\Yq8 s t.
Proof.
intros D start U P Site Eq Sponge Before After Query Rt Chain Keys Targets(e&rr&aa&ak&_&_&_&L)Buf Journal Stack(regions&Owned&All)Links Time Memory Fetch Run Move Nest X Reserved0 Old Back.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof L as((E&_) &Runtime&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof Runtime as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(YvM input ctxt s0 k s bs tx log D M Site Bs Ts Journal Fit)as GapKey.
assert(Target:YiQ bs tx msg fence first x ev).
{ destruct(classic(YtC x ev rec tail))as[Saved|Missing].
- exact(Yuz x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YuM head x bs tx msg fence first ev owns Query Rt(YuQ head bs msg x ev rec tail Targets Chain Missing)). }
pose proof(Yfh bs tx msg fence first x s ev Eq Target)as T.
refine(YiUa input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log buf msg fence first tail l aa ak D Site Fetch Run X Fr Gap(proj2 L)U P Links T Time Memory Buf Before GapKey After Old _ Reserved0 Back Sponge Move).
exists regions;split;[exact(Ya0 x s bs tx msg fence first Eq regions Owned)|].
intros p r I b len Item.
change(YcF(Yj s)p b len)in Item;rewrite Eq in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)).
Qed.
End QcVL.
Module QcVM.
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
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import QgA Qlu Qdl QFa Qas Qgp QdM Qan QaF QbJ QaG QbD Qah QaE QQ Qbu QwM Qac QhV Qai QJ Qab QpP QiV QcL2 QcKZ Qk4 QcS9 QWi QjV QIa QfJ QcLL QcL4 Qim Qi4 Qtw QcLK QcKN QkM Qey QaR QN QG QoX Qcp.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YiUc input ctxt s0 k lower head x s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->Yj s=Yj x ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yjv head msg owns ->Y7 x bs tx msg fence first owns ->YaC x ev rec tail ->Yo4 bs tx msg fence first x ->Yp2 head bs msg x ->YkS s ->Ym3 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->Yad s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YtB x msg ->Ytn x bs tx msg fence first ->Yav s ->lower<=clock t ->Yxx lower s ev rec ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->Yfz s t bs tx msg fence first ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yf9 bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) ->xinv ev rec tail l t/\Yeu s t ev rec/\ (forall p,YeP s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start U P Site Eq Sponge Before After Query Rt Chain Keys Targets IxLive ActWarm Buf Journal Stack Owner Links Time Memory Fetch Run Move Nest X Reserved0 Old.
pose proof ActWarm as(e&rr&aa&ak&_&_&_&L).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof L as((E&_) &Runtime&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof Runtime as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(YvM input ctxt s0 k s bs tx log D M Site Bs Ts Journal Fit)as GapKey.
assert(Target:YiQ bs tx msg fence first x ev).
{ destruct(classic(YtC x ev rec tail))as[Saved|Missing].
- exact(Yuz x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YuM head x bs tx msg fence first ev owns Query Rt(YuQ head bs msg x ev rec tail Targets Chain Missing)). }
set(builder:=BuilderKeyBuffer buf)in*.
assert(Clear:Yi0n s msg((ev,rec)::tail)).
{ intros ws it Live p r I base len Rel;exact(proj1(proj2(proj2 Old))Reserved0 ws it Live p r I base len(or_introl Rel)). }
assert(Source:Yi3I s bs pl rows n bo arr tx log builder msg fence first(write_guard s bs tx msg fence first((ev,rec)::tail))).
{ destruct Old as(Cache&Loc&High&Write).
assert(Access:QpP.YiI3 bs pl rows n bo arr tx log builder msg fence first s((ev,rec)::tail)85).
{ refine(YiNc s _ bs pl rows n bo arr tx log buf msg fence first 85 Cache Loc(fun _=>Clear) (fun _=>Reserved0)_).
intros _;destruct Write as(address&lo&prior&BelowPrior&State&Floor&Gap0).
exists address,lo,prior;refine(conj(N.le_trans(w2n log) (w2n tx)lo ltac:(lia)BelowPrior)(conj State(conj Floor _))).
intros hp0 q Hp Ready Reg b0 len c sz Watch Seg;apply(Gap0 hp0 q Hp Ready Reg b0 len c sz);[|exact Seg].
destruct Watch as[(Rsv&p&r&I&Rel)|Cache0];[left|now right].
split;[exact Rsv|exists p,r;split;[exact I|left;exact Rel]]. }
destruct Access as[(ws&it&W&Low&Place&Case)|(_&Case)];[|exact(proj1(Case eq_refl))].
destruct(Case eq_refl)as(floor&kb&address&lo&inner&Guard&Rows).
exact(Yi3O s bs pl rows n bo arr tx log builder msg fence first ws it floor kb address lo inner _ W Low Place ltac:(lia)Rows Guard). }
pose proof(proj1 X)as Entry.
pose proof(Yi2u input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first(write_guard s bs tx msg fence first((ev,rec)::tail))D Site(proj1(proj1 Entry))ActWarm IxLive(Yfh bs tx msg fence first x s ev Eq Target)U P(path_mapped _ _ _ _ M Site)Sponge Before After(Yi3L input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log builder msg fence first(write_guard s bs tx msg fence first((ev,rec)::tail))D Site(proj1(proj1 Entry))ActWarm IxLive Links(Yfh bs tx msg fence first x s ev Eq Target)U P(path_mapped _ _ _ _ M Site)Journal ltac:(rewrite Run;exact Time)Source))as Duties.
refine(YiML input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l aa ak D Site Fetch Run X Fr Gap(proj2 L)U P Time Memory Nest Buf Reserved0 Move(Yi2k input ctxt s0 k lower s ev rec msg D Site U P ltac:(rewrite Run;exact Time) (path_mapped _ _ _ _ M Site) (Yi2t start lower s ev rec bs pl rows n bo arr tx log builder msg fence first(write_guard s bs tx msg fence first((ev,rec)::tail))Duties))_).
intros p r I base len Rel watch Cell.
refine(Yi0q s lower ev rec msg watch(Yi0o input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first((ev,rec)::tail)D Site ActWarm(proj1 Source)Reserved0 Clear p r I base len Rel watch Cell)_ _).
2:{ intros h AtH EqH site args x' body ls rt v z Lex Call Q En Run' Time'.
apply(proj2(proj2(Duties h AtH EqH)site args x' body ls rt v z Lex Call Q En Run' Time')watch).
intros kb Kb Pass prior address lo items Guard Rows.
pose proof(Guard Reserved0 p r I base len Rel)as Away.
destruct Reserved0 as(owns0&RT&Above).
destruct(Above p r I base len Rel)as(Own0&High).
exists(Yi05 base len),base,len,prior,address,lo,items.
split.
- apply Pass;refine(Yen s bs tx msg fence first owns0 _ _ RT).
intros b0 n0(-> & ->);exact Own0.
- refine(conj(conj eq_refl eq_refl)(conj High(conj Cell(conj Away _)))).
exact(Yc2 x' (set_locals ls(dec_clock x'))bs pl rows n bo arr tx prior log kb address builder msg fence first lo items Before After eq_refl Rows). }
intros h AtH EqH site args x' body ls rt v z Lex Call En Run' Time'.
pose proof(Yfh bs tx msg fence first x s ev Eq Target)as Ta.
destruct(Yi2q input ctxt s0 k s h ev bs pl rows n bo arr tx log builder msg fence first D Site AtH EqH(proj1(proj1 Entry))ActWarm IxLive Ta(proj1 Source))as(_&kb&cm&target&_&_&Kb&_&_&PtrH&CellH&_).
exact(proj2(Yi3K input ctxt s0 k lower s ev bs pl rows n bo arr tx log builder msg fence first(write_guard s bs tx msg fence first((ev,rec)::tail))D Site(proj1(proj1 Entry))ActWarm IxLive Links Ta U P ltac:(rewrite Run;exact Time) (path_mapped _ _ _ _ M Site)Journal Source h AtH EqH kb cm target Kb PtrH CellH site(strlit "get_storage")args x' body ls rt v z(or_intror(or_intror eq_refl))Lex Call En Run' Time')eq_refl watch).
Qed.
End QcVM.
Module QcVN.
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
Import Qlu QcD QnY Qe5 QEU QZ QaE Qp9 QfJ Qd3 Qhe QaR QN Qau Qat Qaz Qa9 Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YiUd {F}(s t:state 64 F)bs tx msg:=forall ws item,Yay s ws item ->Ycm s ws bs ->YuW bs tx msg item ->Yay t ws item/\Ycm t ws bs.
Definition YiUe {F}(s:state 64 F)bs tx log msg fence first a:= (exists owns b len,Y7 s bs tx msg fence first owns/\ owns b len/\w2n(YE bs)+64<=w2n b/\ YU log YP b len/\YD b len a).
Definition YiUf {F}(s:state 64 F)bs tx log msg fence first a:= (exists ws,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\ w2n ws<=w2n a/\w2n a+8<=w2n bs) \/YiUe s bs tx log msg fence first a.
  Theorem watched_cache {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames:Yf9 bs pl rows n bo arr tx log buf msg fence first s frames ->Yfz s t bs tx msg fence first ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,YiUf s bs tx log msg fence first a ->memory t a=memory s a) ->YiUd s t bs tx msg.
Proof.
intros((ws&item&Gaps&Place&Cache&Tables) &Loc&_)Move G Dom Byte Keep w q C _ _.
destruct(live_cache_unique s ws item w q Cache C)as(-> & ->).
destruct(Move _ Tables)as(more&Rt&Sub).
destruct Rt as(stop&_&_&_&Pt&Al&Cap&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
specialize(Loc _ _ Cache).
pose proof(Yk9 s _ bs _ Cache Place)as(_&Span).
destruct Cache as(hp&H&A&Max&Low&R).
pose proof R as(Bind& (_&Slot) &_&Room&Ready).
split.
- assert(Frame:YbY t hp ws item).
{ refine(Yjd s t hp hp ws item R(N.le_refl _)G Dom Byte _).
intros b len addr Seg Cell;apply Keep.
destruct Seg as[(-> & ->)|Seg].
- left;exists ws;split;[exact Bind|unfold YD in Cell;lia].
- destruct(proj1(Gaps b len Seg))as[Below|Above].
+pose proof(YuG _ _ _ Ready _ _ Seg).
left;exists ws;split;[exact Bind|unfold YD in Cell;lia].
+right;eexists;exists b,len;exact(conj Tables(conj(or_intror(or_intror Seg))(conj Above(conj(Loc b len Seg)Cell)))). }
exists stop;refine(conj Pt(conj Al(conj Cap(conj Low _)))).
destruct Frame as(B&WordAt&Size&Old&Base&Width&Wide&Min&Ak&An&Ao&End&Shape).
do 11(split;[assumption|]);split;[|exact Shape].
assert(Last:more(array_order(table_arrays_at item)) ((Yde(table_arrays_at item)+1)*8)).
{ apply Sub;right;right;right;right;right;split;reflexivity. }
exact(proj2(proj2(Bounds _ _ Last))).
- destruct Place as(l&u&Min&P).
pose proof P as(tab&b&i&v&c&S&Bound&_).
unfold Yl in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(Yr7 s t ws bs l u tab P S);[now rewrite E|].
intros addr Lo Hi;apply Keep;left;exists ws;split;[exact Bind|lia].
Qed.
End QcVN.
Module QcVO.
Import QeY.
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
Import QbNd QFa QbOa QZ QhH QKZ QD2 QKm Qvo QaF Qap Qzs Qyf QaE QQ Qac Qct QJ Qaj Qtw QN QG Qcp QaT Qlu QfJ Qey Qas QdM Qbu Qgp QcKE Qau QcVN QWi Qag Qhr Qmj Q8r.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem YiUg input ctxt s0 k s t ev rec bs pl rows n bo arr tx log builder msg fence first floor kbuf address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya9 s ev rec ->Yav s ->YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->YbN t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\ (forall ws,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->forall a,w2n ws<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
Proof.
intros D start M Site After Fr Gap Lim Live Links Rows Fetch Run.
pose proof Rows as(_& (_&_&_& (_&_&_&_&_&_& (_&_&_&_&_&_&Journal&_) &_) &_&R&_) &_).
pose proof R as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_&_&_&_&_&Bnd).
pose proof(proj1(Links bs tx Bs Ts))as Fields.
assert(Floor:forall tab,Yl s tx 64=Word tab ->w2n log+YP<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&Low&Al&B&Key&Hi).
rewrite Bs in B;injection B as<-.
destruct(Ykt input ctxt s0 k s _ _ D Site(reached_root _ _))as(b&B&K0).
rewrite Bs in B;injection B as<-.
assert(Lo:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof(YvM input ctxt s0 k s bs tx log D M Site Bs Ts Journal BT)as KeyGap.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(Q:=fun y:state 64 HostMemory.HostMemory=>forall ws,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->forall a,w2n ws<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory s a).
assert(Keep:forall x y,YW3 x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y _ Mem Old ws Bind a L U;rewrite Mem;[exact(Old ws Bind a L U)|].
change scratchStart with 2952790016;change(w2n hp<=2952790016)in Top;lia. }
assert(Result:YbN t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\Q t/\Ya9 t ev rec).
2:{ exact(conj(proj1 Result)(proj1(proj2 Result))). }
refine(Yfvr Q Keep QG.entry_call start s t ev rec 93 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ltac:(cbn;auto 9)Site Fetch(path_mapped _ _ _ _ M Site)Fr Gap Lim Before After _ Run).
intros h y r Hit Eq Body Good.
pose proof(Yc2 s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rows)as H.
pose proof H as(_& (_&_&_&_&_&Rh&_) &_).
pose proof(YRM h bs pl rows n bo arr tx log builder msg fence first kb Lo Hi)as Apart.
pose proof(YRO h bs pl rows n bo arr tx log builder msg fence first ev kb(YRN h _ _ _ _ _ _ _ _ _ _ _ _ _ Rh Apart))as Ready.
pose proof(YiU s h ev rec(f_equal(@Yx _)Eq)Live)as Stack.
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(F:forall tab,Yl h tx 64=Word tab ->w2n log+YP<=w2n tab).
{ unfold Yl;rewrite(f_equal(@memory 64 _)Eq:memory h=memory s);exact Floor. }
destruct(YfyZ start h y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ev rec kb r M Hit Ready(proj1 Stack)Fr Gap ltac:(rewrite G;exact Key)Lo ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Stack H Body Good)as(Ry&_&Same&St).
split;[exact Ry|split;[|exact St]].
intros ws Bind a L U;rewrite Same;[now rewrite(f_equal(@memory 64 _)Eq:memory h=memory s)|].
pose proof(proj2(Yhzg input ctxt s0 k s ws kb D Site Bind Key)).
pose proof(proj1 Order).
split;[right;lia|split;[left;lia|split;[lia|]]].
exists(n2w 88:word 64),(w2n bs+80-88);split.
- left;left;right;right;right;right;right;split;reflexivity.
- unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Theorem YiUh input ctxt s0 k s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s ->w2n log+YP<=w2n tx ->Yav s ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->Yfz s t bs tx msg fence first ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yf9 bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) -> (forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcF t p b len ->YcF s p b len) -> (forall a,YiUe s bs tx log msg fence first a ->memory t a=memory s a) ->Yf9 bs pl rows n bo arr tx log buf msg fence first t((ev,rec)::tail) /\Yq8 s t.
Proof.
intros D start M Site After Links Fetch Run Move Nest X Reserved0 Old Back High.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec(proj1 X))as Low.
refine(YiQu s t bs pl rows n bo arr tx log buf msg fence first _ _ Old _ Move _ _).
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(watched_cache s t bs pl rows n bo arr tx log buf msg fence first _ Old Move _ Dom Byte _).
+exact(Yao _ _(proj1 ws_pointer_after_init) (Yz,s) (proj1(path_mapped _ _ _ _ M Site))eq_refl _ _ Run).
+intros a[(ws&Bind&L&U)|Above];[|exact(High a Above)].
destruct Old as(_&_&_&address&lo&prior&_&R&Fl&_).
destruct(Y7F s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(items&Prev&_).
exact(proj2(YiUg input ctxt s0 k s t ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first first(n2w 0)address lo items D M Site After Fr Gap Low(proj1(proj1 X))Links Prev Fetch Run)ws Bind a L U).
- intros address lo items R.
exact(proj1(YiUg input ctxt s0 k s t ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first first(n2w 0)address lo items D M Site After Fr Gap Low(proj1(proj1 X))Links R Fetch Run)).
- intros _ p r I b len Part;split;[exact Reserved0|exists p,r;exact(conj I(Back p r I b len Part))].
Qed.
End QcVO.
Module QpG.
Import Qll QcP QJE.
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
Import Qhr QYN QAC QyT QbNd Qas QT Qag QU QTf QgH Qh6 Qcu QaF QbQ Qap QaG QaE QaV QQ Qbc Qac Qay Qct Qaq QJ QaU Qab QtD Qgz QN Qat QJ8 QbFv SiteTracker Qao.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi dispatcher guestAst.
Section Layout.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(ws:word 64)(item:table_instance)(L:list table_instance).
Local Abbreviation Step:=(@Yut F bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Local Abbreviation Same:=(YDS bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After).
Definition YiUi(x:state 64 F):=Step x/\account_snapshot s x bs tx.
Lemma YiUj(x y:state 64 F):Yj y=Yj x ->YiUi x ->YiUi y.
Proof.
intros E(Sx&Snap);exact(conj(Same x y E Sx)(Yej s x y bs tx E Snap)).
Qed.
Lemma YiUk(x y:state 64 F):memaddrs y=memaddrs x ->be y=be x ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->YiUi x ->account_snapshot s y bs tx.
Proof.
intros D B Keep(((prior& (rn&_&_&_&_&RM&_) &_) &_) &Snap).
refine(Ych s x y bs tx Snap(Y5z x y bs pl rows n bo arr tx log builder msg fence first _ RM(fun _ _ W=>W)D B _)).
intros a _ End _ _;exact(Keep a End).
Qed.
Definition YiUl main(start:state 64 F)lower:Prop:=forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj s ->List.In f YOK ->lreach opcode h site x ->YJ site f args ->Step x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step z/\account_snapshot x z bs tx.
Theorem tracked_return main(start t:state 64 F)lower ev rec:mapped start ->Ya9 s ev rec ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->lower<=clock(snd(evaluate(main,start))) ->Step s ->YiUl main start lower ->evaluate(Yz,s)=(None,t) ->YiUi t.
Proof.
intros Map Live Site Fetch Fe Gap Lo Time Seed Writers Call.
pose proof(path_mapped _ _ _ _ Map Site)as M.
assert(Body:forall h y r,reached main start opcode h ->Yj h=Yj s ->evaluate(opcode,h)=(r,y) ->Yah r ->YiUi y).
{ intros h y r Hit Eq Run Good.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Hit))as End;rewrite Run in End.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 Live)).
refine(YgQK h y ev YiUi r lower(path_mapped _ _ _ _ Map Hit)Ev Fe _ _ _ Run Good End).
- intros x z _ Data Inv;split.
+exact(YTY bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x z Data(proj1 Inv)).
+destruct Data as(_&D&B&W);exact(YiUk x z D B W Inv).
- intros site f args x p ls rt v z Name At Here(Px&Snap)Call0 Eval Time0.
destruct(Writers h site f args x p ls rt v z Hit Eq Name At Here Px Call0 Eval Time0)as(Post&Next).
exact(conj Post(Ych s x z bs tx Snap Next)).
- exact(YiUj s h Eq(conj Seed(Yjc s bs tx))). }
set(op:=255)in Fetch.
assert(Kind:List.In op YfZl)by(right;now left).
set(Q:=fun y:state 64 F=>YiUi y/\YF y ev/\ FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y).
set(en:=Ya2 s(n2w op)).
pose proof(Yjn main start s t _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yj y=Yj x ->Q x ->Q y).
{ intros x y SF(W&St).
split;[exact(YiUj x y SF W)|].
unfold YF,empty_word in*;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yh(Ywi op))h ->Yj h=Yj s ->evaluate(Yh(Ywi op),h)=(r,y) ->Yah r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev&Cur& (w&W) &_).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals s)as G.
assert(Code:code h=Yi)by(rewrite(f_equal(@code 64 _)Eq:code h=code s);exact(proj1 M)).
unfold YF in*.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->keeps_key key allow(Yh(Ywi op))=true ->FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yao _ _ Table(Yh(Ywi op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YBO main start en z op _ _ ret(YXW op Kind) (YXV op Kind)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YBN main start en z op _ _ exn(YXW op Kind) (YXV op Kind)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(Yaz YA Yz s)as(k&W).
destruct(YhL s t _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Act z _ Run Logic.I)as(Wz&Ez&_);exact(YiUj z(set_locals(locals s)z)eq_refl Wz).
- destruct(Act z _ Run eq_refl)as(Qz&Ez&Cz&Bz).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Exec&Fin).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Yvn entry last ev rec err v Mz Bz Ez Fe Cz Lo Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Be&_).
apply(YiUj last t Fin).
pose proof(YiUj z entry eq_refl Qz)as Entry.
split;[|exact(YiUk entry last Dom Be(fun a End=>Words a ltac:(lia))Entry)].
destruct Entry as((Rows&Place&Cache) &_).
split.
+apply(Yfvp bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After entry last YnY _ Rows Exec).
*intros key In;apply Keys;apply in_or_app;now left.
*intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yao key allow _(YnY,entry)(proj1 Mz)_ _ _ Exec);destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
*intros;apply Words;lia.
+split.
{ refine(Yhg entry last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place _).
pose proof Cache as(_&_&_&hp&_&_&_& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
change(w2n hp<=scratchStart)in Max;intros;apply Words;lia. }
refine(YzN ws item kb bs pl rows n bo arr tx log builder msg fence first entry last _ _ Dom Be _ Cache).
*intros key I;apply Keys;apply in_or_app;now left.
*exact(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_frame_exception,entry)(proj1 Mz)eq_refl _ _ Exec).
*intros;apply Words;lia.
Qed.
End Layout.
End QpG.
Module QcVP.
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
Import Qlu QcD Qbld QVT QeK Qas QdM QDW Qvo Qmj QbJ QtB Qbu QcQD QcKu Qm4 Qk4 QIa QfJ Qux Qfb Qnc Qau Qat Qae Q8r.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiUm(s t:S)ev rec tail l root stack bs pl rows n bo arr tx log buf msg fence first hp ws kb:let frames:=(ev,rec)::tail in let builder:=BuilderKeyBuffer buf in YaC s ev rec tail ->nested_frames root stack frames ->xinv ev rec tail l s ->Yn s hp ->YtB s msg ->Ytn s bs tx msg fence first ->Yu7 s ->Yfz s t bs tx msg fence first ->Ygtr s t bs tx msg fence first ev hp ->rj_inv s ev rec tail l bs tx msg fence first t ->Yjw s bs pl rows n bo arr tx log buf msg fence first ws kb(YnF s frames) -> (forall item address inner,YoV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner -> (forall q,List.In q inner ->Yau(fun b len=>YnF s frames b len \/YoH ws item b len)q) -> (forall b len,YnF s frames b len ->forall c k,YV item c k ->YU b len c k) ->YoV t ws item kb bs pl rows n bo arr tx log builder msg fence first/\ YbN t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner) ->Yf9 bs pl rows n bo arr tx log buf msg fence first t frames/\Yq8 s t.
Proof.
intros frames builder C N X Ptr Floor Owner Order Move Headers Post(_&item&address&inner&Pl&Gaps&Loc&High&Rows&Sep)Step.
destruct(Step item address inner Pl Rows Sep High)as(Pt&Next).
split.
2:{ refine(YiQs s t ws item item(proj1(proj2 Pl)) (proj1(proj2 Pt))_).
intros base Top b len _ _ _ Clear;exact Clear. }
destruct(YiI7 s t ev rec tail l root stack bs tx msg fence first hp C N X Ptr Floor Owner Order Move Headers Post)as(_& (owns&R&All) &_).
pose proof X as(_& (_&Tl&_) &_).
destruct Post as(Xt&_&Obs).
pose proof(proj1(proj1 Xt))as St.
pose proof(YiNi s t ev rec tail root stack C N St Obs)as Ct.
destruct Headers as(Del&Log).
assert(Back:forall b len,YcF t ev b len ->YcF s ev b len \/w2n hp<=w2n b).
{ intros b len[D|(q&c&S0&Data&Size&Small&Heap&Len)].
- destruct(Del b len D);[left;now left|now right].
- destruct(Log q b c S0 Data Size Small)as[(A&V&Z)|(Above&_)];[left;right;exists q,c;auto 8|now right]. }
assert(Old:YPU s(fun b len=>YnF s frames b len \/w2n hp<=w2n b)).
{ intros e r rest Ch p v I b len Item;left;exact(YiNh s ev rec tail C e r rest Ch p v I b len Item). }
assert(Carry:YPU t(fun b len=>YnF s frames b len \/w2n hp<=w2n b)).
{ refine(Yi2D s t ev rec tail root stack _ C N Tl Old St Obs _).
intros b len P;destruct(Back b len P)as[A|Fresh];[left;exists ev,rec;split;[left;reflexivity|exact A]|now right]. }
refine(YiPV t bs pl rows n bo arr tx log buf msg fence first frames ws kb(YnF t frames)_ _).
2:{ intros p r I b len P;exists p,r;auto. }
split.
{ refine(YeA t bs tx msg fence first _ owns R _).
intros b len(p&r&I&P);exact(All ev rec tail Ct p r I b len P). }
exists item,address,inner;refine(conj Pt(conj Gaps(conj Loc(conj _(conj Next _))))).
- intros b len(p&r&I&P)c k Seg.
destruct(Carry ev rec tail Ct p r I b len P)as[A|Fresh];[exact(High b len A c k Seg)|right].
pose proof(proj1(proj2 Pl))as(h&H&_&_&Min&Ready).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
exact(N.le_trans _ _ _(proj2(proj2(Yl7 s hp ws item Min Ready c k(or_intror Seg))))Fresh).
- intros q I b len c k[ (p&r&Hit&P)|Watch]Seg;[|exact(Sep q I b len c k(or_intror Watch)Seg)].
destruct(Carry ev rec tail Ct p r Hit b len P)as[A|Fresh];[exact(Sep q I b len c k(or_introl A)Seg)|right].
destruct Rows as(_& (_&_&_&_&_& (h&old&fresh&warm&Lay) &_&Ext&_) &_).
pose proof(proj1(YE6 s bs pl rows n bo arr tx log builder msg fence first inner q Ext I h old fresh warm Lay))as Rq.
pose proof(proj1 Lay)as H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
exact(N.le_trans _ _ _(YSc s hp q c k Rq Seg)Fresh).
Qed.
End QcVP.
Module QcVQ.
Import QcTl QcP Qaa QZ.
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
Import QcD QblV QbTI QyT QI8 QEU Qas Qmj QaE QnT QeR Qll Qey QaJ Qnc QaR QN Qau Qat Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Lemma YiUn {F}(x t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm:Yhe x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->memaddrs t=memaddrs x ->be t=be x -> (forall a,YgDc bs tx msg log((old++fresh)++warm)a ->memory t a=memory x a) ->account_snapshot x t bs tx.
Proof.
intros(_&_&_&BT&_&_&_&_&_&_&Bl&_&_&Gr&_)Dom Byte Keep.
refine(YiRg x t bs tx hp old Dom Byte Bl _ _).
- intros i J;unfold Yl;apply Keep;left;left.
unfold YD;rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
- intros row Member.
assert(InGroup:List.In row((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now left).
split;[exact(proj1(proj1 Gr row InGroup))|].
intros b len a Part Cell;apply Keep;left;right;right;right;exists row,b,len;auto.
Qed.
  Theorem YiUo {F}(s x t:state 64 F)ev bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L(X:word 64->N->Prop)cursor top:let builder:=BuilderKeyBuffer buf in let Step:=@Yut F bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in w2n log+YP<=w2n tx -> (forall q,List.In q L ->Yau(YcF s ev)q) -> (forall b len,YcF s ev b len ->forall c k,YV item c k ->YU b len c k) ->Step x ->Yn x cursor ->Yn t top ->aligned 3 top ->w2n cursor<=w2n top<=scratchStart ->memaddrs t=memaddrs x ->be t=be x -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "bs";strlit "ts";strlit "ws"] ->FLOOKUP(globals t)k=FLOOKUP(globals x)k) -> (forall base len,X base len ->YcF s ev base len/\w2n msg+176<=w2n base/\ exists owns,Y7 x bs tx msg fence first owns/\owns base len) -> (forall a,w2n a+8<=w2n cursor ->(forall base len,X base len ->w2n a+8<=w2n base \/w2n base+len<=w2n a) ->memory t a=memory x a) ->Step t/\account_snapshot x t bs tx.
Proof.
intros builder Step After SepRows SepCache(Rows&Placed&Cache)Ptr Pt Al Span Dom Byte Keys Owned Frame.
destruct(Yk9 x ws bs item(proj1 Cache)Placed)as(Base&Woff).
pose proof Cache as(Cx&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep).
pose proof Lay as(Hp&Align&Lim&BT&TF&FM&F4&F5&BG&TG&L1&L2&L3&Gr&_).
assert(cursor=hp)by(unfold Yn in Ptr,Hp;rewrite Ptr in Hp;now injection Hp);subst cursor.
pose proof(Keys(strlit "bs")ltac:(cbn;tauto))as Bs.
pose proof(Keys(strlit "ts")ltac:(cbn;tauto))as Ts.
assert(Keep:forall a,YgDc bs tx msg log((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a A.
pose proof(YuH x bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as Below.
apply Frame;[destruct A as[Cell|J];[now apply Below|unfold YD in J;lia]|].
intros data len Hit.
destruct(Owned _ _ Hit)as(_&Above&owns&Rt&O).
destruct A as[A|J];[|unfold YD in J;lia].
destruct(YfHH x bs tx msg fence first owns data _ Rt O Above)as(h&old' &fresh' &warm' &H&B1&B2&B3&Ready&Off).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybl x hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(Y5i x x hp h bs _ _ _ eq_refl L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(Y5i x x hp h tx _ _ _ eq_refl L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(Y5i x x hp h msg _ _ _ eq_refl L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
exact(Off a A). }
split;[|exact(YiUn x t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay Dom Byte Keep)].
split.
- refine(Ygtj x t top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp old fresh warm L Rows Lay After Dom Byte _ Bs Ts _ Pt Al Span).
+intros key I;apply Keys;cbn in I|-*;tauto.
+intros a[[B|[T|[Msg|(r&b&len&I&Seg&Cell)]]]|J];try solve[apply Keep;unfold YgDc,Yi1;tauto].
apply in_app_or in I as[I|I].
2:{ apply Keep;left;right;right;right;exists r,b,len;auto. }
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
pose proof(YSc x hp r b len(proj1(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I))))Seg)as End.
apply Frame;[unfold YD in Cell;lia|].
intros d size Hit.
pose proof(SepRows r I d size b len(proj1(Owned d size Hit))Seg)as Clear.
unfold YU in Clear;unfold YD in Cell;lia.
- split.
{ apply(Yhg x t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros a _ Low;apply Frame;[lia|];intros b k U;destruct(Owned b k U)as(_&Above&_);lia. }
split.
+pose proof Cx as(h&H0&_&_&Low&C0).
unfold Yn in Hp,H0;rewrite Hp in H0;injection H0 as<-.
exists top;refine(conj Pt(conj Al(conj(proj2 Span)(conj Low _)))).
refine(Yjd x t hp top ws item C0(proj1 Span)_ Dom Byte _).
*apply Keys;cbn;tauto.
*intros base len a R W.
destruct(Yl7 x hp ws item Low C0 base len R)as(_&_&End).
unfold YD in W;apply Frame;[lia|].
intros d size Hit;destruct(Owned d size Hit)as(Alloc&Above&_).
destruct R as[(-> & ->)|Seg].
-- lia.
-- pose proof(SepCache d size Alloc base len Seg)as Away;unfold YU in Away;lia.
+split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact(Ysg x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay Pt Al Span Bs Ts Dom Byte(fun a K=>Keep a(or_introl K))).
Qed.
End QcVQ.
Module QcVR.
Import QcP.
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
Import QbYY QbZU Qbl3 QAC QbZ QeS Qci QZ QT Qa4 QIv Qcu Qmj Qap QfB QaG QaE Qzp QQ Qkl Qac Qbr Qaq QJ Qll QcVQ Qey Qmi QN Qau Qat QjR SiteTracker Qc9 Qjf Qae Qak.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YiUp {F}(s h x t:state 64 F)pl rows n bo arr log buf address lo kb ws item L ev rec tail bs tx msg fence first hp site args body ls rt ret:let Q:=@Yut F bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall q,List.In q L ->Yau(YcF s ev)q) -> (forall b len,YcF s ev b len ->forall c k,YV item c k ->YU b len c k) ->Ycb s x bs tx msg fence first ->Q x ->mapped h ->YF h ev ->YH ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yn s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->YcG s ev rec ->covered_step s x tx msg ->memaddrs x=memaddrs s -> (forall tab,Yl s ev 136=Word tab ->forall a,Yzu s tab ev a ->memory x a=memory s a) ->YgZ x ->lreach opcode h site x ->YJ site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->Q t/\account_snapshot x t bs tx.
Proof.
intros Q Before After SepRows SepCache Pres Old M Ev Fr Res H Msg Tx(tab&ok&on&oo&oc&size&stride&Pub&R&Order&_&BoundRec&_)Step Dom Keep Heap At Here(vs&Args&Look&Tick)Run.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(Yo2 _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yvw At))Ev)as Eu.
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(Y2u _ _ _ Look)as(d&key&val& -> &T&K&V).
pose proof(Ygi _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(QeS.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w& [= <-] &Arg).
assert(Slot:Yl x ev 136=Word tab).
{ unfold Yl;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(Yhb 136)=Some(ValWord d))in Arg.
rewrite(Yfl x ev 136 tab Eu(Ycr x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as<-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YHC s x y tx msg Step(YOE x y tx msg eq_refl eq_refl eq_refl))as Sy.
assert(My:mapped y)by exact Mu.
pose proof Heap as(cursor&P&Lo&Max&A).
assert(Py:Yn y cursor)by exact P.
destruct(YIQ(w2n cursor)y t _ My(ex_intro _ cursor(conj Py(conj(N.le_refl _)Max)))Run Logic.I)as(top&Pt&More&Cap).
destruct(Y2t y t _ My(ex_intro _ cursor(conj Py A))Run Logic.I)as(q&Qp&Al);rewrite Pt in Qp;injection Qp as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(FromY:Q t/\account_snapshot y t bs tx).
2:{ exact(conj(proj1 FromY)(Ych x y t bs tx(Yej x x y bs tx eq_refl(Yjc x bs tx))(proj2 FromY))). }
refine(YiUo s y t ev bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L(YeY s ev)cursor top After SepRows SepCache(YDS bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x y eq_refl Old)Py Pt Al(conj More Cap)D Byte _ _ _).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
+exact(YbU _ _(YbM(strlit "journal_n")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbU _ _(YbM(strlit "journal")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbU _ _(YbM(strlit "journal_cap")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbU _ _(YbM(strlit "bs")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbU _ _(YbM(strlit "ts")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
+exact(YbU _ _(YbM(strlit "ws")10) (Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)y t _(proj1 My)Run).
- intros base len Seg;destruct Res as(owns&Rt&Tickets).
destruct(Tickets ev rec(or_introl eq_refl)base len Seg)as(Own&Above).
split;[now left|split;[exact Above|exists owns]].
exact(conj(Ya0 x y _ _ _ _ _ eq_refl owns(Pres owns Rt))Own).
- intros a Low Clear.
exact(Ygsn s y t ev tx msg hp a tab ok on oo oc size stride key(Word val)ret H Pub Order R Sy Dom(fun p B=>Keep tab Pub p(or_intror(or_intror B)))My Heap T K V Run(ex_intro _ cursor(conj Py Low))Clear).
Qed.
End QcVR.
Module Q0A.
Import QcTu QcP QJE QaD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qbf QiD QbYq QbUp Qh0 Qas QT QU Qan QaF Qaa Qah QaE Qf8 QQ QbF Qbu Qac Qai Qaq QJ QbR Qll QQN QY QN SiteTracker QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YiUq input ctxt s0 k sys(en z o:S)ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target ws item items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in let C:=@Yut HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya1 start ws ->Yd5 en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->(w2n Yy<=w2n target/\w2n target+20<=dimword 64) ->C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z/\QcP.account_snapshot en z bs tx.
Proof.
intros D start main builder C Sys Visit U P Time Sponge Before After Layout Ix Addr Mode Live Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached main sys(Yh guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
assert(Child:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
pose proof(Ya7 _ _ _ _ _ _ _ _ Child Whole B)as T.
pose proof(YiX en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(Ygo x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp&Kb).
destruct(YiS9 input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge(proj1 I)target(or_introl(conj Kp Kb))eq_refl)as(Ry&Sxy).
assert(Mid:C y).
{ destruct(YDS bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After en x eq_refl Live)as(Rows&Place&Cache).
split.
- exact(YgIV input ctxt s0 k x y _ lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items D(reached_trans _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge Before After target Kp Kb eq_refl Rows).
- exact(YiRo input ctxt s0 k sys x y _ lower ws item kb bs pl rows n bo arr tx log builder msg fence first D Sys At U P B ltac:(lia)Layout Sponge target(or_introl(conj Kp Kb))eq_refl Cache Place). }
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdJ _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
split.
2:{ refine(Ych en x _ bs tx(Yej en en x bs tx eq_refl(Yjc en bs tx))_).
refine(Ych x y _ bs tx Sxy _).
lazymatch goal with|- account_snapshot y ?st bs tx=>refine(Yej y last st bs tx eq_refl _)end.
refine(Y5z y _ bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)Ry(fun _ _ W=>W)Dom Byte _).
intros q _ _ _ _;exact(f_equal(fun g=>fst g q)Data). }
apply(YTY bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After y _);[|exact Mid].
refine(conj(f_equal snd Data)(conj Dom(conj Byte _))).
intros q _;exact(f_equal(fun g=>fst g q)Data).
Qed.
Theorem YiUr input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first lo ws item items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in let C:=@Yut HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in reached QG.entry_call start main sys ->reached main sys opcode h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya1 start ws ->mapped h ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YJ site(strlit "is_account_alive")args ->QJ.entry_call x(strlit "is_account_alive")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->C x ->C z/\QcP.account_snapshot x z bs tx.
Proof.
intros D start main builder C Sys Hit U P Time Sponge Before After Layout M B At Here En Run Old.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Into.
destruct(YVA h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Sponge At Here)as(Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YaK _ _ _(proj1 B))as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(YiUq input ctxt s0 k sys y z o v lower kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w ws item items D Sys(reached_trans _ _ _ _ _ _ Hit Into)U P Time Sponge Before After Layout(YiX x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)eq_refl(conj Hi Fit) (YDS bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)Run)as(Z&Snap).
exact(conj Z(Ych x y z bs tx(Yej x x y bs tx eq_refl(Yjc x bs tx))Snap)).
Qed.
End Q0A.
Module QcVS.
Import QcP QPD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QiD QfZ QbiM QEb Qdl QbZ Qh0 Qas QT QU Qan QaF Qah QaE Qf8 QQ Qba QtJ Qnz Qac Qai Qaq QJ QbR Qab Qll QP0 Qnu QY QN SiteTracker QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YiUs input ctxt s0 k sys(h x z o:S)root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first lo ws item items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in let C:=@Yut HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in reached QG.entry_call start main sys ->reached main sys opcode h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya1 start ws ->mapped h ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->Yj h=Yj o ->YcA bs tx msg fence first o ev ->Yaj bs tx ->lreach opcode h site x ->YJ site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->C x ->C z/\QcP.account_snapshot x z bs tx.
Proof.
intros D start main builder C Sys Hit U P Sponge Before After Work M B Eq Loc Order At Here En Run Bound Old.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ At)Here En)as Into.
destruct(YgoA input ctxt s0 k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z D(reached_trans _ _ _ _ _ _ Sys Hit)U P M Eq B Loc Sponge Order At Here En Run Bound)as(key&Key&Ix&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Hit Into)as Path.
pose proof(YiX x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
assert(A:Ya y(strlit "addr")key)by reflexivity.
destruct(YDS bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)as(Rows&Cache).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Mode:account_key_phase true y tx key/\ Yfv y bs key \/Yfp y tx 8 20 key/\Yfp y bs 72 20 key).
{ destruct Key as[Sep|New].
- assert(Mode:Yet y bs tx key).
{ destruct Sep as[Low|Hi];[exact(Yp0 y bs pl rows n bo arr tx log builder msg fence first key I Low)|now left]. }
left;exact(Ygo y bs tx key(proj2(proj2 I))Mode).
- right;exact(YlJ y bs tx msg fence first key(Yca x y _ _ _ _ _ _(Ya0 x y _ _ _ _ _ eq_refl)New)(proj2(proj2 I))). }
destruct(YiRp input ctxt s0 k lower sys y z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items key v ws item kb D M0 Sys Path U P(conj Cache Rows)Before After Sponge Work Mode A Run Bound)as(Next&Live).
split;[exact(conj Live Next)|].
refine(Ych x y z bs tx(Yej x x y bs tx eq_refl(Yjc x bs tx))_).
refine(YiRz input ctxt s0 k y z v lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Run Bound Sponge I key _ A).
destruct Key as[Sep|NewKey];[now left|right].
exact(Yca x y _ _ _ _ _ _(Ya0 x y _ _ _ _ _ eq_refl)NewKey).
Qed.
End QcVS.
Module QcVT.
Import QcP Q0a.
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
Import QiD QbYq QbWU QbWO Qas QZ QT QU Qco Qaa QaE QQ Qbu Qac Qaq QJ Qll QkB QN Qat SiteTracker Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import extra.
Import alignment.
Section Warm.
Context {F:Type}(o:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(ws:word 64)(item:table_instance)(items:list table_instance).
Local Abbreviation Step:=(@Yut F bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Lemma YiUt(h x z:state 64 F)root stack ev rec tail l a b site args body ls rt v:mapped h ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->lreach opcode h site x ->YJ site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Step x ->Step z/\QcP.account_snapshot x z bs tx.
Proof.
intros M B At Here En Run Old.
destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygj o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)as(N&Ix&LF&LH).
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YyC y bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl y ev 168=Word(Yo a))by(rewrite TA;apply Ybx).
assert(S152:Yl y msg 152=Word(Yo a))by(rewrite TA,(proj1 Links);apply Ybx).
assert(Key:Ya y(strlit "addr")(ev+n2w 240)%w)by reflexivity.
destruct(YDS bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)as(Rs&Cs).
split.
2:{ exact(Ych x y z bs tx(Yej x x y bs tx eq_refl(Yjc x bs tx)) (YiSu y z ev bs pl rows n bo arr tx log builder msg fence first a _ v Fr RM Mx Act S168 S152 Key Run)). }
split.
- exact(warm_address_rows y z ev a hp _ v bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Fr Mx Act S168 Row Hp Lim Key Run S152 Hi ltac:(rewrite Bytes;exact Fit)Before After Rs).
- exact(YgL5 y z ev bs pl rows n bo arr tx log builder msg fence first ws item kb hp a _ v Fr Row Hp Al Lim Bytes Hi Fit Cs Mx Act S168 S152 Key Run).
Qed.
End Warm.
End QcVT.
Module QDe.
Import QpG QcP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QiD Qdl Qas QT Qan QaF QaE QQ Qba Qac Qai Qaq QJ QbR Qab Q0A Qll QcVS QcVT QN Qat SiteTracker QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Section Cases.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb ws:word 64) (item:table_instance)(items:list table_instance).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Step:=(@Yut HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items).
Definition YiUu lower f:Prop:=forall h site args x body ls rt v z,reached Yz s opcode h ->Yj h=Yj s ->lreach opcode h site x ->YJ site f args ->Step x ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Step z/\account_snapshot x z bs tx.
Theorem YiUv input ctxt s0 k root stack ev rec tail l a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya1 start ws ->mapped s ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->YiUu lower(strlit "move_ether") ->YiUu lower(strlit "emit_transfer_log") ->YiUu lower(strlit "htab_set") ->YiUl s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Yz s lower.
Proof.
intros D start Sys U P Floor Before After Cache M B Loc Order Move Emit Del.
intros h site f args x body ls rt v z Hit Eq Name At Here Old En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as Bh.
destruct Name as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
- exact(YiUt s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After h x z root stack ev rec tail l a b site args body ls rt v Mh Bh At Here En Call Old).
- exact(YiUr input ctxt s0 k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first lo ws item items D Sys Hit U P Bound Floor Before After Cache Mh Bh At Here En Call Old).
- exact(YiUs input ctxt s0 k s h x z s root stack ev rec tail l a b site args body ls rt v lower kb bs pl rows n bo arr tx log buf address msg fence first lo ws item items D Sys Hit U P Floor Before After Cache Mh Bh Eq Loc Order At Here En Call Bound Old).
- exact(Move h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
- exact(Emit h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
- exact(Del h site args x body ls rt v z Hit Eq At Here Old En Call Bound).
Qed.
End Cases.
End QDe.
Module QcVU.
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
Import QiD QbZR QAC QbZQ QblR QbYi QbiV QbiX Qdl QbZ QI8 Qbid Qh0 Qas QZ QT Qag Qcu Qan Qmj QaF QfB QaG Qah QcLU QaE QQ Qba Qbu Qac Qai QJ QcVR QDe QY Qnc QN Qau Qc5 Qat SiteTracker QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem YiUw input ctxt initial k address lo kb ws item items s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in Ykl s bs tx msg fence first ev -> (forall q,List.In q items ->Yau(YcF s ev)q) -> (forall b len,YcF s ev b len ->forall c k,YV item c k ->YU b len c k) ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YiUu s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items lower(strlit "htab_set").
Proof.
intros D boot main builder Log SepRows SepCache Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
pose proof(reached_root Yz s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcG s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaK _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Prev:Ycb s x bs tx msg fence first).
{ refine(YgSs h x site args(fun u=>Ycb s u bs tx msg fence first)Mh _ _ _ At Here).
- intros u w Data Dm By Pre owns Rt.
refine(Yji u w bs tx msg fence first owns(Pre owns Rt)Dm By _ _).
+intros name _;now rewrite(f_equal snd Data:globals w=globals u).
+intros p _;now rewrite(f_equal fst Data:memory w=memory u).
- intros mid Path owns Rt.
exact(proj1(Ygte input ctxt initial k main s h mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path owns Rt)).
- intros q u argv p ls0 rt0 w val A C Ent R Pre.
pose proof(YKM input ctxt initial k main s h u s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDo h u q argv A C))as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGY s u ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(Y8 _ _ _ _ A)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeF _ _ _ _ _ _ _ _ _ Trail C Ent)as Into.
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvw Trail))Eh)as Ex.
destruct Ent as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of R with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(Ygok input ctxt initial k s y w ev rec bs tx msg fence first val D M0(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header(Yfr s u y _ _ _ _ _ Pre(Ya0 u y _ _ _ _ _ eq_refl))R). }
destruct(Yi3l input ctxt initial k main s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log(fun h' mid H E Path=>Y15 input ctxt initial k main s h' mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
exact(YiUp s h x z pl rows n bo arr log buf address lo kb ws item items ev rec tail bs tx msg fence first hp site args body ls rt v Before After SepRows SepCache Prev Old Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call).
Qed.
End QcVU.
Module QcVV.
Import QcVQ QcP.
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
Import HostMemory.
Import Qhr QcD QbYV QbXb QblU QblV QblS QbXd QbTI QyT QI8 Qbhy QEU Qas QZ QT Qag Qa4 Qmj Qap QfB QaG QaE QeR QQ Qac QJ Qll Qnc QN Qau Qat QG Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Theorem YiUx input ctxt s0 k(s:state 64 HostMemory.HostMemory)x t ev rec l ret bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let Step:=@Yut HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->YH ev ->YF s ev ->YF x ev ->YcG s ev rec ->Yl s ev 88=panSem.Word l ->YgPw s x ev ->w2n log+YP<=w2n tx ->Ykl s bs tx msg fence first ev -> (forall q,List.In q L ->Yau((YcF s ev))q) -> (forall b len,(YcF s ev)b len ->forall c k,YV item c k ->YU b len c k) ->Y3V s x bs pl rows n bo arr tx log builder msg fence first ->Step x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return ret),t) ->Step t/\account_snapshot x t bs tx.
Proof.
intros D start builder Step M Visit Fr E Ex Live Slot Head After Res SepRows SepCache Pres(Rows&Placed&Cache)Run.
pose proof Cache as(Cx&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep).
pose proof Lay as(H&Align&Lim&BT&TF&FM&_).
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct(YgNP x t _ hp ret(or_introl eq_refl)Mx H Align Lim Run)as(top&Pt&Al&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Bs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by exact(YbU _ _(YbM(strlit "bs")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
assert(Ts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by exact(YbU _ _(YbM(strlit "ts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
assert(Keep:forall a,YgDc bs tx msg log((old++fresh)++warm)a ->memory t a=memory x a).
{ intros a Cell;exact(Ygti input ctxt s0 k s x t ev rec l hp ret a bs pl rows n bo arr tx log builder msg fence first old fresh warm D M Visit Fr E Ex Live Slot Head After Res(Pres(ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay)))))Lay Cell Run). }
destruct(Yk9 x ws bs item Cx Placed)as(Base&Off).
assert(Older:forall a,w2n a+8<=w2n hp -> (forall data cap,Yl s l 0=panSem.Word data ->Yl s l 16=panSem.Word(n2w cap) ->cap<dimword 64 ->w2n data<scratchStart ->(YcF s ev)data(8*cap) ->w2n a+8<=w2n data \/w2n data+8*cap<=w2n a) ->memory t a=memory x a).
{ intros a Low Away.
refine(Y1s input ctxt s0 k x t ev hp ret a D M Visit Fr Ex H Lim Low _ Run).
refine(Ygtf s x ev rec l a Live Fr Slot Head _ _).
- change(w2n hp<=scratchStart)in Lim;lia.
- intros data cap Data Size Small Heap.
apply(Away data cap Data Size Small Heap);right;exists l,cap;auto 8. }
assert(Band:forall a,w2n a+8<=w2n bs ->memory t a=memory x a).
{ intros a Low;pose proof Lay as(_&_&_&_&_&_&MF&FH&_).
apply Older;[lia|];intros data cap Data Size Small Heap _.
destruct(Res l data cap Slot Data Size Small Heap)as(Above&_);lia. }
split;[|exact(YiUn x t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay Dom Byte Keep)].
split.
- refine(Ygtj x t top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp old fresh warm L Rows Lay After Dom Byte _ Bs Ts _ Pt Al Span).
+intros key I;destruct I as[<-|[<-|[<-|[]]]].
*exact(YbU _ _(YbM(strlit "journal_n")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
*exact(YbU _ _(YbM(strlit "journal")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
*exact(YbU _ _(YbM(strlit "journal_cap")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x t _(proj1 Mx)Run).
+intros a[[B|[T|[Msg|(r&b&len&I&Seg&Cell)]]]|J];try solve[apply Keep;unfold YgDc,Yi1;tauto].
apply in_app_or in I as[I|I].
2:{ apply Keep;left;right;right;right;exists r,b,len;auto. }
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
pose proof(YSc x hp r b len(proj1(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I))))Seg)as End.
unfold YD in Cell;apply Older;[lia|].
intros data cap _ _ _ _ Chain.
pose proof(SepRows r I data(8*cap)b len Chain Seg)as Away;unfold YU in Away;lia.
- split;[apply(Yhg x t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed);intros;auto|].
split.
+pose proof Cx as(h&H0&_&_&Low&C0).
unfold Yn in H,H0;rewrite H in H0;injection H0 as<-.
exists top;refine(conj Pt(conj Al(conj(proj2 Span)(conj Low _)))).
refine(Yjd x t hp top ws item C0(proj1 Span)_ Dom Byte _).
*exact(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_emit_transfer_log,x)(proj1 Mx)eq_refl _ _ Run).
*intros base len a R W.
pose proof(Yl7 x hp ws item Low C0 base len R)as(_&_&End).
unfold YD in W;destruct R as[(-> & ->)|Seg];[apply Band;lia|].
apply Older;[lia|];intros data cap _ _ _ _ Chain.
pose proof(SepCache data(8*cap)Chain base len Seg)as Away;unfold YU in Away;lia.
+split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact(Ysg x t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay Pt Al Span Bs Ts Dom Byte(fun a K=>Keep a(or_introl K))).
Qed.
End QcVV.
Module QcVW.
Import QcP.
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
Import QiD QAC QbZQ QblR QbYi QbiV Qdl QbZ QI8 Qh0 Qas QZ QT Qag Qcu Qan Qmj QaF QfB QaG Qah QaE QQ Qba Qbu Qac Qai QJ Qll QDe QcVV QY QN Qau Qc5 Qat SiteTracker QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem YiUy input ctxt initial k address lo kb ws item items s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in Ykl s bs tx msg fence first ev -> (forall q,List.In q items ->Yau(YcF s ev)q) -> (forall b len,YcF s ev b len ->forall c k,YV item c k ->YU b len c k) ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YiUu s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items lower(strlit "emit_transfer_log").
Proof.
intros D boot main builder Res SepRows SepCache Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
pose proof(reached_root Yz s)as Site.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcG s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaK _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
pose proof(YKM input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDo h x site args At Here))as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGY s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Y8 _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeF _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yvw Trail))Eh)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Ygte input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDo h x site args At Here))as Rel.
assert(FromY:(@Yut HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items)z/\account_snapshot y z bs tx).
2:{ exact(conj(proj1 FromY)(Ych x y z bs tx(Yej x x y bs tx eq_refl(Yjc x bs tx))(proj2 FromY))). }
refine(YiUx input ctxt initial k s y z ev rec l v bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items D M0(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))Fr Ev Ex Packet Slot Header After Res SepRows SepCache _(YDS bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)Call).
intros _ owns Rt;exact(Ya0 x y _ _ _ _ _ eq_refl owns(proj1(Rel owns Rt))).
Qed.
End QcVW.
Module QVM.
Import Qac QcUD QcP QcTp Qpl QaT Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbf QZ QT QbMl Qb0t Qav Qeu QajN QaE QQ Qba Qeh Qf2 QdF Qaf Qaq Qaci QJ QbMj Qaj QN Qc5 Qaz QbMq Qbz Qak QFq.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation table_set:= (Yh guestFn_htab_set).
Local Abbreviation Yu9:= (Yh guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000[](Qeh.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||mark_call f||key_call f.
Local Definition prefix_leaf p:=arithmetic_read_only(arithmetic_reader 10)p.
Local Example storage_clear_prefix_checked:forallb(YaD clear_site in_clear)(functions guestAst)=true/\ reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example clear_prefix_decls:FLOOKUP Yi(strlit "htab_set")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\ FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yu9,One)) /\ YeU(strlit "htab_set")=true/\YeU(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.
Lemma YUY {F}(s t:state 64 F)bs tx:memory t=memory s ->memaddrs t=memaddrs s ->be t=be s ->account_snapshot s t bs tx.
Proof.
intros Mem Dom Byte;split.
- intros spec I z h br R Name Keep;split.
+unfold Yl;rewrite Mem;exact Name.
+intros b len a Part Cell;rewrite Mem;exact(Keep b len a Part Cell).
- intros X Prev hp r(Base&Width&Wide&Live)Slot b len Seg Early.
refine(Prev hp r(conj Base(conj Width(conj Wide _)))_ b len Seg Early).
+refine(Ymt t s hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)Width eq_refl(eq_sym Dom) (eq_sym Byte)_).
intros;now rewrite Mem.
+unfold Yl in Slot;now rewrite Mem in Slot.
Qed.
Theorem YiUz {F}(en caller:state 64 F)bs pl rows n bo arr tx log builder msg fence first:mapped en ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->reached clear_storage en YJx caller ->account_snapshot en caller bs tx.
Proof.
intros Map(Ready&Reads&Floor&Linked)Order Key High After At.
set(P:=fun s=>account_snapshot en s bs tx).
assert(Same:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t Data Dom Byte Snap.
exact(Ych en s t bs tx Snap(YUY s t bs tx(f_equal fst Data)Dom Byte)). }
assert(Seed:P en)by exact(Yjc en bs tx).
assert(Fit:w2n(YE bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
assert(Mark:clear_site YJx=true)by(vm_compute;reflexivity).
destruct storage_clear_prefix_checked as(Closed&Prefix).
refine(YdbD clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee clear_storage en YJx caller _ _ Closed Prefix(reached_root _ _)Seed At Mark).
- intros p Good s r t Visit Live Run Flow.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(YdJ _(@Yb3 F 10)p Good s t r(YN _ _(proj1 Map)_ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[[Read|Write]|Make].
all:pose proof(YN _ _(proj1 Map)_ _ Visit)as Code.
all:pose proof Enter as(vs&Operands&Lookup&Tick).
+rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(@Yb3 F 10 name Read vs body ls rt Lookup(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+unfold mark_call in Write;apply bool_decide_spec in Write;subst name.
destruct(YcD s t(strlit "htab_set")xs body ls rt r Code(proj1(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yal s _ _ _ _ _ _ _ _ Code(proj1 clear_prefix_decls)Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en table_set z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
pose proof(YSZ en s p(strlit "htab_set")xs bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here ltac:(vm_compute;reflexivity))as Init.
destruct Init as(Tables&Indexes&Ordered&Links&_).
pose proof(Yd0 s z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl(conj Tables(conj Indexes(conj Ordered Links))))as Tz.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(Y2V en z tx(proj1 Map)Entered Ts)as(tab&key&_&Field&T&K&V).
refine(Ych en z t bs tx(Same s z eq_refl eq_refl eq_refl Live)_).
refine(YiRt z t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 24 52 56 32)tab ret(proj1 Tz)ltac:(right;right;now left)Field(path_mapped _ _ _ _ Map Entered)T _).
left;exists key,(n2w 1);exact(conj K(conj V Run)).
+unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(YcD s t(strlit "sk_make")xs body ls rt r Code(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yal s _ _ _ _ _ _ _ _ Code(proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en Yu9 z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs))).
{ rewrite(Ym2 en z clear_storage Yu9(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- do 2 right;left;reflexivity. }
destruct(YjU z t(YE bs)ret Code Installed Fit Run)as(Names&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
pose proof(YSZ en s p(strlit "sk_make")xs bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Linked Visit Here ltac:(vm_compute;reflexivity))as Init.
refine(Ych en s t bs tx Live _).
exact(YiSo s t bs pl rows n bo arr tx log builder msg fence first(proj1 Order)ltac:(lia)Names Domain Byte Words(proj1 Init)).
Qed.
End QVM.
Module QcVX.
Import QVM QcUC Qb3h QaR.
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
Import QaD Qas QZ QT QU Qvo Qaa QaE QQ Qac QJ QcTp QcP QbM8 QN QaT Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YiV0 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first rowfloor kbuf address lo L tab key ret:mapped s ->YbN s bs pl rows n bo arr tx rowfloor log kbuf address builder msg fence first lo L ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yl s tx 32=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->account_snapshot s t bs tx.
Proof.
intros M(prior& (rn&N&_&D&_&R&_) &_)Before After Slot T K Run.
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
assert(Own:owns log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_&TF&FM&MF&FH&_).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YfrL(Yh guestFn_jdel)s s t hp log tab key rn ret M H Lim Fit J Cap T K N(reached_root _ _)Run)as[Same|(en&fin&rv&next&AtE&Ev&Ft&Te&Ke&Aln&Span&Ge&De&Be&Jf)].
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(YUY s t bs tx(f_equal fst Same)Dom Byte). }
assert(Hen:Yn en next).
{ unfold Yn;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Pen:Y7 en bs tx msg fence first owns).
{ refine(YZm s en bs tx msg fence first hp next owns log R H Hen Aln Span Before After Own _ _ De Be(fun a Bound=>Jf a(or_introl Bound)));apply Keys;discriminate. }
assert(Se:Yl en tx 32=Word tab).
{ unfold Yl;rewrite Jf;[exact Slot|left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
refine(Ych s en t bs tx(region_snapshot s en bs pl rows n bo arr tx log builder msg fence first hp log YP R H De Be Own Before After(fun a E Gap=>Jf a(or_introl E)ltac:(lia)))_).
refine(Yej en fin t bs tx Ft _).
refine(YiRt en fin bs pl rows n bo arr tx log builder msg fence first(Build_record_table 32 20 24 8)tab rv Pen ltac:(cbn;auto 10)Se(path_mapped _ _ _ _ M AtE)Te _).
now right.
Qed.
End QcVX.
Module QcVY.
Import QVM QcVX QcP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q9L Qju QblG QblJ QblK QMm Qdl Qas QZ QT QUm QbMl Qvo QaE QQ Qba Qac QJ Qab Qaj QY QN Qc5 QG Qaz QbMq Qbz QaT QzM QlS.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation Rows:=(fun L(x:S)=>YbN x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L).
Local Abbreviation Cache:=(fun ws item kb(x:S)=>YbV x ws item kb bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation jdel:=(Yh guestFn_jdel).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
  Theorem YiV1 start u t ret L ws item kb:mapped start ->reached QG.entry_call start clear_storage u ->88<=w2n ws ->w2n ws+40<=w2n bs ->YpC log L item ->Yaj bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->Rows L u ->Cache ws item kb u ->evaluate(clear_storage,u)=(Some(panSem.Return ret),t) ->account_snapshot u t bs tx.
Proof.
intros M Visit Base Span Gap Order KeyGap After Init Key Ru Cu Run.
pose proof(path_mapped _ _ _ _ M Visit)as Map.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
set(P:=fun x:S=>Rows L x/\Cache ws item kb x).
assert(Same:forall a b:S,Yx b=Yx a ->memaddrs b=memaddrs a ->be b=be a ->P a ->P b).
{ intros a b Data Dom Byte(Ra&Ca);split.
- refine(YzW a b bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After _ Ra).
exact(conj(f_equal snd Data)(conj Dom(conj Byte(fun c _=>f_equal(fun m=>m c)(f_equal fst Data))))).
- exact(YfxG a b ws item kb bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Ca). }
destruct(YftY u t ret(proj1 Map)Run)as[Early|(caller&z&last&value&At&Seen&Entry&Eval&Exit)].
- destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(YUY u t bs tx(f_equal fst Early)Domain Byte).
- assert(Pre:P caller).
{ refine(YgtS u caller bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address lo L ws item kb Map Init Order Key KeyGap After Ru Cu At _).
intros x y rv tab Entered Tx Field T K V Rx Cx Step.
exact(YgtR x y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L ws item kb tab rv(path_mapped _ _ _ _ Map Entered)Order After Tx Field T K V Rx Cx Step). }
destruct(Same caller z(f_equal(@Yx _)Entry)(f_equal memaddrs Entry)(f_equal be Entry)Pre)as(Rz&Cz).
pose proof(YiUz u caller bs pl rows n bo arr tx log builder msg fence first Map Init Order Key KeyGap After At)as Scan.
refine(Yej u last t bs tx Exit _).
refine(Ych u z last bs tx(Yej u caller z bs tx Entry Scan)_).
pose proof Init as(Ready&Reads&Floor&Links).
destruct(YSZ u caller YJx(strlit "jdel")Y6F bs pl rows n bo arr tx log builder msg fence first Map Ready Reads Floor Order Key Links At ltac:(split;reflexivity)ltac:(vm_compute;reflexivity))as(R&Indexes&Ordered&Linked&Whole&Scratch&Message).
pose proof(Yd0 caller z _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Entry)(f_equal memaddrs Entry)(f_equal be Entry) (conj R(conj Indexes(conj Ordered Linked))))as Tz.
assert(Eq:Yl z tx 32=Yl u tx 32).
{ change(Yl(Yj z)tx 32=Yl u tx 32);rewrite Entry;exact(Whole 32 ltac:(lia)). }
pose proof(reached_trans _ _ _ _ _ _ Visit Seen)as Path.
pose proof(proj1 Init)as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(YZP u z tx(proj1(path_mapped _ _ _ _ M Visit))Seen Ts)as(tab&addr&_&Slot&T&K).
rewrite<-Eq in Slot.
exact(YiV0 z last bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address lo L tab addr value(path_mapped _ _ _ _ M Path)Rz Before After Slot T K Eval).
Qed.
End Loss.
End QcVY.
Module QcVZ.
Import QcUC Qb3h QaR.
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
Import QaD Qas QZ QT QU Qaa QaE QQ Qac QJ QcTp QcP QlH QaJ QN QaT Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YiV2 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Yl s tx 16=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->account_snapshot s t bs tx.
Proof.
intros M R Before After J Cap Slot T K V Run.
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
assert(Own:owns log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_&TF&FM&MF&FH&_).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YEM(Yh guestFn_jset)s s t hp log tab key value ret M H Lim Fit J Cap T K V(reached_root _ _)Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
assert(Hen:Yn en next).
{ unfold Yn;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
assert(Pen:Y7 en bs tx msg fence first owns).
{ refine(YZm s en bs tx msg fence first hp next owns log R H Hen Aln Span Before After Own _ _ De Be(fun a Bound=>Jf a(or_introl Bound)));apply Keys;discriminate. }
assert(Se:Yl en tx 16=Word tab).
{ unfold Yl;rewrite Jf;[exact Slot|left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
refine(Ych s en t bs tx(region_snapshot s en bs pl rows n bo arr tx log builder msg fence first hp log YP R H De Be Own Before After(fun a E Gap=>Jf a(or_introl E)ltac:(lia)))_).
refine(Yej en fin t bs tx Ft _).
refine(YiRt en fin bs pl rows n bo arr tx log builder msg fence first(Build_record_table 16 20 24 32)tab rv Pen ltac:(cbn;auto 10)Se(path_mapped _ _ _ _ M AtE)Te _).
left;exists key,value;auto.
Qed.
End QcVZ.
Module QcVa.
Import QJX QVM QcVZ QcP.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbf QYN Qju QbZi QfZ QCp Qbfd Qdl QFa QDl QZ QT QJs QbMm QU Qvo QaE QQ Qba Qac QEa QJ Qec Qab Qaj Qfc QbMs QbMr QaJ QOB QN Qat QG Qaz Qbz QaT Qae QdB Qkg Qa0 QFq QzM QmG QlS QblF.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiV3(start en t:S)floor kbuf address lo L ws item kb bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in let Rows:=fun x:S=>YbN x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in let Cache:=fun x:S=>YbV x ws item kb bs pl rows n bo arr tx log builder msg fence first in mapped start ->reached QG.entry_call start commit en ->88<=w2n log ->88<=w2n ws ->w2n ws+40<=w2n bs ->YpC log L item ->Rows en ->Cache en -> (forall u v value,reached commit en clear_storage u ->R u ->Yb0 u bs tx ->Yb7 u tx -> (forall spec,List.In spec tx_rows ->Ygp u tx spec) ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->Rows u ->Cache u ->evaluate(clear_storage,u)=(Some(panSem.Return value),v) ->account_snapshot u v bs tx/\Rows v/\Cache v) ->mapped en ->R en ->Yb0 en bs tx ->Yb7 en tx -> (forall spec,List.In spec tx_rows ->Ygp en tx spec) ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Ya en(strlit "addr")ca ->(Ycv bs ca \/YgS en bs tx msg fence first ca) ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->account_snapshot en t bs tx/\Rows t/\Cache t.
Proof.
intros R Rows Cache M At Low Base Span Gap R0 C0 Clear Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>account_snapshot en st bs tx/\R st/\Yb0 st bs tx/\Yb7 st tx/\ (forall spec,List.In spec tx_rows ->Ygp st tx spec) /\ (Ycv bs ca \/YgS st bs tx msg fence first ca) /\Rows st/\Cache st).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Snap&Tables&Indexes&Ordered&Linked&Read&Ru&Cu);split.
{ exact(Ych en u v bs tx Snap(YUY u v bs tx(f_equal fst Data)Dom Byte)). }
split.
- exact(YxO u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEI u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(Yic u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*split.
{ intros spec Member;exact(YBQ u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ destruct Read as[K|K];[now left|right].
refine(YmF u v _ _ _ _ _ _ _ K).
intros X H;exact(proj1(proj2(Yrx u v bs tx msg fence first Data Dom Byte)X H)). }
assert(G:globals v=globals u)by exact(f_equal snd Data).
assert(E:memory v=memory u)by exact(f_equal fst Data).
split.
{ pose proof Ru as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(YxN u v hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Ru _ _ Before After).
- constructor;[exact H|unfold Yn;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact Dom|exact Byte|].
intros;now rewrite E.
- intros;now rewrite G. }
refine(YzN ws item kb bs pl rows n bo arr tx log builder msg fence first u v _ _ Dom Byte _ Cu).
all:intros;first[now rewrite G|now rewrite E]. }
assert(Writers:Yyp commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yj u)u eq_refl eq_refl eq_refl Inv)as(Snap&Tables&Indexes&Ordered&Linked&Read&Ru&Cu).
pose proof(Ym2 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|do 3 right;left;reflexivity]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite Bind;[exact Cap|do 4 right;left;reflexivity]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(Ygt7 start en u v value bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ws item kb ca M Before Low After At Addr Visit Eval Ordered Read Ru Base Span Cu Gap)as(Rv&Cv&_).
apply(Same v(Yj v)eq_refl eq_refl eq_refl).
split.
{ pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(Yzr en u tx Code Visit Ts)as(tab&k&val&_&Slot&T&Arg&V).
exact(Ych en u v bs tx Snap(YiV2 u v bs pl rows n bo arr tx log builder msg fence first tab k val value(path_mapped _ _ _ _ Map Visit)Tables Before After J C Slot T Arg V Eval)). }
destruct Read as[Sep|Created].
+assert(Supported:forall z hp row key,Ya u(strlit "key")key ->reached jset u(Yh guestFn_htab_set)z ->Yn z hp ->Yl z tx 16=Word(Yo row) ->Ybl z hp row ->Ya z(strlit "key")key ->Yaw row=20 ->w2n tx+72<=w2n(Yo row) ->YO7 z hp row key).
{ intros z hp row key Arg _ _ _ _ _ Width Lower.
pose proof(Yzb en u ca Code Addr Visit)as Exact.
change(FLOOKUP(locals u)(strlit "key")=Some(ValWord ca))in Exact.
assert(key=ca)by(unfold Ya in Arg;rewrite Exact in Arg;now injection Arg).
subst key;left;rewrite Width;destruct Sep as[Small|High];[left;left;lia|right;exact High]. }
destruct(YftQ en u v bs pl rows n bo arr tx log builder msg fence first value Map Tables Indexes Ordered Linked Before After J C Visit Supported Eval)as(New&NewIndexes&NewOrder&NewLinks&_).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_introl Sep)(conj Rv Cv)))))).
+destruct(YgtJ en u v bs pl rows n bo arr tx log builder msg fence first value ca Map Tables Indexes Ordered Linked Before After J C Visit Addr Created Eval)as(New&NewIndexes&NewOrder&NewLinks&Own&_).
exact(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(conj(or_intror(YmF u v _ _ _ _ _ _ Own Created))(conj Rv Cv)))))).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Key|do 2 right;left;reflexivity]).
destruct(Y4e u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yj v)eq_refl eq_refl eq_refl).
destruct(Clear u v value Visit Tables Indexes Ordered Linked K Ru Cu Eval)as(Step&Layout).
split;[exact(Ych en u v bs tx Snap Step)|].
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split;[|exact Layout].
destruct Read as[Sep|Created];[now left|right].
refine(YmF u v _ _ _ _ _ _ _ Created).
intros X H;exact(proj1(proj2(YgTM u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X H)). }
destruct(Y0H en t ret P Code Same Writers Run(conj(Yjc en bs tx)(conj Ready(conj Reads(conj Floor(conj Links(conj CK(conj R0 C0))))))))as(Sn&_&_&_&_&_&Result).
exact(conj Sn Result).
Qed.
End QcVa.
Module QcVb.
Import QblL QcVY QcVa QcP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qju QblG QblK Qdl Qas QT QUm QbMl QU Qvo QaE QQ Qba Qac QJ Qab QY QN Qc5 QG Qaz QbMq Qbz QaT QzM QmG QlS.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation Rows:=(fun L(x:S)=>YbN x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L).
Local Abbreviation Cache:=(fun ws item kb(x:S)=>YbV x ws item kb bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation jdel:=(Yh guestFn_jdel).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Theorem YiV4 start u t ret ca L ws item kb:mapped start ->reached QG.entry_call start commit u ->88<=w2n ws ->w2n ws+40<=w2n bs ->YpC log L item ->Yaj bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Tables u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) ->Rows L u ->Cache ws item kb u ->Ya u(strlit "addr")ca ->(Ycv bs ca \/YgS u bs tx msg fence first ca) ->evaluate(commit,u)=(Some(panSem.Return ret),t) ->account_snapshot u t bs tx/\Rows L t/\Cache ws item kb t.
Proof.
intros M Visit Base Span Gap Order High After(RM&Index&Floor&All)Key Ru Cu Arg Read Run.
pose proof Ru as(_& (_&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
pose proof Dir as(_&_&_&_&_&_&J&Cap&_).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
refine(YiV3 start u t first(n2w 0)address lo L ws item kb bs pl rows n bo arr tx log builder msg fence first ret ca M Visit ltac:(lia)Base Span Gap Ru Cu _(path_mapped _ _ _ _ M Visit)RM Index Floor All Order Key Before After J Cap Arg Read Run).
intros x y v Site R I F Links Installed Rx Cx Eval.
split.
- exact(YiV1 bs pl rows n bo arr tx log buf address msg fence first lo start x y v L ws item kb M(reached_trans _ _ _ _ _ _ Visit Site)Base Span Gap Order High After(conj R(conj I(conj F Links)))Installed Rx Cx Eval).
- exact(YgtT bs pl rows n bo arr tx log buf address msg fence first lo start x y v L ws item kb M(reached_trans _ _ _ _ _ _ Visit Site)Base Span Gap Order High After(conj R(conj I(conj F Links)))Installed Rx Cx Eval).
Qed.
End Loss.
End QcVb.
Module QcVc.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import panLang.
Import QT Qag QaW Qa6 QnM QFg Qsi Qbd Qd4 Qc1 Qaf QJ QY QkH QN QG Qjp.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Theorem YiV5 input ctxt s0 k sys p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_move_ether)sys ->reached(Yh guestFn_move_ether)sys p u ->FLOOKUP(globals u)YaF=FLOOKUP(globals(YcC start))YaF.
Proof.
intros D start Root Later.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct ProofBatch0087.Qsi.journal_entry_checks as(_&_&_&Closed&Safe).
destruct(Yfu _ _ _ Closed _ _ _ _ C Safe move_initialized Root)as(q&st&K&Visit&From).
pose proof(Yc7 Yeg _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ From Later)as Route.
assert(Stable:keeps_key YaF YsS Yev=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _(YN _ _ C _ _ Visit)Stable Route)).
exact(Y3s input ctxt s0 k st D Visit).
Qed.
End QcVc.
Module QEp.
Import QPD QcVb QVM QJE QcP.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics.
Import Qjr QblL QblM QzM Qbg4 QTg QyT QbZh QD8 QbZ Q06 QWt QblO QDl QEU Qas QT QDz QU QcK Qan Qah Qtt QmG QaE Qf8 QQ QbF Qba Qf2 QtJ Qnz Qac Qai QdF Qaf QJ QbR Qll QP0 QcVc Qnu QY QN Qc5 QG QlS QcJ2 Qaz Qbz Qae Qak QFq QbMu Q1B.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Local Example get_declaration:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeU get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Theorem YiV6 input ctxt initial k ws item L en fin value lower buf address lo kb bs pl rows n bo arr tx log msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let builder:=BuilderKeyBuffer buf in let Step:=@Yut HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start move en ->Ya1 start ws ->YpC log L item ->w2n(YE bs)+64<=w2n log ->Step en ->R en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (Ycv bs sender \/YgS en bs tx msg fence first sender) -> (Ycv bs recipient \/YgS en bs tx msg fence first recipient) ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Step fin/\account_snapshot en fin bs tx.
Proof.
intros D start builder Step R Root Work Gap High Initial Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>(Step x/\account_snapshot en x bs tx) /\ R x/\ Ycb en x bs tx msg fence first).
assert(Range:forall addr,Ycv bs addr ->Ynu tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
refine(proj1(_:P fin)).
apply(Ygta en fin P value M(conj(conj Initial(Yjc en bs tx))(conj Live(fun X V=>V))));[| | | | |exact Whole].
- intros x y Same Domain Byte((Old&Snap) &Tables&Word);split.
{ split;[|exact(Ych en x y bs tx Snap(YUY x y bs tx(f_equal fst Same)Domain Byte))].
apply(YTY bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x y);[|exact Old].
exact(conj(f_equal snd Same)(conj Domain(conj Byte(fun a _=>f_equal(fun p=>fst p a)Same)))). }
split.
+exact(Yd0 x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+intros X V;exact(proj1(proj2(Yrx x y bs tx msg fence first Same Domain Byte)X(Word X V))).
- intros x(_& (Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Old&Snap) & (Tables&Idx&Floor&Links) &Word)Frame Upper Keys;split.
{ destruct Old as(Rows&Place&Cache).
destruct Frame as[Ptr Pt Al Span Bg Tg Dom Byte Below].
split.
2:{ refine(Ych en x y bs tx Snap(Y1A x y bs pl rows n bo arr tx log builder msg fence first _ Tables(fun _ _ W=>W)Dom Byte _)).
intros h a Hh _ End _ _;unfold Yn in Ptr,Hh;rewrite Ptr in Hh;injection Hh as<-;exact(Below a End). }
destruct(fresh_layout x y hp top bs pl rows n bo arr tx log buf msg fence first address lo L ws item kb(@Build_fresh_output _ _ _ _ _ Ptr Pt Al Span Keys Dom Byte(fun a _=>Below a)Upper)Sponge(proj1 Work)Before After Rows Cache)as(Ry&Cy).
refine(conj Ry(conj _ Cy)).
pose proof Cache as(_&_&_&h&_&_&_& (H&_&_&BT&TF&FM&MF&FH&_) &_).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
apply(Yhg x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place).
intros q _ Bound;apply Below;lia. }
split.
+exact(Yq1 x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+intros X V;exact(proj1(Yv4 x y bs tx msg fence first hp top Frame X(Word X V))).
- intros site args Here x body ls rt r y At((Old&Snap) &Tables&Word)Enter Run Flow.
pose proof(YN _ _(proj1 M)_ _ At)as C.
destruct(YcD x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yal x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(Yd0 x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Ycb en z bs tx msg fence first).
{ intros X V;exact(Ya0 x z _ _ _ _ _ eq_refl X(Word X V)). }
assert(Case:exists key,Ya z(strlit "addr")key/\ (Ycv bs key \/YgS z bs tx msg fence first key)).
{ destruct(YLI en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(YmF en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(YmF en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Out:R y/\Ycb z y bs tx msg fence first).
{ destruct Safe as[K|K].
- split.
+exact(proj1(YP6 input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time)).
+intros X V;exact(proj1(YZ4 input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key D Visit Releases Saved Run Time Sponge Addr K Tz X V)).
- destruct(YhsA input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time)as(Post&Rel&_).
split;[exact Post|intros X V;exact(proj1(Rel X V))]. }
split.
{ destruct(YDS bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L Before After x z eq_refl Old)as(Rows&Cache).
pose proof Tz as(Rm&Ix&_).
assert(Mode:account_key_phase true z tx key/\Yfv z bs key \/Yfp z tx 8 20 key/\Yfp z bs 72 20 key).
{ destruct Safe as[Sep|NewKey].
- assert(Look:Yet z bs tx key).
{ destruct Sep as[Small|Hi];[exact(QWt.transfer_low_key z bs pl rows n bo arr tx log builder msg fence first key(conj Rm Ix)Small)|now left]. }
left;exact(Ygo z bs tx key Ix Look).
- right;exact(Y2g z bs tx msg fence first key NewKey Ix). }
split.
2:{ exact(Ych en z y bs tx(Yej en x z bs tx eq_refl Snap) (YVO input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first D Visit Releases Saved Run Time Sponge Rm key Mode Addr)). }
destruct(Y8H input ctxt initial k lower move en z y bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L key v ws item kb D(fun p u=>YiV5 input ctxt initial k en p u D Root)Map Root Seen Releases Saved(conj Cache Rows)Before After Sponge Work Mode Addr Run Time)as(Cy&Ry).
exact(conj Ry Cy). }
exact(conj(proj1 Out)(fun X V=>proj2 Out X(Oz X V))).
- intros u last rv Seen((Old&Snap) &Ready&Word)Run.
pose proof(Ym2 en u move(Yh guestFn_modify_state_commit) (or_intror(or_intror eq_refl))(proj1 M)Seen)as Bind.
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(Addr:exists key,Ya u(strlit "addr")key/\(Ycv bs key \/YgS u bs tx msg fence first key)).
{ destruct(YId en u sender recipient(proj1 M)Sender Recipient Seen)as[From|To].
- exists sender;split;[exact From|];destruct SenderRange as[K0|K0];[now left|right;exact(YmF en u _ _ _ _ _ _(fun X V=>Word X V)K0)].
- exists recipient;split;[exact To|];destruct RecipientRange as[K0|K0];[now left|right;exact(YmF en u _ _ _ _ _ _(fun X V=>Word X V)K0)]. }
destruct Addr as(key&A&Read).
pose proof Old as(Rows&Placed&Cache).
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|do 3 right;left;reflexivity]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite Bind;[exact Cap|do 4 right;left;reflexivity]).
assert(ReadTx:Ynu tx key \/YgS u bs tx msg fence first key).
{ destruct Read as[Small|Own];[left;exact(Range _ Small)|now right]. }
destruct Ready as(Rm&Ix&Floors&Links).
destruct(YgyI u last bs pl rows n bo arr tx log builder msg fence first rv key(path_mapped _ _ _ _ M Seen)Rm Ix Floors Links Order K Before After J C A ReadTx Run)as(Post&Idx&Order2&Links2&Pass&_&Early).
split.
{ destruct(Yk9 u ws bs item(proj1 Cache)Placed)as(Base&Span).
destruct(YiV4 bs pl rows n bo arr tx log buf address msg fence first lo start u last rv key L ws item kb Map(reached_trans _ _ _ _ _ _ Root Seen)Base Span Gap Order High After(conj Rm(conj Ix(conj Floors Links)))K Rows Cache A Read Run)as(Scommit&Rend&Cend).
split;[|exact(Ych en u last bs tx Snap Scommit)].
refine(conj Rend(conj _ Cend)).
apply(Yhg u last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros p LowP Top;assert(Min:88<=w2n p)by lia;exact(Early p(conj Min Top)). }
exact(conj(conj Post(conj Idx(conj Order2 Links2))) (fun X V=>Pass X(Word X V))).
Qed.
Theorem YiV7 input ctxt initial k ws item L en fin value lower buf address lo kb bs pl rows n bo arr tx log msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let builder:=BuilderKeyBuffer buf in let Step:=@Yut HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item L in let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start move en ->Ya1 start ws ->YpC log L item ->w2n(YE bs)+64<=w2n log ->Step en ->R en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (Ycv bs sender \/YgS en bs tx msg fence first sender) -> (Ycv bs recipient \/YgS en bs tx msg fence first recipient) ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Step fin.
Proof.
intros D start builder Step R Root Work Gap High Initial Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap.
exact(proj1(YiV6 input ctxt initial k ws item L en fin value lower buf address lo kb bs pl rows n bo arr tx log msg fence first sender recipient D Root Work Gap High Initial Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap)).
Qed.
End QEp.
Module QcVd.
Import QcP.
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
Import QBo QiD QzM Qzv QFg QE4 Qdl QbZ Qh0 QfK QeA Qas QT Qag QU Qaw Qan QaF QaW Qah Qa6 QmG QaE QvZ Qcd Qbd QQ Qba Qac Qai Qdf Qaf Qsi QJ QbR Qaj Qll QDe QEp QY QN Qc5 SiteTracker QG Qaz Qbz.
Import QCp.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem YiV8 input ctxt s0 k sys ws item items address lo kb lower en v t bs pl rows n bo arr tx log buf msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in let Step:=@Yut HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in reached QG.entry_call start main sys ->reached main sys move en ->Ya1 start ws ->YpC log items item ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycp bs tx msg fence first en sender ->Ycv bs recipient ->Step en ->Step t/\account_snapshot en t bs tx.
Proof.
intros D start main builder Step Sys Site Work Gap U P Whole Cut Live Journal Sender Recipient SR RR Old.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as Pro.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.Qsi.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q&st&Q&Init&Path).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YyF input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YDq input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(Yyj start st M(Yaa _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply Yk3;lia).
assert(Order:Yaj block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yaf _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite(proj2(Yaf _ _ CK _ _ _ _ C CapStable Path));exact Cap).
exact(YiV6 input ctxt s0 k ws item items en t v lower buf address lo kb block pl rows n bo arr tx j msg fence first sender recipient D Pro Work Gap AfterKey Old Live U P Whole Cut Sponge Sender Recipient(YBn _ _ _ _ _ _ _ SR) (or_introl RR)Order Buf Before BeforeTx Log Cap0).
Qed.
Theorem YiV9 input ctxt initial k address lo kb ws item items s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let main:=Yz in let builder:=BuilderKeyBuffer buf in let Step:=@Yut HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in Ya1 boot ws ->YpC log items item ->reached QG.entry_call boot main s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,s))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YiUu s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items lower(strlit "move_ether").
Proof.
intros D boot main builder Step Work Gap Sys U P Before After M Fetch B Loc Order Floor Time Init Journal.
intros h site args x body ls rt v z Hit Eq At Here Old En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yd0 s h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YgoF input ctxt initial k main s h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower D Sys Hit U P Mh Eq(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Loc Floor Order Time Ih At Here)as(Ix&key&Sender&SR&Recipient&RR& ->).
pose proof(Y8 _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeF _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")YdE opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaf _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate Read].
assert(Fn:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
assert(FromY:Step z/\account_snapshot y z bs tx).
2:{ exact(conj(proj1 FromY)(Ych x y z bs tx(Yej x x y bs tx eq_refl(Yjc x bs tx))(proj2 FromY))). }
exact(YiV8 input ctxt initial k s ws item items address lo kb lower y v z bs pl rows n bo arr tx log buf msg fence first key(ev+n2w 240)%w D Sys(reached_trans _ _ _ _ _ _ Hit Into)Work Gap U P Call Bound(Yd0 x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)Jx eq_refl eq_refl(YgB x y bs tx msg fence first key(Ya0 x y bs tx msg fence first eq_refl)SR)RR(YDS bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After x y eq_refl Old)).
Qed.
End QcVd.
Module Qqv.
Import QpG.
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
Import QiD QcD QzM Qdl QI8 Qas Qb2 QdM Qmj QaF QbJ QbD Qah QaE Qgv Qpf QQ Qbu Qac Qai QJ QbR QcVU QcVW Qll QcVd QDe Qey QN Qau Qc5 Qat QG Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiVA input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner lo:let builder:=BuilderKeyBuffer buf in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YcA bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yt9 s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->Yad s ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Ykl s bs tx msg fence first ev ->Ya1 start ws -> (forall c k,YV item c k ->YU log YP c k) -> (forall q,List.In q inner ->Yau(fun b len=>YcF s ev b len \/YoH ws item b len)q) -> (forall b len,YcF s ev b len ->forall c k,YV item c k ->YU b len c k) ->YiUl s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner Yz s lower.
Proof.
intros builder D start U P Site Fetch Run Time(Floor&Order&Handles)Links Target Journal(rt&sk&rest&ll&bs0&pl0&rows0&n0&bo0&arr0&tx0&lg&tag&old&f&low&a&b& (_&_& (Startup&_&Access&_) &_) &_& (R0&Reads&Fields&Linked) &_)Before After Chain Nest X Hp Buf C Log Work JGap Sep SepCache.
pose proof(proj1(proj1 Handles))as Tables.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct R0 as(_&_&_&_&_&_&_&_&_&_&_&_&Bs0&Ts0&_).
rewrite Bs in Bs0;injection Bs0 as<-.
rewrite Ts in Ts0;injection Ts0 as<-.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(B:Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s).
{ exact(conj Nest(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj Startup(conj Tables(conj Access Links)))Handles))). }
assert(Init:Ybu s bs pl rows n bo arr tx log builder msg fence first)by exact(conj Tables(conj Reads(conj Fields Linked))).
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(rewrite Run;exact Time).
assert(Gap:YpC log inner item).
{ intros b0 len c size[(-> & ->)|(q&I&Seg)]Cell.
- exact(JGap c size Cell).
- pose proof(Sep q I c size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
assert(SepRows:forall q,List.In q inner ->Yau(YcF s ev)q).
{ intros q I d sz c size A;exact(Sep q I d sz c size(or_introl A)). }
refine(YiUv s bs pl rows n bo arr tx log buf address msg fence first lo kb ws item inner input ctxt s0 k root stack ev rec tail l a b lower D Site U P Floor Before After Work Ms B Target Order _ _ _).
- exact(YiV9 input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Work Gap Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal).
- exact(YiUy input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Log SepRows SepCache Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal).
- exact(YiUw input ctxt s0 k address lo kb ws item inner s root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Log SepRows SepCache Site U P Before After Ms Fetch B Target Order Floor Cut Init Journal).
Qed.
Theorem YiVB input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner:let builder:=BuilderKeyBuffer buf in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YcA bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yt9 s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->Yad s ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Ykl s bs tx msg fence first ev ->Ya1 start ws -> (forall c k,YV item c k ->YU log YP c k) -> (forall q,List.In q inner ->Yau(fun b len=>YcF s ev b len \/YoH ws item b len)q) -> (forall b len,YcF s ev b len ->forall c k,YV item c k ->YU b len c k) ->YiUl s bs pl rows n bo arr tx log buf address msg fence first(w2n tx)kb ws item inner Yz s lower.
Proof.
exact(YiVA input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner(w2n tx)).
Qed.
End Qqv.
Module QcVe.
Import QpG.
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
Import Qlu QVT Qdl QI8 Qas Qb2 QhH QeY QdM QaF QbJ QbD Qah QaE Qgv Qpf QQ Qbu Qac Qai QJ Qd3 Qll QcQF QcVP Qm4 Qk4 QIa QfJ Qux Qfb Qey QN Qat QG Qae Qqv QtB Q8r.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiVC input ctxt s0 k(s t:S)ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let frames:=(ev,rec)::tail in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YcA bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Yt9 s ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->Yad s ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Ykl s bs tx msg fence first ev ->Yu7 s ->YtB s msg ->Ytn s bs tx msg fence first ->Yfz s t bs tx msg fence first ->Yf9 bs pl rows n bo arr tx log buf msg fence first s frames ->rj_inv s ev rec tail l bs tx msg fence first t/\ Yf9 bs pl rows n bo arr tx log buf msg fence first t frames/\Yq8 s t.
Proof.
intros D start builder frames U P Site Fetch Run Time Layout Links Target J Fields Before After Chain Nest X Ptr Buffer C Log Order Stack Owner Move Head.
destruct(YiIC input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log builder msg fence first root stack tail l hp D U P Site Fetch Run Time Layout Links Target J Fields Before After Chain Nest X Ptr Buffer C Log Order)as(H&R).
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&Low&Al&B&Key&Hb).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Head)Key)as(_&ws&old&_&Work&_&_&_&Cache&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
split;[exact R|].
refine(YiUm s t ev rec tail l root stack bs pl rows n bo arr tx log buf msg fence first hp ws kb Chain Nest X Ptr Stack Owner Order Move H R _ _).
- refine(YBw s bs pl rows n bo arr tx log buf msg fence first frames ws old kb Head _ C ltac:(lia)Cache).
destruct Owner as(owns&Rt&Full).
exists owns;split;[exact Rt|].
intros p r I b len Item;exact(conj(Full ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)).
- intros item address inner Place Rows Sep High.
assert(Writers:YiUl s bs pl rows n bo arr tx log buf address msg fence first(w2n tx)kb ws item inner Yz s lower).
{ refine(YiVB input ctxt s0 k s t ev rec lower bs pl rows n bo arr tx log buf msg fence first root stack tail l hp ws kb item address inner D U P Site Fetch Run Time Layout Links Target J Fields Before After Chain Nest X Ptr Buffer C Log Work _ _ _).
- exact(proj1(proj2 Head)ws item(proj1(proj2 Place))).
- intros q I d size b len[A|A]Seg.
+apply(Sep q I d size b len);[left;exists ev,rec;split;[now left|exact A]|exact Seg].
+exact(Sep q I d size b len(or_intror A)Seg).
- intros b len A;apply(High b len);exists ev,rec;split;[now left|exact A]. }
destruct(tracked_return s bs pl rows n bo arr tx log buf address msg fence first(w2n tx)kb ws item inner Before After Yz s t lower ev rec Ms(proj1(proj1 X)) (reached_root _ _)Fetch Fr Gap(YcS s ev rec(proj1 X))ltac:(rewrite Run;exact Time) (conj Rows Place)Writers Run)as((Nxt&Post) &_).
exact(conj Post Nxt).
Qed.
End QcVe.
Module QcVf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import QbWz QbJ QaG Qj7 Qpd Qbu QwM Qhb QBh Qab QcS4 Qm4 QfI QfJ Qux Qfb QN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
    Theorem YiVD(start s t y:S)lower ev rec tail root stack bs pl rows n bo arr tx log buf msg fence first ws kb:Yj y=Yj t ->YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YvQ s ev rec tail ->Yu7 s -> (qbb s ev rec t \/YYz start s s t ev rec tail lower) -> (forall x,YeP s ev x ->scratchStart<=w2n x ->memory t x=memory s x) -> (~YF t ev ->~YJ3 t) ->Yjw t bs pl rows n bo arr tx log buf msg fence first ws kb(YnF s((ev,rec)::tail)) ->Yim bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros End Chain Nest Pack Order Route Cells Fresh Bundle.
pose proof(proj2(YiM0 start s t lower ev rec tail root stack _ Chain Nest Pack Order(YiNh s ev rec tail Chain)Route Cells Fresh))as Back.
intros e r rest(E&R&Ch).
assert(Ct:YaC t e r rest).
{ rewrite(f_equal(@globals 64 _)End:globals y=globals t)in E,R.
exact(conj E(conj R(Yhj y t e r _(eq_sym(f_equal(@memory 64 _)End))Ch))). }
apply(Yf0 bs pl rows n bo arr tx log buf msg fence first t y _ End).
exact(YiPV t bs pl rows n bo arr tx log buf msg fence first _ ws kb _ Bundle(Back e r rest Ct)).
Qed.
End QcVf.
Module QcVg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdN QeJ QbZ QcE Qas QhH QdM QaF Qcm FrameIterationWork Qa3 QbS Qam QbJ QbD Qah Qj7 Qpd Qbp QaP QQ Qbu QkJ Qac Qhb Qay Qb4 QJ Qab Qd3 QcRD QcRC QcS3 QcVf Q5b Qm4 Qk4 QcRq QcRp QcS2 QfI QfJ Qux Qfb Qey QN QG Qao Qar.
Import QiM Q8r.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition YiVE(a u:S)bs pl rows n bo arr tx log buf msg fence first:=exists ws kb X,Yjw a bs pl rows n bo arr tx log buf msg fence first ws kb X/\ forall tag,YcU tag a bs pl rows n bo arr tx log buf msg fence first ws kb X ->YcU tag u bs pl rows n bo arr tx log buf msg fence first ws kb X.
Theorem YiVF input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live Aux:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YiLy start head lower ->YiLw start head lower bs tx msg fence first Live ->YiLf start head lower bs tx msg fence first Live Aux ->YiLd start head lower bs tx msg fence first Live Aux ->forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->Live x ->Aux x ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->YsA start bs pl rows n bo arr tx log buf msg fence first x ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) -> ~YbS(dec_clock x)y j ->y=Yku(dec_clock x)u pc -> ~Ye6 a op ->List.In(w2n op)Yf2 ->List.In(w2n op)Ypd ->YZ a ->w2n bs<=w2n log -> (forall root stack ev rec tail l ws kb,YaC x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yad x ev ->Ycx a bs tx msg fence first((ev,rec)::tail) -> (qbb a ev rec u \/YYz start a a u ev rec tail lower) ->Y3w a u ev rec tail ->FLOOKUP(globals a)(strlit "evm_key_buf")=Some(ValWord kb) ->forall stamp,YcU stamp a bs pl rows n bo arr tx log buf msg fence first ws kb(YnF a((ev,rec)::tail)) ->YcU stamp u bs pl rows n bo arr tx log buf msg fence first ws kb(YnF a((ev,rec)::tail))) ->Yim bs pl rows n bo arr tx log buf msg fence first y/\Yq8 x y/\ YiVE a u bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros D start Launch Quiet Paid Create x y j Past On Run Next Time Lx Evidence Bank W(Full&Floor&Own&Order&Store)pc u op a Pc Site Fetch Call NC EndFull No I Byte Arena Before Action.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(proj1(Ygt start x bs tx msg fence first Full Floor Own))as Res.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Buf&_).
pose proof(proj1 Exec)as(E&Cur&_).
assert(C:YaC x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail C)as((l&X) &_).
assert(Xa:xinv ev rec tail l a)by exact(YfR x a root stack ev rec tail l Nest eq_refl eq_refl X).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Ca:YaC a ev rec tail)by exact(conj E(conj Cur(Yhj x a ev rec _ eq_refl Spill))).
assert(Chain:Ycx a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail C)as(owns&Rt&Ch).
exists owns;exact(conj(Ya0 x a bs tx msg fence first eq_refl owns Rt)Ch). }
assert(Handlers:YiKS(w2n op)Yz a a ev rec tail).
{
destruct((N.eqb(w2n op)244||N.eqb(w2n op)250)%bool)eqn:Kind.
- apply Bool.orb_true_iff in Kind;rewrite !N.eqb_eq in Kind.
exact(Quiet x y j Past On Run Next Time Lx Bank W pc u op Pc Site Fetch Call NC EndFull No I Kind Arena ev rec tail root stack l Xa Nest Buf Chain).
- destruct((N.eqb(w2n op)241||N.eqb(w2n op)242)%bool)eqn:Value.
2:{ apply Bool.orb_false_iff in Kind,Value;rewrite !N.eqb_neq in Kind,Value.
assert(Cr:w2n op=240 \/w2n op=245).
{ cbn[Ypd List.In]in Byte.
destruct Byte as[H0|[H0|[H0|[H0|[H0|[H0|[]]]]]]];lia. }
exact(Create x y j Past On Run Next Time Lx Evidence Bank W pc u op Pc Site Fetch Call NC EndFull No I Cr Arena ev rec tail root stack l C Xa Nest Buf Chain). }
apply Bool.orb_true_iff in Value;rewrite !N.eqb_eq in Value.
exact(Paid x y j Past On Run Next Time Lx Evidence Bank W pc u op Pc Site Fetch Call NC EndFull No I Value Arena ev rec tail root stack l C Xa Nest Buf Chain). }
destruct(YiKU(w2n op)Yz a a u ev rec tail l bs tx msg fence first Ca Xa(YDa x a bs tx msg fence first eq_refl Own)Byte(reached_root _ _)Fetch(path_mapped _ _ _ _ M Site)Fr Gap Handlers Call)as(Sites&Cells).
destruct(Launch x y j Past On Run Next Time Bank W pc u op Pc Site Fetch Call NC EndFull No I Byte Arena ev rec tail root stack C Exec Nest Buf)as(By&Route).
pose proof(YiKR start a u ev rec tail lower(YI _ _ _ _ Call(path_mapped _ _ _ _ M Site))Route)as Fresh.
destruct(Yhm input ctxt s0 k a D Site)as(block&kb&Low&Al&B&Key&Hb).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x a _ eq_refl(Store ev rec tail C))as Entry.
destruct(Yje input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Entry)Key)as(_&ws&old&_&_&_&_&_&Cache&_).
assert(End:Yj y=Yj u)by(rewrite EndFull;reflexivity).
enough(Init:Yjw a bs pl rows n bo arr tx log buf msg fence first ws kb(YnF a((ev,rec)::tail))).
{ destruct(YiQw bs pl rows n bo arr tx log buf msg fence first ws kb(YnF a((ev,rec)::tail))a u Init(Action root stack ev rec tail l ws kb C Nest Xa Buf Chain Route(conj Sites Cells)Key))as(Post&Motion).
refine(conj _(conj(YiQt x a u y eq_refl End Motion)_)).
2:{ exists ws,kb,(YnF a((ev,rec)::tail)).
exact(conj Init(Action root stack ev rec tail l ws kb C Nest Xa Buf Chain Route(conj Sites Cells)Key)). }
exact(YiVD start a u y lower ev rec tail root stack bs pl rows n bo arr tx log buf msg fence first ws kb End Ca Nest(proj1(proj2 Xa)) (YEJ x a eq_refl Order)Route Cells Fresh Post). }
refine(YBw a bs pl rows n bo arr tx log buf msg fence first _ ws old kb Entry _ Chain Before Cache).
destruct(YDa x a bs tx msg fence first eq_refl Own)as(owns&Rt&All).
exists owns;split;[exact Rt|].
intros p r J b len Item;exact(conj(All ev rec tail Ca p r J b len Item) (YzZ x a msg eq_refl Floor ev rec tail Ca p r J b len Item)).
Qed.
End QcVg.
Module QcVh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbx5 Q3c QbgS QcA QzG QT QdM QaF Qbl Qft Qbo QaM QbF Qbu Qbc QcOJ Qai QJ Qab Qaj Q4P QcRE QCG Qmi QY QN Qau QG Qlk Qar.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Lemma YiVG input ctxt s0 k lower(a u:S)op ev rec root stack tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->(op=241 \/op=242) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a -> (forall e pre,reached Yz a(Yh(Yax op))e ->Yj e=Yj a ->evaluate(before_mark Yb8(Yh(Yax op)),e)=(None,pre) ->Yjb pre ev) -> (forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->QcOJ.paid_ready h(Yax op)) -> (forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->forall pre rr,evaluate(before_mark Yb8(Yh(Yax op)),h)=(rr,pre) ->YaX rr ->YOc a pre ev) -> (forall h y r,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->evaluate((Yh(Yax op)),h)=(r,y) -> (exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->forall p z,List.In(p,z)((ev,rec)::tail) ->forall b len,YeY a p b len ->forall x,YD b len x ->memory y x=memory a x) ->YiKV op a ev rec tail.
Proof.
intros D start U P Site Run Low Op Nest X(hp&fp&sp& (Hp&_) &_&Hi&_)Room Ready Prefix Heap h y r At Eq Eval Flow.
assert(Kind:Yax op=guestFn_op_callcode \/Yax op=guestFn_op_call)by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Eval)as Le.
assert(Rows:forall target v en,caller_path Yb8 target v(Yh(Yax op))h ->reached(Yh(Yax op))h Ybn en ->Yx en=Yx v ->YFe v en ->YBm en).
{ intros target v en Path Hit Same Addr.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
exact(Y3o _ _ h pre v en Exec Hit Data(eq_trans Same(eq_sym Data))Addr(Ready h At Eq pre v target Exec Path Data)). }
destruct(YhGA input ctxt s0 k lower a h y(Yax op)r ev rec root stack tail l hp ev ev ev ev ev ev ev ev ev ev ev ev ev 0 D U P(reached_trans _ _ _ _ _ _ Site At)(N.le_trans _ _ _ Low Le) (proj1(or_comm _ _)Kind)Nest X Hp Hi(fun pre rr E L=>YiKX a pre ev(Prefix h At Eq pre rr E L))Rows(fun pre E=>Room h pre At Eq E)Eval Flow)as((Place&_) &Frozen&_).
exact(conj(conj(Heap h y r At Eq Eval Flow)Place)Frozen).
Qed.
End QcVh.
Module QcVi.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QuM Qdl Qbwu QKv QzG Qb2 QT Qli Qb1 QaF Qap QaG Qft QbD QV1 QCM Qpf Qql QQ Qac QUq QcOG QcMU QcOI QcMW QYI QcOH QSU Qai QJ Qab Qaj QCG QY QaJ QN QG QdU Qg7 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiVH input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first pre:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->Yad a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->evaluate(YeM op,e)=(None,pre) ->Yjb pre ev.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Exec.
assert(Data:Yx e=Yx a)by exact(f_equal(@Yx HostMemory.HostMemory)Fe).
pose proof(YeG a e ev rec Data Ex)as Se.
pose proof(Yem a e ev Data Pb)as Be.
assert(Ae:YZ e)by(unfold YZ,YaH in*;rewrite(f_equal snd Data:globals e=globals a);exact Arena).
assert(Ie:rjbL e ev rec e)by exact(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)).
pose proof(evaluate_decls_functions _ guestAst s0 D)as Cs.
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as Root.
assert(Kind:exists bnd,(Yax op=guestFn_op_call/\bnd=YEm) \/ (Yax op=guestFn_op_callcode/\bnd=cc_bnd)).
{ destruct Op as[->| ->];[exists YEm;left|exists cc_bnd;right];split;reflexivity. }
destruct Kind as(bnd&Kind).
refine(proj2(YiCl e pre ev rec _ bnd Kind Me Fr Gap _ Ie Exec)).
intros site f args B Wm Here.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ intros x p ls rt r z At(Ix&Fits)Enter Run Fl.
destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Root At Here)as(site' &Root' &Here').
pose proof(path_mapped _ _ _ _ Me At)as Mx.
split;[exact(YHO start x z e site' ev rec args p ls rt r Cs Root' Here' Mx Fr Gap Ix Enter Run Fl)|].
exact(YhFu start x z site' ev rec args p ls rt r Cs Root' Here' Mx Fr Gap(proj1(proj1 Ix))(proj1(proj2 Ix))(proj2(proj2 Ix))Enter Run Fl Fits). }
pose proof(YTd input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YiCi input ctxt s0 k lower a u e e ev rec Yb8 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>Yi7U input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site z args p ls rt R Here En)). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(YiCk input ctxt s0 k lower a u e e ev rec Yb8 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Yi8f input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args z D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in Yi6H op e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts) (ltac:(destruct(proj2 Facts)as(Keep&Reg);exact(YLy op a e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep) (fun pm addr Ptr Field Key=>Ymd bs tx msg fence first a z addr Reg Key)))) |right No=>Yi6F _(Yi7i input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)). }
destruct Wm as[Wm|[Ga|Al]].
- exact(YiCf input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
- contradiction.
- subst f;destruct Op as[->| ->].
+exact(YiCe input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
+destruct Kind as[(Bad&_)|(_& ->)];[discriminate Bad|discriminate B].
Qed.
End QcVi.
Module Q0B.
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
Import Qjr Qbf Qc2M Qc2T Qc2G QGR QHf QT QU Qan Qah Qf8 QQ Qac Qai QJ QN QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiVI sel input ctxt s0 k(en z:S)ret lower bs pl rows n bo arr tx log builder msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->Yd5 en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->(w2n Yy<=w2n target/\w2n target+20<=dimword 64) ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->Ymb en z bs tx msg fence first sel.
Proof.
intros D start Visit U P Time Sponge Ix Addr Mode Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Visit)as M.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached QG.entry_call start(Yh guestFn_get_account_optional)x)by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(evaluate_clock _ _ _ _ Rest)as Ck;change(clock last<=clock y)in Ck.
pose proof(YiX en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
destruct(Ygo x bs tx target(proj2(proj2 I))(or_introl Mode))as(Kp&Kb).
pose proof(proj2(YhPB sel input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first D At U P B(N.le_trans _ _ _ Time Ck)Sponge target(or_introl(conj Kp Kb))eq_refl(proj1 I)))as Keep.
pose proof(YI _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdJ _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
refine(Y8j en last _ _ _ _ _ _ sel _ _);[reflexivity|].
refine(YiS en y last _ _ _ _ _ sel(YiS en x y _ _ _ _ _ sel(Ypf en x _ _ _ _ _ sel eq_refl)Keep) (YhOv y last _ _ _ _ _ sel(refund_memory y last _))).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _)));intros;exact(f_equal(fun mem=>mem _) (f_equal fst Data:memory last=memory u)).
Qed.
End Q0B.
Module QZX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QuM Qc2K QbOl QGR Qdl QKv QzG Qb2 QZ QT QU QoG Qb1 Qan QaF Qap QaG Qft QbD Qf8 QaV Qpf Qsl QDV QQ Qac QUq QYI QSU Qai Qaq QJ Qab QcPe QcOu Qnu QY QaJ QN QG Qak Qg7 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiVJ sel input ctxt s0 k lower(x z:S)bs pl rows n bo arr tx log builder msg fence first args p ls rt r key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->mapped x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->w2n YG<=w2n bs ->Yd5 x bs pl rows n bo arr tx log builder msg fence first -> (YiEP x bs tx key \/Yet x bs tx key) ->Ya(set_locals ls(dec_clock x))(strlit "addr")key ->Ymb x z bs tx msg fence first sel.
Proof.
intros D start U P Rp Lz Mx Enter Run Fl Floor Ix Query Arg.
destruct Enter as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(YiX x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
refine(YiS x en z _ _ _ _ _ sel(Ypf x en _ _ _ _ _ sel eq_refl)_).
destruct Query as[Query|K].
2:{ destruct(Ygo en bs tx key(proj2(proj2 Ien)) (YC6 x en _ _ _ K eq_refl eq_refl eq_refl))as(Tx&Bl).
exact(YhP1 sel input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first D Rp U P Run Lz(proj1 Ien)Floor key Tx Bl Arg). }
assert(Q:YiEP en bs tx key).
{ destruct Query as[Low|(Tx&Bl)];[now left|right].
exact(conj(YoZ x en _ _ _ _ eq_refl Tx)(YoZ x en _ _ _ _ eq_refl Bl)). }
exact(YiGO sel input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first D Rp U P Run Lz Floor key Q Arg Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(Yip(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.
Lemma YiVK sel input ctxt s0 k lower op(h x z:S)ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start p(set_locals ls(dec_clock x)) ->lower<=clock z ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->w2n YG<=w2n bs -> (op=241 \/op=242) ->mapped h ->YH ev ->YF h ev ->reached(YeM op)h site x ->sender_site site=true ->YJ site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->Yd5 x bs pl rows n bo arr tx log builder msg fence first -> (exists pm addr,Yl h ev 112=panSem.Word pm/\ Yfyv ev(pm+n2w 32)%w/\ Yl h pm 32=panSem.Word addr/\ (op=241 ->Yl x pm 32=panSem.Word addr) /\ Ycp bs tx msg fence first x addr) ->Ymb x z bs tx msg fence first sel.
Proof.
intros D start U P Rp Lz Run Fl Floor Op M Fr Ev At Site Here Entry Ix Sender.
destruct(Yi6G op h x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op M Fr Ev At Site Here Entry Ix Sender)as(addr&Key&Arg).
exact(YiVJ sel input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r addr D U P Rp Lz(path_mapped _ _ _ _ M At)Entry Run Fl Floor Ix(or_introl(YwL bs tx msg fence first x addr Key(proj2(proj2 Ix))))Arg).
Qed.
Lemma YiVL sel input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->Yad a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->sender_site site=true ->YJ site(strlit "get_account")args ->forall x p ls rt r z,reached(YeM op)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Ymb x z bs tx msg fence first sel.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl.
pose proof(YTd input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Yi8f input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix&Keep&Reg).
destruct(Ysk a u e x z Yb8 _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz&Rp).
refine(YiVK sel input ctxt s0 k lower op e x z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt r D U P(reached_trans _ _ _ _ _ _ Site Rp)Lz Run Fl(proj1 Lay)Op Me Fr _ At Yes Here En Ix _).
- unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)).
- exact(YLy op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep)(fun pm addr Ptr Field Key=>Ymd bs tx msg fence first a x addr Reg Key)).
Qed.
End QZX.
Module QcVj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QuM QGR QKv QzG Qb2 QT Qqq QU QIF Qb1 QaF Qap QzY Qft QaV Qpf Qsl QQ Qac QcMV QOk Qai Qaq QJ Qab Qaj QZX QY QN QG Qak QIk Qg7 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiVM sel input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->let P:=fun v=>Ygs v ev rec ev bs pl rows n bo arr tx log builder msg fence first in YsM(YeM op)e P ->YJ site(strlit "get_account")args ->sender_site site=false ->forall v b l ty,reached(YeM op)e site v ->QJ.entry_call v(strlit "get_account")args b l ty ->forall res fin,evaluate(b,set_locals l(dec_clock v))=(res,fin) ->Yah res ->Ymb v fin bs tx msg fence first sel.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here0 No v b l ty Rv Entry.
subst f0.
intros res fin Run Fl.
destruct(Ysk a u e v fin Yb8 _ site _ args b l ty res lower Rd DRun Low Rv Here0 Entry Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M Rv)as Mv.
assert(Mk:Yi7V site=true).
{ unfold Yi7V;rewrite No;destruct site;cbn[YJ]in Here0;try contradiction;destruct Here0 as[->_];reflexivity. }
destruct(Yi7g _ _ _ _(proj1 M)(getter_roots op Op)Rv Mk)as(q0&x&av&ls&rt&At&Here&Enter& ->).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fc:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fc Look)as Eq;subst site.
assert(J:Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Run)as C.
change(clock(set_locals l(dec_clock(set_locals ls(dec_clock x)))))with(clock x-1-1)in C;lia. }
destruct(YT8 input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first q0(strlit "ext_code_of")av(Yh guestFn_ext_code_of)ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx(or_introl eq_refl)Here Enter)as(key&_&_&Ien&Addr&Target).
set(en:=set_locals ls(dec_clock x))in*.
refine(YiVJ sel input ctxt s0 k lower en fin bs pl rows n bo arr tx log builder msg fence first args b l ty res key D U Saved(reached_trans _ _ _ _ _ _ Site Rp)Lz Mv Entry Run Fl Floor Ien(or_intror Target)_).
destruct Here0 as(_& <-).
destruct Entry as(vals&Av&L&_).
change(extra.OPT_MMAP(eval en)[Var Local(strlit "addr")]=Some vals)in Av.
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mv),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _;reflexivity|discriminate L].
Qed.
End QcVj.
Module QcVk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QVs QuM QGR Qdl QKv QzG Qb2 QT Qqq Qli QoG QIF Qb1 QaF Qaa Qap Qcf QzY Qft QbD QaV QrE Qpf Qsl QQ QbF QjM Qac QYH QUq Qai Qaf Qaq QJ Qab Qaj Q0B QcVj QZX QY QaJ QN QG Qak QIk Qg7 Qar Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiVN sel input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yax 241=f0 ->mapped e ->Yj e=Yj(Ya2 a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->let P:=fun v=>Ygs v ev rec ev bs pl rows n bo arr tx log builder msg fence first in YsM(YeM 241)e P ->YJ site(strlit "is_account_alive")args ->forall x p ls rt res fin,reached(YeM 241)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->Yah res ->Ymb x fin bs tx msg fence first sel.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Enter Run Fl.
destruct(Ysk a u e x fin Yb8 _ site _ args p ls rt res lower Rd DRun Low At Here Enter Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
assert(J:Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yi7l input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YYm D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi7m _ paid_alive_path _ _ _(YN _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(Yfg z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as Ien.
pose proof(YYU 241 e ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter)as Arg.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct res as[[| | | |rv|tag ex|evt]|];try contradiction.
- assert(Range:w2n Yy<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
exact(YiS x inner fin _ _ _ _ _ sel(Ypf x inner _ _ _ _ _ sel eq_refl) (YiVI sel input ctxt s0 k inner fin rv lower bs pl rows n bo arr tx log builder msg fence first _ D(reached_trans _ _ _ _ _ _ Site Rp)U Saved Lz Floor Ien Arg Range Run)).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YpA(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.
Lemma YiVO sel input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->Yad a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->forall site f args,(Ydz Yh4 f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->f<>strlit "calculate_delegation_cost" ->f<>strlit "ext_code_of" ->YJ site f args ->forall x p ls rt r z,reached(YeM op)e site x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Ymb x z bs tx msg fence first sel.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ site f args Kind Ne Nw Np Nx Here.
pose proof(YTd input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct Kind as[W|[->|[-> ->]]].
- destruct(YJb f W Ne Nw);contradiction.
- intros x p ls rt r z At En Run Fl.
destruct(sender_site site)eqn:Yes.
+exact(YiVL sel input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl).
+exact(YiVM sel input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here Yes x p ls rt At En r z Run Fl).
- exact(YiVN sel input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.
End QcVk.
Module QcVl.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import QuM QGR QzG Qb2 QT Qqq Qli QIF Qb1 QaF Qap Qcf QzY Qbl Qft QaV Qpf Qql QQ QbF QjM QOk Qai Qaq QJ Qab Qaj QcRx QY QN QG QIk Qg7 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma YiVP sel input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->let P:=fun v=>Ygs v ev rec ev bs pl rows n bo arr tx log builder msg fence first in YsM(YeM op)e P ->Ydz Yh4 f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YJ site f args ->forall x p ls rt r z,reached(before_mark Yb8(Yh f0))e site x ->rjbL x ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Ymb x z bs tx msg fence first sel.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YJb f W Ne Nw)as Kind.
intros x0 p0 ls0 rt0 r0 z0 At0 I0 Ent0 Body0 Fl0.
refine(YiLp sel input ctxt s0 k lower a u e x0 ev rec Yb8 _ site f args bs pl rows n bo arr tx log builder msg fence first D U Saved Site Rd DRun Low Fe Gap Here Kind _ x0 p0 ls0 rt0 r0 z0 At0 I0 Ent0 Body0 Fl0).
intros x p ls rt At Enter.
assert(J:Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
refine(YT8 input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QcVl.
Module QcVm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdV QuM QbdU Qc2N QGR QbdR QSf QbSV Qb2 QT Qqq Q0X QIF Qb1 QaF Qap QzY Qft QaV Qsl QQ QGG QbSU Qac QcMT QbG1 Qaq QJ Qab QcRy QY QaJ QN QCO Qak QIk QbST Qg7 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Theorem YiVQ sel(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first: (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(Ya2 s(n2w op)) ->YH ev ->YaE s ev rec ->YZ s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->let P:=fun u=>Ygs u ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->YsM(YeM op)e P ->forall site x args p ls rt,reached(YeM op)e site x ->YJ site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->forall r t,evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yah r ->Ymb x t bs tx msg fence first sel.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P J Cb site x args p ls rt At Here Enter r t Body Flow.
subst f0.
pose proof(YgAm s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YgS9 op Op)as(Cut&Only&Scan&_).
destruct(YgAP wcall wcx(YhS op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fe Fe(or_introl eq_refl)_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(YgAM _ _ _ Here eq_refl))as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz Scan).
assert(Code:YsM(YNS op)z P).
{ intros q v av l sh R;exact(Cb q v av l sh(reached_trans _ _ _ _ _ _ Rz R)). }
pose proof(Yi7O op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi7Q op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz wcall wcx wcall_closed(paid_warm_check op Op)site x Rs(YgAM _ _ _ Here eq_refl))as(Px&Kx).
assert(Word:YGQ(set_locals ls(dec_clock x))ev).
{ destruct(wmark(YhS op)site)eqn:Mk.
- apply YgAJ in Mk;subst site;destruct Here as(_& <-).
apply(YgS1 x ev ls Fe(proj1 Px));exact(YdFF x _ _ p ls rt(path_mapped _ _ _ _ Mz Rs)Kx Enter).
- destruct(YgSB op e x site args Op M At Here Mk)as(-> & ->).
destruct(Ygaw price_site price_leaf Y6a price_leaf_closed _ _(proj1(YgbB op Op))e x delegated_warm(proj1 M)At eq_refl)as(mid&Price&Tail).
destruct(YgbH op e mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Price eq_refl)as((Pm&_) &_).
destruct(YiLs(paid_tail op)_ e mid x(YhS op)ev rec ev bs pl rows n bo arr tx log builder msg fence first(proj1(proj2(YgbB op Op)))ltac:(destruct Op as[->| ->];intro Bad;discriminate Bad)M Fe Fe(or_introl eq_refl)Cb Price Pm Tail)as(key&Word&Rel).
exists key;split;[|exact Rel];exact(YdFF x _ key p ls rt(path_mapped _ _ _ _ Mz Rs)Word Enter). }
destruct Word as(addr&Addr&Rel).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- set(en:=set_locals ls(dec_clock x))in*.
exact(YiS x en t _ _ _ _ _ sel(Ypf x en _ _ _ _ _ sel eq_refl) (YhP4 sel en t ev rec addr rv bs pl rows n bo arr tx log builder msg fence first Fe Mx(Ype x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)Rel Addr Body)).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Y2F(set_locals ls(dec_clock x))t ex(proj1 Mx)Body).
Qed.
End QcVm.
Module QcVn.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlu QVs QCm QuM QbYy Qc2J Qc2G QbcG QGR Qdl QHf QL7 QzG Qb2 QT Qli Qav Qb1 QaF Qap Qcf QzY Qft QbD Qfp Qbo Qpf Qql QQ QjM Qac QUq QXF Qai Qaq QJ Qab Qaj QcVk QcVl QcVm QcPD QcRI QY QaJ QN QG QdU QIk Qg7 Qar Qa7.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiVR sel input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->Yad a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->forall pre r,evaluate(YeM op,e)=(r,pre) ->YaX r ->Ymb a pre bs tx msg fence first sel.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ pre r Run Flow.
pose proof(YTd input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
pose proof(evaluate_decls_functions _ guestAst s0 D)as CodeStart.
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as SiteE.
assert(Eq:Yj e=Yj a)by exact Fe.
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
set(Layout:=fun y=>Ymb a y bs tx msg fence first sel).
assert(MG:Yx e=Yx a)by exact(f_equal(@Yx HostMemory.HostMemory)Eq).
assert(Ah:YZ e).
{ unfold YZ,YaH in*;rewrite(f_equal snd MG:globals e=globals a);exact Arena. }
assert(Empty:forall y:S,Qlu.Yfz a y ev ev ev ev ev).
{ intros y owns(_&_&_&_&_&_&_&Bad&_);lia. }
destruct(YkK a ev rec 112 Fr Gap Ex eq_refl)as(K&Hand&Unt&Lev&Cell).
set(q:=(ev+n2w 112)%w)in*.
assert(Cls:Ye0 ev rec q).
{ refine(conj K(conj Unt(conj Lev _)));unfold q;split;intro EqAddr;apply Qa7.YdI in EqAddr;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Shift:forall x z,Ypn x z ev ->Layout x ->Layout z).
{ intros x z D0 Lx;exact(YiS a x z _ _ _ _ _ sel Lx(YhOv x z _ _ _ _ _ sel(refund_memory x z(proj1 D0)))). }
refine(proj2(proj1(YgRI a ev ev ev ev ev ev rec q Fr Gap Cls Hand Layout Shift e pre _ r Kind Me _ _ Run Flow))).
- intros site name args W Here x p ls rt out z At(((_&Watch) &Lx) &B&A)Enter Eval Good.
assert(Keep:YSg a ev rec q z/\Layout z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ SiteE At Here)as(site' &Root&H).
pose proof(path_mapped _ _ _ _ Me At)as Mx.
split;[exact(YiKf start x z a site' ev rec args p ls rt out q CodeStart Root H Mx Fr Gap Cls(conj Watch(conj B A))Enter Eval Good)|].
exact(YiS a x z _ _ _ _ _ sel Lx(YhP0 sel start x z ev rec site' args p ls rt out bs tx msg fence first CodeStart Root H Mx Fr Gap(proj1 Watch)B A Enter Eval Good)).
- assert(Wm:Ydz Yh4 name=true \/name=strlit "get_account" \/op=241/\name=strlit "is_account_alive").
{ destruct W as[W|[W|Al]];[now left|right;now left|right;right].
split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(YaR _ _ alive_closed _ _ _ _(proj1 Me)cc_no_alive At)as No.
subst name;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate No. }
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Watch)(fun _ _=>eq_refl))(conj B A)).
split.
+destruct(YiEz x ev 112 input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site name args D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here(or_introl(conj eq_refl eq_refl))x p ls rt out z At(conj Ix eq_refl)Enter Eval Good)as(((Sz&_) &Bz&Az) &Slot).
destruct(YkK z ev rec 112 Fr Gap Sz eq_refl)as(_&_&_&_&_&Apart&_).
exact(conj(conj Sz(conj Apart(eq_trans Slot(proj2(proj2 Watch)))))(conj Bz Az)).
+refine(YiS a x z _ _ _ _ _ sel Lx _).
destruct(classic(name=strlit "warm_address"))as[->|Nw].
*destruct Lay as(_&_&Ix0&Handles).
refine(YiVQ sel a e _ op ev rec bs pl rows n bo arr tx log builder msg fence first Op eq_refl Me Fe Fr Ex Arena RM Links W1 W2 _ Cb site x args p ls rt At Here Enter out z Eval Good).
exact(YnQ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Fe)(f_equal memaddrs Fe)(f_equal be Fe) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ix0)Links W1 W2) (conj Ix0 Handles))).
*destruct Wm as[Wr|Other].
-- exact(YiVP sel input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site name args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wr Ne Nw Here x p ls rt out z At Ix Enter Eval Good).
-- refine(YiVO sel input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ site name args(or_intror Other)Ne Nw _ _ Here x p ls rt out z At Enter Eval Good);destruct Other as[->|[_ ->]];intro Bad;discriminate Bad. }
exact(conj(conj(conj(Empty z)(proj1(proj1 Keep)))(proj2 Keep))(proj2(proj1 Keep))).
- exact(conj(conj(conj(Empty e)(cellP_data a e ev rec q _ MG Cell)) (Ypf a e _ _ _ _ _ sel Eq)) (conj(Yem a e ev MG Pb)Ah)).
Qed.
End QcVn.
Module QcVo.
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
Import HostMemory.
Import QuM Q3c QbgS Qdl QzG Qb2 QZ QT Qb1 QaF Qap Qft QbD QaV Qpf Qql QaM QQ Qbc QcOJ Qai QJ Qab Qaj QcVn QcPO QcPD QcOY Qey Qmi QaJ QN Qau QG Qg7 Qar Qad.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YiVS input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first tail t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->Yad a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->paid_ready e(Yax op) ->evaluate(Yh(Yax op),e)=(r,t) ->Yah r -> (forall en mid,reached(Yh(Yax op))e(Yh guestFn_generic_call)en ->rjbL e ev rec en ->YBm en ->evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->forall pre v tgt,evaluate(YeM op,e)=(None,pre) ->caller_path Yb8 tgt v(Yh(Yax op))e ->Yx pre=Yx v ->Yx en=Yx v ->YFe v en ->forall ptr z,List.In(ptr,z)((ev,rec)::tail) ->forall b len,YeY a ptr b len ->forall q,YD b len q ->memory mid q=memory en q) ->forall ptr z,List.In(ptr,z)((ev,rec)::tail) ->forall b len,YeY a ptr b len ->forall q,YD b len q ->memory t q=memory a q.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ(owns&R&Chain)Ready Run Flow Success ptr z InP b len Seg q InQ.
destruct(Chain ptr z InP b len Seg)as(Own&Floor).
pose proof R as(hp&_&_&_&Hp&_&Lim&BT&TF&FM&_&_&_&_&_&_&_&_&_&Bound).
pose proof(proj2(proj2(Bound b len Own)))as Roof.
pose proof InQ as(Lo&Hi).
assert(Loc:YS2 ev q 0).
{ right;rewrite(proj1 WORD_ADD_0);change(w2n Yy)with scratchStart in Lim;lia. }
assert(Mem:memory e=memory a)by exact(f_equal(@memory _ _)Fe).
enough(Keep:Yl t q 0=Yl e q 0).
{ unfold Yl in Keep;rewrite(proj1 WORD_ADD_0),Mem in Keep;exact Keep. }
refine(proj1(YiFi q 0 e t ev rec op r Op Me Fr Gap Loc _ Ready Run Flow _)).
- intros pre rr Pre Good.
split;[exact(proj1(YiF1 input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre rr D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Pre Good))|].
unfold Yl;rewrite(proj1 WORD_ADD_0),Mem.
exact(proj2(YiVR(fun _ _=>True)input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ pre rr Pre Good owns R)b len q Own Logic.I Floor InQ).
- intros en mid Hit Bank Rows Call pre v tgt Pre Path E1 E2 Addr.
unfold Yl;rewrite(proj1 WORD_ADD_0).
exact(Success en mid Hit Bank Rows Call pre v tgt Pre Path E1 E2 Addr ptr z InP b len Seg q InQ).
Qed.
End QcVo.
Module QcVp.
Import Qbk Qac QbF QaG Qlk Qc2c QDQ QbgK Qc5 QcNf QcVo QY Qaj.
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
Import HostMemory.
Import QuM QbgS Qdl QzG Qb2 QT Qb1 QaF Qap Qft QbD QaV Qpf QaM QQ Qbc QcOJ Qai QJ Qab Qaj QcVn QcPO QcPD Qey Qmi QaJ QN Qau QG Qg7 Qar.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YiVT input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first tail t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->Yad a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->sourceBase<=w2n bs -> (forall pre v tgt,evaluate(YeM op,e)=(None,pre) ->caller_path Yb8 tgt v(Yh(Yax op))e ->Yx pre=Yx v ->Ybu pre bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\YgiF e pre ev bs tx msg fence first) ->evaluate(Yh(Yax op),e)=(r,t) ->Yah r ->forall ptr z,List.In(ptr,z)((ev,rec)::tail) ->forall b len,YeY a ptr b len ->forall q,YD b len q ->memory t q=memory a q.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Chain Base Carry Run Flow.
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
assert(Ev:YF e ev)by(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
refine(YiVS input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first tail t r D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Chain _ Run Flow _).
- intros pre v tgt Pre Path Data.
destruct(Carry pre v tgt Pre Path Data)as(Tables&Journal&Key).
exact(Y0B e pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first Kind Me Fr Ev Path Tables Journal Key).
- intros en mid Hit Bank Rows Call pre v tgt Pre Path E1 E2 Addr ptr z InP b len Seg q InQ.
destruct(Carry pre v tgt Pre Path E1)as(Tables&Journal&Key).
pose proof(YTe e pre v en ev _ tgt bs tx msg fence first Kind Me Fr Ev Path E1 Addr Key)as Keys.
pose proof(path_mapped _ _ _ _ Me Hit)as Men.
pose proof(reached_trans _ _ _ _ _ _ Rl Hit)as At.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Root.
pose proof(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ At Body Call))as Time.
pose proof(proj1(generic_publication_packet input ctxt s0 k lower en mid ev rec D Root Men(proj2(proj2 Bank))Fr Gap(proj1(proj1 Bank))(or_intror Rows)U P Time Call)Rows)as Entry.
destruct(evaluate_invariants _ _ _ _ Pre)as(Dp&_&Bp&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Dt&_&Bt&_).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Me)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Hit)).
pose proof(eq_trans E2(eq_sym E1))as Same.
destruct Chain as(owns&R&Ch).
destruct(Ch ptr z InP b len Seg)as(Own&Floor).
pose proof(proj1(YiVR(fun _ _=>True)input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ pre None Pre Logic.I owns R))as Rp.
rewrite(f_equal fst Same:memory en=memory pre).
refine(proj2(YhPT pre bs pl rows n bo arr tx log builder msg fence first(fun _ _=>True)input ctxt s0 k lower en mid D U P Root Same De Be _ Base Tables Journal Keys Entry Dt Bt owns Rp)b len q Own Logic.I Floor InQ).
unfold Ybn;rewrite Call;exact Time.
Qed.
End QcVp.
Module QcVq.
Import QcVp QEI QrH QkC Qan QbF Qc2c QDQ QbgK Qc5 QcNf QcVo QY.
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
Import HostMemory.
Import QuM QbgS Qdl Qb2 QT Qb1 QaF Qap Qft QbD QaV Qpf QaM QQ Qbc QcOJ Qai QJ Qab QcVn QcPO QcPD Qey Qmi QaJ QN Qau QG Qg7 Qar.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YiVU input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first tail t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->Yad a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) -> (forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj(Ya2 a(n2w op)) ->forall pre,evaluate(YeM op,h)=(None,pre) ->lower<=clock pre ->exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,Ybu pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->evaluate(Yh(Yax op),e)=(r,t) ->Yah r ->forall ptr z,List.In(ptr,z)((ev,rec)::tail) ->forall b len,YeY a ptr b len ->forall q,YD b len q ->memory t q=memory a q.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Chain Log Fields Run Flow.
assert(Base:sourceBase<=w2n YG)by(vm_compute;discriminate).
refine(YiVT input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first tail t r D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Chain(N.le_trans _ _ _ Base(proj1 Lay))_ Run Flow).
intros pre v tgt Prefix Path Data.
refine(YiF3 input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix _).
destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rl(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(YAg _ _ _ _ _ Path)as(w&RunW&L).
unfold YeM in Prefix;rewrite Prefix in RunW;injection RunW as<-.
lia.
Qed.
End QcVq.
Module QcVr.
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
Import HostMemory.
Import QuM QbgK Qdl QkC Qb2 QZ QT Qb1 QdM QaF QcNf QaG Qft QbD Qah Qbo Qpf QQ QbF Qbu Qbc Qac QcOJ Qai QJ Qab QcRD QcVh QcVi QcVq QcPO QcPD QrH Q4P QcRE QEI Qey QY QaJ QN Qc5 QG Qg7 Qar.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YiVV input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first tail root stack l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->Yad a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) -> (forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj(Ya2 a(n2w op)) ->forall pre,evaluate(YeM op,h)=(None,pre) ->lower<=clock pre ->exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,Ybu pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) -> (forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->forall pre rr,evaluate(YeM op,h)=(rr,pre) ->YaX rr ->YOc a pre ev) ->YiKS op Yz a a ev rec tail.
Proof.
intros D start U P Site Body Low Op Nest X Arena Lay Links W1 W2 Pb RM Targ Chain Log Fields Cells.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
assert(Ready:forall e,reached Yz a(Yh(Yax op))e ->Yj e=Yj a ->QcOJ.paid_ready e(Yax op)).
{ intros e Rl Fe pre v tgt Prefix Path Data.
pose proof(path_mapped _ _ _ _ M Rl)as Me.
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
assert(Ev:YF e ev)by(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
assert(Time:lower<=clock pre).
{
destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rl(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(YAg _ _ _ _ _ Path)as(w&RunW&L).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(YiF3 input ctxt s0 k lower a u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Op Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Log Fields e Rl Fe pre Prefix Time)as(Tables&Journal&Key).
exact(Y0B e pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first Kind Me Fr Ev Path Tables Journal Key). }
assert(All:YiKV op a ev rec tail).
{ refine(YiVG input ctxt s0 k lower a u op ev rec root stack tail l D U P Site Body Low Op Nest X Arena _ Ready Cells _).
- intros e pre Rl Fe Prefix.
exact(YiVH input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first pre D U P Site Rl Body Low Op(path_mapped _ _ _ _ M Rl)Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Prefix).
- intros e y r Rl Fe Run Flow.
refine(YiVU input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first tail y r D U P Site Rl Body Low Op(path_mapped _ _ _ _ M Rl)Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Chain Log Fields Run _).
destruct Flow as[(v0& ->)|(err& ->)];[exact Logic.I|reflexivity]. }
split.
- intros h y r At Eq Run;exact(All h y _ At Eq Run(or_introl(ex_intro _ r eq_refl))).
- intros h y exn At Eq Run.
assert(Stack:YaE y ev rec).
{ pose proof(path_mapped _ _ _ _ M At)as Mh.
refine(proj2(YiFj h y ev rec op _ Op Mh Fr Gap _(Ready h At Eq)Run eq_refl _)exn eq_refl).
- intros pre rr Pre Flow.
assert(Slot:Yl h ev 112=Yl a ev 112)by(unfold Yl;now rewrite(f_equal(@memory 64 _)Eq:memory h=memory a)).
rewrite Slot.
exact(YiF1 input ctxt s0 k lower a u h op ev rec bs pl rows n bo arr tx log builder msg fence first pre rr D U P Site At Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Pre Flow).
- intros en mid Inner Live Rows ReturnG pre v tgt Exec Path Data Same Addresses.
pose proof(reached_trans _ _ _ _ _ _ At Inner)as Hit.
destruct(YiB2 input ctxt s0 k lower en mid ev rec D(reached_trans _ _ _ _ _ _ Site Hit)(path_mapped _ _ _ _ M Hit)(proj2(proj2 Live))Fr Gap(proj1(proj1 Live))(or_intror Rows)U P(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Hit Body ReturnG))ReturnG)as(child&cr&cm&_&_&_&_&_&_&_&_&Parent&_).
exact Parent. }
destruct Stack as((V&C&E&_) &_).
exact(conj V(conj C(conj E(All h y _ At Eq Run(or_intror(ex_intro _ exn eq_refl)))))).
Qed.
End QcVr.
Module QcVs.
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
Import QcLj Qbf QT QU QoG QaF Qap QbFZ Qbl Qah QaV QcLk Qj7 Qs4 Qql Qsl QQ QbF Qac QQH Qai Qaq QJ QY Q4V QaJ QN QbA9 Qkc QG Qak.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Definition YiVW root(e o:S)ev rec site f args:=forall x p ls rt r z,reached root e site x ->rjbL o ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->rjbL o ev rec z/\forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr.
Theorem YiVX input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec+104<=w2n ev ->Yak en bs pl rows n bo arr tx log builder msg fence first ->forall key,account_key_phase true en tx key ->Ya en(strlit "addr")key ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->qbb o ev rec en ->forall a,w2n rec<=w2n a ->memory z a=memory en a.
Proof.
intros D start At0 U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs&Ps).
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At0)as Men.
pose proof Men as Me;pose proof Run as Whole.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Ka in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Me),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached(Yh guestFn_is_account_alive)en(Yh guestFn_get_account_optional)x)by(eapply reached_child;[apply reached_root|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
pose proof(Ya7 _ _ _ _ _ _ _ _ At Whole B)as Tl.
pose proof(YTt en x _ _ _ _ _ _ _ _ _ _ _ _ RM eq_refl eq_refl eq_refl)as Rx.
pose proof(account_key_phase_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(Yi4a x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdJ _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite(f_equal fst Data:memory last=memory u).
exact(YfYo input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ At0 At)Rx Phase eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)). }
exact High.
Qed.
Lemma YiVY input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "is_account_alive")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->ga_rt(set_locals ls(dec_clock x))) ->YiVW(before_mark mark body)e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Yi4g input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(Ysk a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
destruct(Yft x ev rec(proj1(proj1 Ix)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YiVX input ctxt s0 k _ z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Rp)U P Body Lz Fe Gap RM key Kp Ka Spen SpLo SpRec(YqP o x _ ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite(proj1 Men:panSem.code x=Yi)in Look.
exact(Yip(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
Lemma YiVZ input ctxt s0 k lower(a u e o:state 64 HostMemory.HostMemory)ev rec mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "get_account")args -> (forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->Yi4O(set_locals ls(dec_clock x))) ->YiVW(before_mark mark body)e o ev rec site(strlit "get_account")args.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Yi4Q input ctxt s0 k lower a u e o ev rec mark body site args D U P Site Rd DRun Low Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl)|].
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
destruct(Ysk a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rp))as Men.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Men)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&key&RM&Kp&Ka).
destruct(Yft x ev rec(proj1(proj1 Ix)))as(sp&Spen&SpLo&SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- intros addr A.
exact(YKL input ctxt s0 k _ z rv addr sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Rp)RM key Kp Ka Spen ltac:(lia)ltac:(lia)U P Body Lz).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
rewrite(proj1 Men:panSem.code x=Yi)in Look.
exact(Yip(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock x))z ex(proj1 Men)Body).
Qed.
End QcVs.
Module QWj.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QVs QuM Qdl QKv QzG Qb2 QT Qqq Qli QIF Qb1 QaF Qaa Qap Qcf QzY Qbl QaG Qft QbD QQX QrE Qpf Qsl QQ QbF QjM QYH QUq QOk QcMU QcMW QYI QSU Qai Qaf Qaq QJ Qab Qaj QcVs QcRs QcRt QY QaJ QN QG QIk Qg7 Qar Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiVa(o:S)input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log builder msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yax 241=f0 ->mapped e ->Yj e=Yj(Ya2 a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->let P:=fun v=>Ygs v ev rec ev bs pl rows n bo arr tx log builder msg fence first in YsM(YeM 241)e P ->YJ site(strlit "is_account_alive")args ->YiVW(before_mark Yb8(Yh f0))e o ev rec site(strlit "is_account_alive")args.
Proof.
intros D start U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
refine(YiVY input ctxt s0 k lower a u e o ev rec Yb8 _ site args D U Saved Site Rd DRun Low Fe Gap Here _).
intros x p ls rt At Enter.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
assert(J:Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yi7l input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YYm D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi7m _ paid_alive_path _ _ _(YN _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(Yfg z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as(RM&_&Reads).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,(ev+n2w 240)%w.
split;[exact RM|split].
- left;split;[exact(proj1 Reads)|].
pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
- exact(YYU 241 e ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter).
Qed.
Lemma YiVb(o:S)input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->let P:=fun v=>Ygs v ev rec ev bs pl rows n bo arr tx log builder msg fence first in YsM(YeM op)e P ->Ydz Yh4 f=true ->f<>strlit "extend_memory" ->f<>strlit "warm_address" ->YJ site f args ->YiVW(before_mark Yb8(Yh f0))e o ev rec site f args.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb W Ne Nw Here.
subst f0.
pose proof(YJb f W Ne Nw)as Kind.
refine(YiLi input ctxt s0 k lower a u e o ev rec Yb8 _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _).
intros x p ls rt At Enter.
assert(J:Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
refine(Yi7I input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U Saved Op M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
Lemma YiVc(o:S)input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->Yad a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev -> (Ydz Yh4 f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") ->f<>strlit "extend_memory" ->YJ site f args ->YiVW(YeM op)e o ev rec site f args.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here.
pose proof(YTd input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ assert(Seeds:forall x p ls rt,reached(YeM op)e site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Y9b rec(set_locals ls(dec_clock x))).
{ intros x p ls rt At Enter.
exact(Yi7U input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb site x args p ls rt At Here Enter). }
intros x p ls rt r z At Ix Enter Run Fl;split.
- exact(YgAE input ctxt s0 k lower a u e o ev rec Yb8 _ site args D U P Site Rl Body Low Fr Gap Here Seeds x p ls rt r z At Ix Enter Run Fl).
- exact(YiLk _ e o ev rec site args Me Fr Gap Here Seeds x p ls rt r z At(conj(proj1 Ix)(proj1(proj2 Ix)))Enter Run Fl). }
destruct(classic(f=strlit "get_account"))as[->|Ng].
{ exact(YiVZ input ctxt s0 k lower a u e o ev rec Yb8 _ site args D U P Site Rl Body Low Fr Gap Here(fun z p ls rt R En=>match Bool.bool_dec(sender_site site)true with|left Yes=>let Facts:=Yi8f input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args z D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb R Yes Here in Yi6H op e z ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr ltac:(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex)))R Yes Here En(proj1 Facts) (ltac:(destruct(proj2 Facts)as(Keep&Reg);exact(YLy op a e z ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep) (fun pm addr Ptr Field Key=>Ymd bs tx msg fence first a z addr Reg Key)))) |right No=>Yi6F _(Yi7i input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here(proj1(Bool.not_true_iff_false _)No)z p ls rt R En)end)). }
destruct Wm as[Wm|[Ga|[Op1 Al]]].
- exact(YiVb o input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Wm Ne Nw Here).
- contradiction.
- subst op f.
exact(YiVa o input ctxt s0 k lower a u e _ ev rec bs pl rows n bo arr tx log builder msg fence first site args D U P Site Rl Body Low eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Here).
Qed.
End QWj.
Module QcVt.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlu QVs QuM QbYy Qdl QzG Qb2 QZ QT Qli Qav Qb1 QaF Qaa Qap Qcf Qft QbD Qfp Qbo Qpf Qql QQ QjM Qac QXF Qai Qaq QJ Qab Qaj QWj Q4P QcRI QY QaJ QN QG QdU Qg7 Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiVd input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->Yad a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->forall pre r,evaluate(YeM op,e)=(r,pre) ->YaX r ->YOc a pre ev.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ pre r Run Flow rec' q _ _ Cls Hand Cell.
pose proof(proj1(proj2(proj1 Ex)))as R.
pose proof(proj1(proj2(proj1(proj1 Cell))))as R'.
rewrite R in R';injection R' as<-.
pose proof(evaluate_decls_functions _ guestAst s0 D)as CodeStart.
pose proof(reached_trans _ _ _ _ _ _ Site Rl)as SiteE.
assert(Eq:Yj e=Yj a)by exact Fe.
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
assert(MG:Yx e=Yx a)by exact(f_equal(@Yx HostMemory.HostMemory)Eq).
assert(Ah:YZ e).
{ unfold YZ,YaH in*;rewrite(f_equal snd MG:globals e=globals a);exact Arena. }
assert(Empty:forall y:S,Qlu.Yfz a y ev ev ev ev ev).
{ intros y owns(_&_&_&_&_&_&_&Bad&_);lia. }
refine(proj2(proj1(proj1(YgRI a ev ev ev ev ev ev rec q Fr Gap Cls Hand(fun _=>True)(fun _ _ _ _=>Logic.I)e pre _ r Kind Me _ _ Run Flow)))).
- intros site name args W Here x p ls rt out z At(((_&Watch) &_) &B&A)Enter Eval Good.
assert(Keep:YSg a ev rec q z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ SiteE At Here)as(site' &Root&H).
pose proof(path_mapped _ _ _ _ Me At)as Mx.
exact(YiKf start x z a site' ev rec args p ls rt out q CodeStart Root H Mx Fr Gap Cls(conj Watch(conj B A))Enter Eval Good).
- assert(Wm:Ydz Yh4 name=true \/name=strlit "get_account" \/op=241/\name=strlit "is_account_alive").
{ destruct W as[W|[W|Al]];[now left|right;now left|right;right].
split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(YaR _ _ alive_closed _ _ _ _(proj1 Me)cc_no_alive At)as No.
subst name;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate No. }
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Watch)(fun _ _=>eq_refl))(conj B A)).
destruct(YiVc x input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site name args D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here x p ls rt out z At Ix Enter Eval Good)as(((Sz&_) &Bz&Az) &K).
destruct Watch as(_&Bank&Slot).
split;[|exact(conj Bz Az)].
split;[exact Sz|split;[|exact(eq_trans(K q(proj1(proj2(proj2 Cls))))Slot)]].
assert(Same:forall i,i=8 \/i=232 ->Yl z ev i=Yl x ev i).
{ intros i I;apply K.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite Same in E,F by auto;exact(Bank base cap E F). }
exact(conj(conj(conj(Empty z)(proj1 Keep))Logic.I)(proj2 Keep)).
- exact(conj(conj(conj(Empty e)(cellP_data a e ev rec q _ MG Cell))Logic.I) (conj(Yem a e ev MG Pb)Ah)).
Qed.
End QcVt.
Module QcVu.
Import QcRq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgA Qq7 Qdl FrameIterationWork Qa3 Qah Qbp QaP QQ QaH Qbu Qac QhV Qai QJ Qab QiV QdL QcVr QcVt QjV Qpn Qim Qi4 QY QaR QN Qgs QG QdU QkK.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import HostMemory.
Lemma YiVe input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start driver head ->YA0 start lower -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->lower<=clock x ->Live x ->forall a,Yj a=Yj x ->receipt_journal a bs pl rows n bo arr tx log builder msg fence first) -> (forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns/\Yjv head msg owns) ->YiLf start head lower bs tx msg fence first Live(fun x=>Yo4 bs tx msg fence first x/\Yp2 head bs msg x).
Proof.
intros D start U P At Paid RootAt Heap x y j Past On Run Next Cut Lx(Keys&Targets)Bank W pc u op a Pc Site Fetch Body NC Ey No Writer Lop Arena ev rec tail root stack l C X Nest Buf Chain.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
pose proof(Yem x a ev eq_refl Buf)as Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
destruct(RootAt x Past On Tx Lx a eq_refl)as(Tables&FloorR&LeftJ&RightJ&ActWarm&IxLive&CallerLinks&Jname&Jcap).
destruct(Heap x Lx)as(owns&RuntimeAtX&RootQuery).
assert(Target:YiQ bs tx msg fence first x ev).
{ destruct(classic(YtC x ev rec tail))as[Saved|Missing].
- exact(Yuz x bs tx msg fence first ev rec tail C Keys Saved).
- refine(YuM head x bs tx msg fence first ev owns RootQuery RuntimeAtX _).
exact(YuQ head bs msg x ev rec tail Targets C Missing). }
pose proof(Yfh bs tx msg fence first x a ev eq_refl Target)as Targ.
pose proof(Yoz bs pl rows n bo arr tx log builder msg fence first a(dec_clock x)eq_refl ActWarm)as Ax.
destruct(YWT x pc ev rec bs pl rows n bo arr tx log builder msg fence first Ax Ex)as(_&Links&W1&W2).
pose proof(Yi2 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(Ygw a _ _ _ _ _ _ _ _ _ _ _ _ Tables IxLive))as Lay.
refine(YiVV input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first tail root stack l D U P Site Body Low Lop Nest X Arena Lay Links W1 W2 Pb Tables Targ Chain Jname _ _).
- intros h AtH En pre Prefix Time.
pose proof(YBk(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yw5 _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
destruct(Paid head x y j At Past On Run Next Cut Bank W pc u op AS NC N1 N2(fun B=>Skip(proj1 B))NK Pc Site Body Ey Fetch Lop ev rec Ex Fr Gap)as(b0&p0&r0&n0&o0&a0&t0&l0&g0&m0&f0&i0&_&_&_&Carry).
exists b0,p0,r0,n0,o0,a0,t0,l0,g0,m0,f0,i0.
exact(proj1(proj2(Carry Pb Arena h pre AtH En Prefix Time))).
- intros h Hit Eq.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
exact(YiVd input ctxt s0 k lower a u h(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Lop(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Hit))Eq Fr Gap Ex Arena Lay Links W1 W2 Pb Tables Targ).
Qed.
End QcVu.
Module Qo7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qhx Qgd QnU Qas Qa3 Qbp QaP QaH Qai QJ Qab QcS3 QhK QiV QpJ QcRq QcRp QcVu QcS2 Qpn Qim Qi4 QaR QN Qgs QG Qp3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Y1F(start:S)lower:=forall head bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop),let Active:=fun x=>Live x/\YhM start head bs pl rows n bo arr tx log buf msg fence first Live x in let Aux:=fun x=>Yo4 bs tx msg fence first x/\Yp2 head bs msg x in reached QG.entry_call start driver head -> (forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns/\Yjv head msg owns) ->YA0 start lower/\YAe start lower/\Ynp start lower/\ YiLy start head lower/\YiLw start head lower bs tx msg fence first Active/\ YiLf start head lower bs tx msg fence first Active Aux/\ YiLd start head lower bs tx msg fence first Active Aux.
Lemma YiVf input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ynp start lower ->YA0 start lower ->YAe start lower ->YiCM start lower ->YgA4 start lower/\QpJ.payment_rejected start lower ->Y1F start lower.
Proof.
intros D start U P Warm Paid Cr Launch Dispatch head bs pl rows n bo arr tx log buf msg fence first Live Active Aux At Source.
assert(RootAt:forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->lower<=clock x ->Active x ->forall a,Yj a=Yj x ->receipt_journal a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ intros x Past _ _(H&Head);exact(proj2(proj2(proj2 Head))Past H). }
pose proof(fun x(H:Active x)=>Source x(proj1 H))as Heap.
refine(conj Paid(conj Cr(conj Warm _))).
refine(conj(YiLz input ctxt s0 k head lower D U P At Launch Dispatch)(conj _(conj _ _))).
- refine(YiLx input ctxt s0 k head lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Active D U P _).
intros x Past On Time H;pose proof(proj2(proj2(proj2(proj2(RootAt x Past On Time H(dec_clock x)eq_refl)))))as J.
exact(conj(proj1 J)(proj1(proj2 J))).
- exact(YiVe input ctxt s0 k head lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Active D U P At Paid RootAt Heap).
- exact(YiLe input ctxt s0 k head lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Active D U P At Warm Cr RootAt Heap).
Qed.
End Qo7.
Module QcVv.
Import Qra QcP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm QNA QbcG QbZ1 QbZ0 QbZ7 QT QeY Qb1 QaF Qap QaG QGj Q7k QaE QbP QaV QbEJ Qbo Qql QaM QQ QbF QjM Qac Qai Qb4 Qq8 QJ Qab Qaj QlZ Qfb QlI QY QN QG Qlk Qa7.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiVg input ctxt s0 k lower(s h t:S)f0 r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t -> (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb1.YaE s ev rec ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X/\QcP.account_snapshot s x bs tx in(forall pre result,evaluate(Ydu(Yh f0),h)=(result,pre) ->YaX result ->rjbL h ev rec pre/\Layout pre) -> (forall pre en mid,evaluate(Ydu(Yh f0),h)=(None,pre) ->Yx pre=Yx en ->reached(Yh f0)h Ybn en ->Ymc en ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->rjbL h ev rec pre ->Layout pre ->(exists v,r=Some(panSem.Return v)) ->Yj t=Yj mid ->Layout mid) ->Layout t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs t).
Proof.
intros D start Sys Hit U P Time Kind H Exec Flow Before After Mx Fr Gap St Layout Prefix Push.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact Mx).
pose proof(YcS s ev rec St)as Lo.
assert(Reject:forall pre,rjbL h ev rec pre ->Layout pre ->Ytp pre t ev ->Layout t/\Ycs t).
{ intros pre((Ex&_) &_) (L&Snap)Tail.
destruct(YkK pre ev rec 112 Fr Gap Ex eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Watch:Ylt pre pre bs tx msg fence first ev rec(ev+n2w 112)%w).
{ split;[intros own Own;exists own;auto|exact Cell]. }
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i Ykg ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply YdI in Eq;cbn[Ykg List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Tail pre bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_& (Stack&_) &_) &Path).
split;[split|exists ev,rec;auto].
+exact(YiQz cacheTag pre t bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Path L).
+exact(Ych s pre t bs tx Snap(YiRi cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X pre t L Path)). }
assert(Args:exists op,(op=244 \/op=250) /\fst(Yls(Yh f0))=fst(Yls(YpE op)))by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct Args as(op&Op&Args).
assert(Cut:prefix_target YgI[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yls(Yh f0)))QGj.after_started))by(destruct Kind as[->| ->];reflexivity).
destruct r as[[| | | |value|tag exn|evt]|];try contradiction.
- split;[|intros;discriminate].
destruct(YfRT op _ h t value Op Args Cut Mh Exec)as(pre&en&mid&flag&post&fin&Run&Data&R&E&Q&One&Fp&Mp&Tail&Exit).
destruct(Prefix pre None Run I)as(LiveP&L).
destruct(classic(flag=ValWord(n2w 1)))as[Yes|No].
{ subst flag;destruct(Push pre en mid Run Data R Q E LiveP L(ex_intro _ _ eq_refl) (One eq_refl))as(Pin&Snap).
exact(conj(pinned_frame cacheTag mid t bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(One eq_refl)Pin) (Yej s mid t bs tx(One eq_refl)Snap)). }
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(Ye8 input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj1 LiveP))))).
pose proof(YgRL en mid ev empty flag(proj1(path_mapped _ _ _ _ Mh R))A Empty E No)as Depth.
exact(proj1(Reject pre LiveP L(YgRS h pre en mid post fin t f0 ev flag value Mh Run Data R Depth Fp Mp Tail Exit))).
- change(tag=strlit "EvmErr")in Flow;subst tag.
enough(Ok:Layout t/\Ycs t)by exact(conj(proj1 Ok)(fun _ _=>proj2 Ok)).
destruct(YfRU op _ h t exn Op Args Cut Mh Exec)as[Early|(pre&en&mid&Run&Data&R&Q&E&F)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&L);exact(Reject t LiveP L(Y2e t ev)). }
destruct(Prefix pre None Run I)as(LiveP&L).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit R))as ReachG.
destruct(Ye8 input ctxt s0 k _ _ en(strlit "evm_empty")D ReachG(or_introl eq_refl))as(empty&Empty).
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj1(proj1(proj1(proj1 LiveP))))).
pose proof(Ya7 _ _ _ _ _ _ _ _ R Exec E)as Le.
pose proof(evaluate_clock _ _ _ _ E)as Le'.
pose proof(YwF input ctxt s0 k lower en D U P ReachG ltac:(lia))as Ga.
exact(Reject pre LiveP L(YgRY h pre en mid t f0 ev exn Mh Run Data R A(ex_intro _ empty Empty)Ga E F)).
Qed.
End Loss.
End TrackCache.
End QcVv.
Module QcVw.
Import Qra QcP.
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
Import alignment.
Import Parameters.
Import Qbe9 Qbdv Q18 QbnG Qbf2 QbnQ QT Qb1 Qan Qap Qbk QbJ Qft Qah QaE Qql QQ Qbu Qbc Qac Qq8 QJ Qaj Qfb QoQ QlI QY QN QG Qlk Qae Qar Qad.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiVh input ctxt s0 k op(h pre en mid:S)ev rec root stack tail stop bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh(Yax op))h -> (op=244 \/op=250) ->evaluate(Ydu(Yh(Yax op)),h)=(None,pre) ->Yx pre=Yx en ->reached(Yh(Yax op))h Ybn en ->Ymc en ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->rjbL h ev rec pre ->YH ev ->w2n rec+104<=w2n ev ->Yqc en ev rec ->YaC en ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yn mid stop ->aligned 3 stop ->w2n stop<=w2n Yy ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YcU cacheTag pre bs pl rows n bo arr tx log buf msg fence first ws kb X ->YcU cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws kb X/\QcP.account_snapshot pre mid bs tx.
Proof.
intros D start GlobalHit Op Prefix Data Reach Args Launch((Stack&_) &_&Arena)Fr Sep Log Cs N Hz Al Lim Front Before After LayoutPre.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ GlobalHit Reach))as Men.
assert(Aen:YZ en).
{ unfold YZ,YaH;rewrite<-(f_equal snd Data:globals pre=globals en);exact Arena. }
pose proof(YeG pre en ev rec(eq_sym Data)Stack)as St.
pose proof(YgcW en mid ev rec(proj1 Men)Aen Fr Sep St Log Args Launch)as Push.
pose proof(YgdC en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push)as Entry.
pose proof(Ygxb en mid ev rec tail root stack Cs N Men Aen Fr Sep St Log Push Launch)as Keys.
pose proof LayoutPre as(_&q&address&items& (_&Cache) &_).
pose proof(proj1 Cache)as(top&Htop&_&HighTop&_).
assert(He:Yn en top)by(unfold Yn;rewrite<-(f_equal snd Data:globals pre=globals en);exact Htop).
pose proof(Ygfa en mid ev rec tail root stack top stop Men He HighTop Hz Entry)as Growth.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B0&_).
destruct(evaluate_invariants _ _ _ _ Launch)as(D1&_&B1&_).
assert(Dom:memaddrs mid=memaddrs pre)by(rewrite D1,D0,(proj2 Men);symmetry;exact(proj2(path_mapped _ _ _ _ M GlobalHit))).
assert(Byte:be mid=be pre)by(rewrite B1,B0;exact(reached_byte_order _ _ _ _ Reach)).
assert(Mem:forall a0,w2n ws<=w2n a0 ->w2n a0+8<=w2n top ->memory mid a0=memory pre a0).
{ intros a0 Above Below.
destruct(proj1 Cache)as(_&_&_&_&_&World&_).
rewrite(f_equal snd Data:globals pre=globals en)in World.
rewrite(f_equal fst Data:memory pre=memory en).
exact(Ygxu input ctxt s0 k op h en mid ev rec tail root stack ws top D GlobalHit Op Reach Entry World Front He HighTop a0 Above Below).
}
split.
- refine(YGn cacheTag pre mid top stop bs pl rows n bo arr tx log buf msg fence first ws kb X Htop Hz Al(conj Growth Lim)Dom Byte _ Before After Mem LayoutPre).
intros key I0;rewrite(f_equal snd Data:globals pre=globals en);exact(Keys key I0).
- exact(YiRh cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X pre mid top LayoutPre Htop Dom Byte Mem).
Qed.
End TrackCache.
End QcVw.
Module QcVx.
Import QcP.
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
Import alignment.
Import Parameters.
Import Q18 QZ QT Qhh Qb1 QdM Qan QaF QbJ Qft QaE QaV Qbo Qql QQ Qbu Qbc Qai Qb4 QJ Qab QcVv QcVw Qfb QlI QY QN QG Qih Qae Qad.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiVi input ctxt s0 k lower(s h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->(op=244 \/op=250) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s -> (forall v,r=Some(panSem.Return v) ->exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X/\QcP.account_snapshot s x bs tx in(forall pre result,evaluate(Ydu(Yh f0),h)=(result,pre) ->YaX result ->rjbL h ev rec pre/\Layout pre/\(result=None ->Yl pre ev 88=Yl s ev 88)) ->Layout t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs t).
Proof.
intros D start f0 Site Hit U P Time Op Eq Run Flow Front Before After Ms(_&_&Chain)N Inv Hp Layout Prefix.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
refine(YiVg cacheTag input ctxt s0 k lower s h t f0 r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit U P Time Kind Eq Run Flow Before After Ms Fr Gap(proj1 Inv)_ _).
- intros pre rr E Fl;destruct(Prefix pre rr E Fl)as(Bank&Q&_);exact(conj Bank Q).
- intros pre en mid E Data At Args Launch Live(Q&Snap) (v&Ret)Fin.
destruct(Hp v Ret)as(stop&Ptr&Al&Max).
pose proof Live as((Ex&Obs) &_).
pose proof(YeG pre en ev rec(eq_sym Data)Ex)as St.
assert(Log:Yqc en ev rec).
{ intros p Cell;apply(YRT s ev rec(proj1(proj1(proj2 Inv)))p).
rewrite<-(proj2(proj2(Prefix pre None E I))eq_refl).
unfold Yl;rewrite(f_equal fst Data:memory pre=memory en);exact Cell. }
assert(Cs:YaC en ev rec tail).
{ refine(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))_)).
apply(YqU s en ev rec _ _ Chain(proj1(Yra _ _ _ _ _ N))).
intros q W;rewrite<-(f_equal fst Data:memory pre=memory en),(Obs q W);exact(f_equal(fun x=>memory x q)Eq). }
assert(End:Yn mid stop)by(change(Yn(Yj mid)stop);rewrite<-Fin;exact Ptr).
destruct(YiVh cacheTag input ctxt s0 k op h pre en mid ev rec root stack tail stop bs pl rows n bo arr tx log buf msg fence first ws kb X D(reached_trans _ _ _ _ _ _ Site Hit)Op E Data At Args Launch Live Fr Gap Log Cs N End Al Max Front Before After Q)as(Pin&Post).
exact(conj Pin(Ych s pre mid bs tx Snap Post)).
Qed.
End TrackCache.
End QcVx.
Module QyE.
Import Qra QcP.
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
Import alignment.
Import Parameters.
Import Qoa QCm QM7 QEF QL7 QZ QT QdX Qb1 QdM Qan QaF Qaa Qap Qcf QbJ Qft QbD QaE QaV Qfp Qbo Qql QQ QjM Qbu Qac Qai Qb4 Qaq QJ Qab Qaj QlZ QcVx Qfb Qsv QlI QN QG QdU Qkh Qae Qar Qad Qa7.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiVj(s:S)ev rec i:YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec -> (i=88) ->let a:=(ev+n2w i)%w in Yna ev rec a/\Yfq ev rec a/\YO2 ev a/\ w2n rec<=w2n a/\cellP s ev rec a(memory s a).
Proof.
intros(_&Roof&_)Gap Live I a.
change(w2n ev+280<=2965299200)in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(A:w2n a=w2n ev+i)by(apply Off;lia).
assert(Ne:forall j,j<=232 ->i<>j ->a<>(ev+n2w j)%w)by(intros j J N Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia).
split;[split;[right;lia|intros j J;apply Ne;cbn in J;lia]|].
split;[split;[intros j J;apply Ne;cbn in J;lia|]|].
- intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt ev);lia);lia.
- split;[split;[apply Ne;lia|lia]|split;[lia|]].
split;[exact Live|split;[|reflexivity]].
pose proof Live as((_&_&_&base&sp&cap&fp&top&B&_&C&_&_&_&Fit&_) &_).
intros b c Hb Hc;rewrite B in Hb;injection Hb as<-;rewrite C in Hc;injection Hc as<-;right;lia.
Qed.
Local Opaque evaluate Yi guestAst.
Section Prefix.
Context(h:S)(ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation Layout:=(fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Extra:=(fun x=>Layout x/\Yp3 h x ev).
Definition YVn(x:S):= ((Ylt h x bs tx msg fence first ev rec(ev+n2w 88)%w/\Extra x) /\Yad x ev/\YZ x) /\ record_words h x rec.
Definition YiVk(root:prog 64)site f args:=forall x p ls rt rv z,reached root h site x ->YVn x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->YVn z/\QcP.account_snapshot x z bs tx.
Lemma YiVl f0 pre r: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->Qb1.YaE h ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad h ev ->YZ h ->Layout h -> (forall site f args,Ydz Yh4 f=true ->YJ site f args ->YiVk(Ydu(Yh f0))site f args) ->evaluate(Ydu(Yh f0),h)=(r,pre) ->YaX r ->rjbL h ev rec pre/\Layout pre/\QcP.account_snapshot h pre bs tx/\Yl pre ev 88=Yl h ev 88.
Proof.
intros Kind M Fr Gap St Before After Buf Arena Seed Wr Run Flow.
destruct(YiVj h ev rec 88 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 88)%w)in*.
assert(Cls:Ye0 ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Tracked:=fun x=>Extra x/\QcP.account_snapshot h x bs tx).
assert(Move:forall x y,Ypn x y ev ->Tracked x ->Tracked y).
{ intros x y(Heap&_&Above) ((L&High) &Snap);split.
- split;[exact(YtI cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Heap L)|].
intros q B;exact(eq_trans(Above q B)(High q B)).
- destruct Heap as(_&Dom&Byte&Low).
exact(Ych h x y bs tx Snap(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y L Dom Byte Low)). }
assert(Inv:((Ylt h pre bs tx msg fence first ev rec a/\Tracked pre) /\Yad pre ev/\YZ pre) /\ record_words h pre rec).
{ refine(record_step h bs tx msg fence first ev rec a Fr Gap Cls Hand Tracked Move h pre f0 r Kind M _ _ Run Flow).
- intros site f args Name Here x p ls rt rv z Visit(((Watch&Ext&Snap) &BG) &Rec)Enter Body Good.
destruct(Wr site f args Name Here x p ls rt rv z Visit(conj(conj(conj Watch Ext)BG)Rec)Enter Body Good)as((((Wz&ExtZ) &BGz) &RecZ) &Next).
exact(conj(conj(conj Wz(conj ExtZ(Ych h x z bs tx Snap Next)))BGz)RecZ).
- split;[|intros i I;reflexivity].
split;[|exact(conj Buf Arena)].
split;[split;[intros own Own;exists own;auto|exact Cell]|].
split;[split;[exact Seed|intros q B;reflexivity]|exact(Yjc h bs tx)]. }
destruct Inv as((((_&Stack&_&Word) & (L&High) &Snap) &BG) &Record).
refine(conj(conj(conj Stack _)BG)(conj L(conj Snap Word))).
intros q[[(i&I& ->)|Up]_];[apply Record;lia|exact(High q Up)].
Qed.
End Prefix.
Lemma YiVm input ctxt s0 k lower(s h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->(op=244 \/op=250) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s -> (forall v,r=Some(panSem.Return v) ->exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->YZ s -> (forall site f args,Ydz Yh4 f=true ->YJ site f args ->YiVk h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X(Ydu(Yh f0))site f args) -> (Layout t/\QcP.account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs t).
Proof.
intros D start f0 Site Hit U P Time Op Eq Run Flow Front Before After Ms Chain N Inv Hp Layout Seed Buf Arena Wr.
refine(YiVi cacheTag input ctxt s0 k lower s h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit U P Time Op Eq Run Flow Front Before After Ms Chain N Inv Hp _).
intros pre result E Fl.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
assert(Ah:YZ h)by(unfold YZ,YaH;rewrite(f_equal snd MG:globals h=globals s);exact Arena).
destruct(YiVl h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre result Kind(path_mapped _ _ _ _ Ms Hit)Fr Gap(YeG s h ev rec MG(proj1 Inv))Before After(Yem s h ev MG Buf)Ah(pinned_frame cacheTag s h bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq Seed)Wr E Fl)as(L&Q&Snap&Log).
refine(conj L(conj(conj Q(Ych s h pre bs tx(Yej s s h bs tx Eq(Yjc s bs tx))Snap))_));intro;rewrite Log;exact(f_equal(fun x=>Yl x ev 88)Eq).
Qed.
End TrackCache.
End QyE.
Module QXG.
Import Q0a QcP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlu QCm QyT QWb QeK QSf QbnK QHe QEU Qas QZ QT Qco Qap QaE QaV Qsl QmL QQ QJ QyE QkB QN Qat Qak Qad Qa7.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiVn(h x z:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt r:let builder:=BuilderKeyBuffer buf in mapped x ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ykw x bs pl rows n bo arr tx log builder msg fence first ev ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YGQ(set_locals ls(dec_clock x))ev ->YVn cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->YVn cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X z/\QcP.account_snapshot x z bs tx.
Proof.
intros builder M Fr Gap Before After Root Enter Body Fl Key(((Wx&Layout&High) &Bf&Ga) &Rx).
pose proof(proj1(proj2 Wx))as St.
destruct(YiVj x ev rec 88 Fr Gap St eq_refl)as(K&_&Unt&Lev&Cell).
set(a0:=(ev+n2w 88)%w)in*.
assert(Clear:Ye0 ev rec a0).
{ refine(conj K(conj Unt(conj Lev _)));unfold a0;split;intro Eq;apply YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct Layout as(Rt&item&address&items& (Placed&Cache) &Gaps&Loc&High0&Saved&Sep).
assert(Seed:Ywh x bs pl rows n bo arr tx log buf address msg fence first(YpT tx cacheTag)ev rec a0 x).
{ split;[split;[split;[intros owns T;exists owns;auto|exact Cell]|split;[split;auto|exact Root]]|auto]. }
destruct(Y8Q x bs pl rows n bo arr tx log buf address msg fence first(YpT tx cacheTag)x z ev rec a0 args p ls rt r M Fr Gap Clear Before After Seed Enter Body Fl Key)as(((Pres&Stack&Bank&Keep) & (R&C) &_) &BG).
destruct Key as(addr&Arg&Rel).
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y2F en z ex(proj1 M)Body). }
pose proof(proj1(proj1 St))as Act.
pose proof(YO5 x en _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Root)as Ry.
pose proof Ry as(a&b&RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Lay).
pose proof Lay as(Hp&Al&Lim&_).
pose proof(YyC en bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl en ev 168=Word(Yo a))by(rewrite TA;apply Ybx).
pose proof(QHe.warm_address_above en z ev a hp addr rv Fr M Act S168 Row Hp Lim Arg Body)as Above.
assert(S152:Yl en msg 152=Word(Yo a))by(rewrite TA,(proj1 Links);apply Ybx).
split.
2:{ exact(Ych x en z bs tx(Yej x x en bs tx eq_refl(Yjc x bs tx)) (YiSu en z ev bs pl rows n bo arr tx log builder msg fence first a addr rv Fr RM M Act S168 S152 Arg Body)). }
split.
2:{ exact(YrM h x z rec Rx(YUN x z ev rec St Gap Above)). }
split;[|exact BG].
split.
- split;[exact(Yrd h x z _ _ _ _ _(proj1 Wx)Pres)|].
exact(conj Stack(conj Bank(eq_trans Keep(proj2(proj2(proj2 Wx)))))).
- split.
2:{ intros q End;rewrite<-(High q End);apply Above;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;change(w2n Yy)with scratchStart;lia. }
destruct(Pres X Rt)as(more&T&Inc).
split;[exact(YeA z bs tx msg fence first X more T Inc)|].
exists item,address,items;refine(conj(conj _(C ws item kb Cache))(conj Gaps(conj Loc(conj High0(conj(R items Saved)Sep))))).
destruct(Yk9 x ws bs item(proj1 Cache)Placed)as(Low&Top).
apply(Yhg x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros q Bound;apply(Ygxg en z ev bs pl rows n bo arr tx log builder msg fence first addr rv ws M Act Fr Ry Arg Body Low Top q);lia.
Qed.
Lemma YiVo(h x z:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt r:let builder:=BuilderKeyBuffer buf in mapped x ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ykw x bs pl rows n bo arr tx log builder msg fence first ev ->QJ.entry_call x(strlit "warm_address")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YGQ(set_locals ls(dec_clock x))ev ->YVn cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->YVn cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X z.
Proof.
intros builder M Fr Gap Before After Root Enter Body Fl Key Inv.
exact(proj1(YiVn h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt r M Fr Gap Before After Root Enter Body Fl Key Inv)).
Qed.
End TrackCache.
End QXG.
Module QYe.
Import Qas QJE QcP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlu Qhr Q0y QWb QrV QZ Qag Qi9 Qaa Qap QAb QaE QaV QQ Qhq Qx7 Qaq QJ QyE QoQ QN Qdu QG Qae Qak Qad.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiVp(start x t h:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site args p ls rt r:panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YVn cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->YVn cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X t/\QcP.account_snapshot x t bs tx.
Proof.
intros Cs Root Here M Fe Gap Enter Body Fl Before After((((R&Sx&Bank&Cell) &Layout&High) &Bf&Ba) &Rx).
pose proof(YrM h x t rec Rx(Y8z start x t site ev rec args p ls rt r Cs Root Here M Fe Gap Sx Bf Ba Enter Body Fl))as KeepRec.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydm u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Ylq _(YkU 4)Ydm ltac:(vm_compute;reflexivity)u t _(proj1 M)Body). }
destruct(Ys4 start u Cs Hit)as(amount&Arg&Small).
destruct(YqL u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
split.
2:{ pose proof Layout as(_&item&address&inner&_&_&_&_& (prior& (rn&_&_&_&_&RM&_) &_) &_).
refine(Y5z x t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ RM(fun _ _ W=>W)Dom Be _).
intros a _ End _ _;apply Low;exact End. }
split;[|exact KeepRec].
assert(K:forall k,List.In k Ynv ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)by(intros k I;apply Keys;cbn in I|-*;tauto).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(B:forall i,i=8 \/i=232 \/i=168 \/i=176 ->Yl t ev i=Yl x ev i).
{ intros i I;apply Hz;[rewrite Off by lia;lia| |];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia. }
split;[|exact(conj Bz Az)].
split.
2:{ split.
- pose proof Layout as(_&item&address&inner& (_& (hp&Ptr&Al&Max&_) &_) &_).
assert(Pt:Yn t hp)by(unfold Yn;rewrite(K(strlit "heap_ptr")ltac:(cbn;tauto));exact Ptr).
refine(YGn cacheTag x t hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr Pt Al(conj(N.le_refl _)Max)Dom Be _ Before After _ Layout).
+intros key[<-|[<-|[<-|[<-|I]]]].
4:exact(Yao _ _(proj1 ws_pointer_after_init) (Ydm,u) (proj1 M)eq_refl _ _ Body).
4:apply K;cbn in I|-*;tauto.
all:match goal with|- FLOOKUP _ ?key=_=>destruct(proj1(Forall_forall _ _)expand_counter_frame key ltac:(cbn;tauto))as(Closed&Ok);exact(Yao key YdFi Closed(Ydm,u) (proj1 M)Ok _ t Body)end.
+intros q _ End;apply Low;change(w2n Yy)with scratchStart in Max;lia.
- intros q End;rewrite<-(High q End);apply Hz;[lia| |];intro E;subst q;rewrite Off in End by lia;lia. }
split.
- refine(Yrd h x t _ _ _ _ _ R _).
intros owns G;exists owns;split;[|auto].
pose proof G as(hp&_&_&_&H&A&Max&_).
refine(YuI x t bs tx msg fence first owns hp hp G _).
constructor;[exact H| |exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Be|].
+unfold Yn;rewrite(K(strlit "heap_ptr")ltac:(cbn;tauto));exact H.
+intros q End;apply Low;exact(N.le_trans _ _ _ End Max).
- split;[exact Sz|split;[|rewrite<-Cell;apply Hz;[rewrite Off by lia;lia| |];intro E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia]].
intros p c P C;rewrite B in P,C by tauto;exact(Bank p c P C).
Qed.
Lemma YiVq(start x t h:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site args p ls rt r:panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YVn cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X x ->YVn cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X t.
Proof.
intros Cs Root Here M Fe Gap Enter Body Fl Before After Inv.
exact(proj1(YiVp start x t h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site args p ls rt r Cs Root Here M Fe Gap Enter Body Fl Before After Inv)).
Qed.
End TrackCache.
End QYe.
Module QcVy.
Import QcP.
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
Import alignment.
Import Parameters.
Import QT Qli QdM Qan QaF Qcf QbJ Qft QbD QaE QaV QQ QbF QjM Qbu Qac Qai Qb4 Qaq QJ Qab QYe QyE Qfb QlI QY QG Qae Qar Qad.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiVr input ctxt s0 k lower(s h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->(op=244 \/op=250) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s -> (forall v,r=Some(panSem.Return v) ->exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->YZ s ->let Q:=YVn cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in(forall site f args x p ls rt rv z, (f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of") ->reached(Ydu(Yh f0))h site x ->YJ site f args ->reached Yz s p(set_locals ls(dec_clock x)) ->Q x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->lower<=clock z ->Q z/\QcP.account_snapshot x z bs tx) -> (Layout t/\QcP.account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs t).
Proof.
intros D start f0 Site Hit U P Time Op Eq Run Flow Front Before After Ms Chain N Inv Hp Layout Seed Buf Arena Q Wr.
refine(YiVm cacheTag input ctxt s0 k lower s h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit U P Time Op Eq Run Flow Front Before After Ms Chain N Inv Hp Seed Buf Arena _).
intros site f args Name Here x p ls rt rv z Visit Ix Enter Body Good.
destruct(Yg4 YgI _ _ _ _ _ _ _ _(reached_root(Yh f0)h)Visit Here)as(site' &Path&Call).
assert(At:reached(Yh f0)h p(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Path|];destruct site';cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];econstructor;exact Enter. }
apply Ync in Name;cbn[Yh4 List.map List.In]in Name.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
- destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(reached_trans _ _ _ _ _ _ Hit Path)as LocalSite.
exact(YiVp cacheTag start x z h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site' args p ls rt rv(evaluate_decls_functions _ guestAst s0 D) (reached_trans _ _ _ _ _ _ Site LocalSite)Call(path_mapped _ _ _ _ Ms LocalSite)Fr Gap Enter Body Good Before After Ix).
- exact(Wr site f args x p ls rt rv z ltac:(clear -Name Ne;intuition congruence)Visit Here(reached_trans _ _ _ _ _ _ Hit At)Ix Enter Body Good(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ At Run Body))).
Qed.
End TrackCache.
End QcVy.
Module QX7.
Import QcP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlu QbdR QbdT QbZ QSf QbZG QIP Qas QbSV Qb2 QZ QT Qqq QcM8 Q0X Q0n QIF QcM9 Qb1 QdM Qan QaF Qaa Qap Qcf QzY QbJ Qft QbD QaE QcMS QaV Qpf QKi Qql QQ QbF QjM Qbu QGG QbSU Qac Qai Qb4 QbG1 Qaq QJ Qab Qaj QXG QcVy QyE QcRu QcRy Qfb QlI QY QaJ QN QG Qae QCO QAu QIk QbST Qg7 Qar Qad.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Theorem YiVs(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first: (op=244 \/op=250) ->Ygd op=f0 ->mapped e ->Yj e=Yj(Ya2 s(n2w op)) ->YH ev ->YaE s ev rec ->YZ s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->let P:=fun u=>Ygs u ev rec ev bs pl rows n bo arr tx log builder msg fence first in(forall z,reached(Ydu(Yh f0))e(Yo5 op)z ->YsM(Yo5 op)z P) ->forall site x args p ls rt,reached(Ydu(Yh f0))e site x ->YJ site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Ygs x ev rec ev bs pl rows n bo arr tx log builder msg fence first/\ YGQ(set_locals ls(dec_clock x))ev.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P Cb site x args p ls rt At Here Enter.
subst f0.
pose proof(YgAm s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YgAP wcall wcx(YhS op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fe Fe(or_introl eq_refl)_ _ e x site false(cut_setup op Op)(cut_donly op Op)M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(YgAM _ _ _ Here eq_refl))as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz(cut_scanned op Op)).
pose proof(Cb z Rz)as Code.
pose proof(Yi5p op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi5o op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz wcall wcx wcall_closed(early_warm_check op Op)site x Rs(YgAM _ _ _ Here eq_refl))as(Px&Kx).
assert(Word:YGQ(set_locals ls(dec_clock x))ev).
{ destruct(wmark(YhS op)site)eqn:Mk.
- apply YgAJ in Mk;subst site;destruct Here as(_& <-).
apply(YgS1 x ev ls Fe(proj1 Px));exact(YdFF x _ _ p ls rt(path_mapped _ _ _ _ Mz Rs)Kx Enter).
- destruct(YgS0 op e x site args Op M At Here Mk)as(-> & ->).
destruct(Ygaw price_site price_leaf Y6a price_leaf_closed _ _(price_setup_route op Op)z x delegated_warm(proj1 Mz)Rs eq_refl)as(mid&Price&Tail).
destruct(Yi5o op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz price_site Yfa5 price_spine_checked(early_price_check op Op)_ mid Price eq_refl)as(Pm&_).
destruct(YiLs(YdFf op)_ z mid x(YhS op)ev rec ev bs pl rows n bo arr tx log builder msg fence first(proj1(proj2(Ygb4 op Op)))ltac:(destruct Op as[->| ->];intro Bad;discriminate Bad)Mz Fe Fe(or_introl eq_refl)Code Price Pm Tail)as(key&Word&Rel).
exists key;split;[|exact Rel];exact(YdFF x _ key p ls rt(path_mapped _ _ _ _ Mz Rs)Word Enter). }
exact(conj Px Word).
Qed.
Lemma YiVt input ctxt s0 k lower(s u h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yar=Some(ValWord(n2w op)) ->(op=244 \/op=250) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s -> (forall v,r=Some(panSem.Return v) ->exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->YZ s ->let Q:=YVn cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in let builder:=BuilderKeyBuffer buf in Yak s bs pl rows n bo arr tx log builder msg fence first ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 -> (forall f args x p ls rt rv z, (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->reached Yz s p(set_locals ls(dec_clock x)) ->rjbL x ev rec x ->Layout x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->lower<=clock z ->YIq(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ->Ycb x z bs tx msg fence first/\Layout z/\QcP.account_snapshot x z bs tx) -> (Layout t/\QcP.account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs t).
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Front Before After Ms Chain N Inv Hp Layout Seed Buf Arena Q builder RM Lay Links W1 W2 Wr.
pose proof(proj1 Inv)as Ex.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
assert(Lf:Ygd op=f0)by(unfold f0;destruct Op as[->| ->];reflexivity).
pose proof(Y7T input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(YiVr cacheTag input ctxt s0 k lower s h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit U P(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Hit Body Run))Op Eq Run Flow Front Before After Ms Chain N Inv Hp Seed Buf Arena _).
intros site f args x p ls rt rv z Ty At Here Reach Ix Enter Eval Good Lz.
destruct Ty as[->|Ty].
- destruct(YiVs s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf Mh Eq Fr Ex Arena RM Links W1 W2 Cbk site x args p ls rt At Here Enter)as((_&_&_&_&R) &Key).
exact(YiVn cacheTag h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt rv(path_mapped _ _ _ _ Mh At)Fr Gap Before After R Enter Eval Good Key Ix).
- assert(Kind:f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost")by(clear -Ty;tauto).
assert(W:Ydz Yh4 f=true/\f<>strlit "extend_memory").
{ destruct Kind as[->| ->];split;try discriminate 1;vm_compute;reflexivity. }
destruct Ix as((((R&St&Bank&Cell) &Old&High) &BG) &Record).
assert(Bx:rjbL x ev rec x)by exact(conj(conj St(fun _ _=>eq_refl))BG).
destruct(YiLl input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Hit Body Low Op Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk(proj1 W)(proj2 W)Here x p ls rt rv z At Bx Enter Eval Good)as(((Sz&_) &Bz) &Keep).
enough(Result:Ycb x z bs tx msg fence first/\Layout z/\QcP.account_snapshot x z bs tx).
{ destruct Result as(Res&Next&Snap);split;[|exact Snap].
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
2:{ intros i I;unfold Yl;rewrite Keep;[exact(Record i I)|rewrite Yq by(pose proof(w2n_lt ev);lia);lia]. }
split;[|exact Bz].
split.
2:{ split;[exact Next|intros q End;rewrite Keep by lia;exact(High q End)]. }
split.
- refine(Yrd h x z _ _ _ _ _ R _);intros own Own;exists own;split;[exact(Res own Own)|auto].
- split;[exact Sz|split].
+intros b c A B;unfold Yl in A,B;rewrite Keep in A,B by(rewrite Off by lia;lia);exact(Bank b c A B).
+rewrite Keep by(rewrite Off by lia;lia);exact Cell. }
refine(Wr f args x p ls rt rv z Kind Reach Bx Old Enter Eval Good Lz _).
destruct Lay as(Floor&Order&Ind&Handles).
assert(J:Ylj h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq) (conj(YpW s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2) (conj Ind Handles))). }
change(reached(Ydu(Yh f0))h site x)in At.
rewrite<-Lf in At,Root,Cbk.
refine(YQD input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U P Op Mh Fr Floor Order J Cbk Root At _ Kind Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as C;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in C;lia.
Qed.
End TrackCache.
End QX7.
Module QXf.
Import QJE QVM QcP.
Import alignment.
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
Import Qx1 QXi QHf QbZ Qas Qb2 QT QU QDc QoG QdM QaF Qap QbJ Qft QbD Qah QaE QaV QQX Qs4 QYc Qpf QKi QZp Qql QDV QQ QbF Qbu Qac Qai Qb4 QJ QbR Qec QgY Qab QX7 QlZ Q07 Q09 Qfb QoQ QY QaJ QN QG Qaz Qae Qak Qg7 Qar Qad.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation ec:=(Yh guestFn_ext_code_of).
Lemma YiVu input ctxt s0 k lower sys ex ef v ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys YjG ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya1 start ws ->YH ev ->w2n rec+104<=w2n ev ->rjbL ex ev rec ex ->YIq ex bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->evaluate(YjG,ex)=(Some(panSem.Return v),ef) ->YcU cacheTag ex bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ycb ex ef bs tx msg fence first/\ YcU cacheTag ef bs pl rows n bo arr tx log buf msg fence first ws kb X/\account_snapshot ex ef bs tx.
Proof.
intros D start Sys Visit U P Time KeyGap After Work Fe Gap Ix(target&Sponge&Order& (RM&Cache&Idx) &Addr&Target)Run Seed.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
set(builder:=BuilderKeyBuffer buf)in*.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
split.
{ intros own R;exact(proj1(YiLo X input ctxt s0 k ex ef v lower ex ev rec bs pl rows n bo arr tx log builder msg fence first target D At U P Time Sponge Fe Gap Ix RM Cache Idx Order Addr Target Run own R)). }
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
set(Layout:=fun x:state 64 HostMemory.HostMemory=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
refine(proj2(Y6b ex ef v(fun y=>rjbL ex ev rec y/\Layout y/\account_snapshot ex y bs tx)Mx Run _(fun x X=>proj2(proj2(proj1 X)))_ _)).
{ intros x y E Dom B(Bx&Fx&Snap);split;[exact(rjbL_data ex x y ev rec E Bx)|].
split;[|exact(Ych ex x y bs tx Snap(YUY x y bs tx(f_equal fst E)Dom B))].
refine(YiQz cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(refund_memory x y _)Fx).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory x). }
{ intros x y Step(Bx&Fx&Snap);split;[exact(Yi42 x y ex ev rec Fe Gap Step Bx)|].
destruct Step as(hp&stop& [H Ptr Al Bounds _ _ Dom B Keep] &Keys&_).
split.
2:{ pose proof Fx as(_&item&address&inner&_&_&_&_& (prior& (rn&_&_&_&_&A&_) &_) &_).
refine(Ych ex x y bs tx Snap(Y1A x y bs pl rows n bo arr tx log builder msg fence first _ A(fun _ _ W=>W)Dom B _)).
intros h a Ph _ End _ _;unfold Yn in H,Ph;rewrite H in Ph;injection Ph as<-;exact(Keep a End). }
refine(YGn cacheTag x y hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X H Ptr Al Bounds Dom B _ Before After _ Fx).
- intros key[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];apply Keys;discriminate.
- intros;apply Keep;assumption. }
intros b ls rt val z Enter Body.
pose proof Enter as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(In:reached YjG ex ec en).
{ eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact Enter]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(QY.reached_trans _ _ _ _ _ _ At In)as Re.
destruct(Yi3y input ctxt s0 k en z val lower ex ev rec bs pl rows n bo arr tx log builder msg fence first target D Re U P ltac:(lia)Sponge Fe Gap(YqP ex ex en ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix)))) (Ycu ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) (Yek ex en _ _ eq_refl Idx)Order eq_refl(YC6 ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as(W&Buf).
split.
2:{ destruct(proj2(YiT2 cacheTag input ctxt s0 k lower sys en z val bs pl rows n bo arr tx log buf msg fence first ws kb X D Sys(reached_trans _ _ _ _ _ _ Visit In)U P ltac:(lia)KeyGap After Work(ex_intro _ target(conj Sponge(conj Order(conj(conj(Ycu ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM) (conj(Yj5 ex en _ _ eq_refl Cache)(Yek ex en _ _ eq_refl Idx))) (conj eq_refl(YC6 ex en _ _ _ Target eq_refl eq_refl eq_refl))))))Body(pinned_frame cacheTag ex en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Seed)))as(Lz&Wz).
exact(conj Lz(Ych ex en z bs tx(Yej ex ex en bs tx eq_refl(Yjc ex bs tx))Wz)). }
exact(conj W(conj Buf(YgAD input ctxt s0 k lower en z ec _ D U P Re Yi3z Yi40 Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiVv input ctxt s0 k lower(s:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in let builder:=BuilderKeyBuffer buf in forall f args x p ls rt rv z, (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->reached Yz s p(set_locals ls(dec_clock x)) ->rjbL x ev rec x ->Layout x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->lower<=clock z ->YIq(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ->Ycb x z bs tx msg fence first/\Layout z/\account_snapshot x z bs tx.
Proof.
intros D start Site U P Work KeyGap Before After Ms Fr Gap Layout builder.
intros f args x p ls rt out z Kind Reach Bx Old Enter Eval Good Lz Index.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(path_mapped _ _ _ _ Ms Reach)as Men.
assert(C:panSem.code x=Yi)by exact(proj1 Men).
pose proof(pinned_frame cacheTag x en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After eq_refl Old)as Len.
destruct Enter as(vs&_&Found&_).
enough(Post:Ycb en z bs tx msg fence first/\Layout z/\account_snapshot en z bs tx).
{ exact(conj(Yfr x en z _ _ _ _ _(Ya0 x en _ _ _ _ _ eq_refl)(proj1 Post)) (conj(proj1(proj2 Post))(Ych x en z bs tx(Yej x x en bs tx eq_refl(Yjc x bs tx))(proj2(proj2 Post))))). }
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct out as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(YiT2 cacheTag input ctxt s0 k lower s en z rv bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Reach U P Lz KeyGap After Work Index Eval Len).
+change(tag=strlit "EvmErr")in Good;subst tag;exfalso;rewrite C in Found.
exact(Yip(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Eval).
- assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct out as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(YiVu input ctxt s0 k lower s en z rv ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Reach U P Lz KeyGap After Work Fr Gap(rjbL_data en x en ev rec eq_refl Bx)Index Eval Len).
+change(tag=strlit "EvmErr")in Good;subst tag;exfalso;exact(Yi41 en z ex C Eval).
Qed.
Lemma YiVw input ctxt s0 k lower(s:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in let builder:=BuilderKeyBuffer buf in forall f args x p ls rt rv z, (f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->reached Yz s p(set_locals ls(dec_clock x)) ->rjbL x ev rec x ->Layout x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->lower<=clock z ->YIq(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first ->Ycb x z bs tx msg fence first/\Layout z.
Proof.
intros D start Site U P Work KeyGap Before After Ms Fr Gap Layout builder.
intros f args x p ls rt out z Kind Reach Bx Old Enter Eval Good Lz Index.
destruct(YiVv input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site U P Work KeyGap Before After Ms Fr Gap f args x p ls rt out z Kind Reach Bx Old Enter Eval Good Lz Index)as(Res&Post&_).
exact(conj Res Post).
Qed.
Lemma YiVx input ctxt s0 k lower(s u h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yar=Some(ValWord(n2w op)) ->(op=244 \/op=250) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s -> (forall v,r=Some(panSem.Return v) ->exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->YZ s ->let builder:=BuilderKeyBuffer buf in Yak s bs pl rows n bo arr tx log builder msg fence first ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 -> (Layout t/\QcP.account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs t).
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Before After Ms Chain N Inv Hp Layout Seed Buf Arena builder RM Lay Links W1 W2.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
refine(YiVt cacheTag input ctxt s0 k lower s u h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit U P Body Low Fa Op Eq Run Flow(proj1 Work)Before After Ms Chain N Inv Hp Seed Buf Arena RM Lay Links W1 W2 _).
exact(YiVv input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site U P Work KeyGap Before After Ms Fr Gap).
Qed.
End TrackCache.
End QXf.
Module QcVz.
Import Qvc QcP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qq7 Qe5 Qas QdM QaF FrameIterationWork QbS QbJ QbD Qah QTa QQ Qbu Qac Qhb QhV Qai QJ QgY Qab QXf Qd3 QlZ QfI QfJ Qfb Qpn Qtw QaR QN QG QdU Qae QkK Qar.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiVy input ctxt s0 k lower(x u y:S)pc op ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let a:=Ybp(YaZ(dec_clock x))pc in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w op)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->Yj y=Yj u ->Y7 y bs tx msg fence first owns ->receipt_journal(dec_clock x)bs pl rows n bo arr tx log builder msg fence first ->Yim bs pl rows n bo arr tx log buf msg fence first x ->YaC x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yad x ev ->YZ a ->FLOOKUP(globals a)(strlit "evm_key_buf")=Some(ValWord kb) ->YcU cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb X ->YcU cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X/\QcP.account_snapshot a u bs tx.
Proof.
intros D start a builder U P Site Fetch Call Low Op End(stop&_&_&_&Ptr&Al&Max&_) (_&_&Before&After&AW&Core&_&Journal&_)Store Chain N Inv Buf Arena K Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YWT x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW(proj1 Inv))as(RM&Links&W1&W2).
pose proof(Ygw(dec_clock x)bs pl rows n bo arr tx log builder msg fence first(Ycu a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(Yi2 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YNW(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
pose proof RM as(_&_&_&_&_&_&_&Fit&_&_&_&_&Bs&Ts&_).
pose proof(YvM input ctxt s0 k a bs tx log D M Site Bs Ts Journal Fit)as KeyGap.
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x a _ eq_refl(Store ev rec tail Chain))as Entry.
destruct(Yje input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Entry)K)as(_&w&old&_&Work&_&_&_&Cache&_).
pose proof Seed as(_&item&_&_& (_&Pref) &_).
destruct(live_cache_unique a ws item w old(proj1 Pref)(proj1 Cache))as(-> &_).
destruct Chain as(E&Cur&Spill).
assert(Ca:YaC a ev rec tail)by exact(conj E(conj Cur(Yhj x a ev rec _ eq_refl Spill))).
assert(Ops:(op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250))by(right;right;now right).
refine(YiSm cacheTag a u op bs pl rows n bo arr tx log buf msg fence first ws kb X Ma Before After Ops Fetch Call _).
intros h t r Hit Eq Run Flow Fin.
refine(YiVx cacheTag input ctxt s0 k lower a u h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit U P Call Low Fetch Op Eq Run Flow Work KeyGap Before After Ma Ca N Inv _ Seed(Yem x a ev eq_refl Buf)Arena RM Lay Links W1 W2).
intros v R;exists stop;split;[|exact(conj Al Max)].
change(Yn(Yj t)stop);rewrite<-(Fin v R),<-End;exact Ptr.
Qed.
End TrackCache.
End QcVz.
Module QcW0.
Import QPD QcVb Qra QcP QCp.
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
Import Parameters SourceSemantics.
Import extra.
Import ListNotations.
Import Qjr QfZ QQ0 QblL QzM Qbg4 QbfU QyT QEb Qdl QD8 QbZ Q06 QEU QeA Qas QT QDz QU Qan QaF Qah Qtt QQ QbF QtJ Qnz Qac Qai QJ QbR Qab Qaj QcRP QP0 QlZ Qfb QoQ Qnu QY QN Qau Qc5 QG Qaz QcTn Qhr Qag Qa6 QnM Qd4 Qc1 QkH Qjp Qlh Qbd QaW Qaf.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Theorem YiVz sel ws kb input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log buf msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let builder:=BuilderKeyBuffer buf in let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in let Key:=fun u:S=>Ycp bs tx msg fence first u ca in reached QG.entry_call boot Yev d ->reached Yev d nonce s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YcU cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->YcU cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s t bs tx.
Proof.
intros D boot builder Tables Key Root Rd U P M I Addr K J Floor Call Time Seed.
assert(Map:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(YN _ _(proj1 Map)_ _ Root)as C.
assert(Origin:forall p u,reached Yev d p u ->FLOOKUP(globals u)YaF=FLOOKUP(globals(YcC boot))YaF).
{ intros p u Route.
assert(Stable:keeps_key YaF YsS Yev=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaf _ _(proj1 nibble_key_checked)_ _ _ _ C Stable Route)).
exact(Y3s input ctxt initial k d D Root). }
pose proof Seed as(_&i0&a0&l0& (_& (h0&_&_&_&_& (Ws&_)) &_) &_).
rewrite(proj2(Yaf _ _(proj1 ws_pointer_after_init)_ d _ s C(proj2 ws_pointer_after_init)Rd))in Ws.
destruct(Y7S input ctxt initial k d D Root)as(h_init&other&block&row&_&_&_&_&_&Work& (Other&_) &_).
rewrite Ws in Other;injection Other as<-.
destruct(YiRq input ctxt initial k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 I)J)as(High&Order&_&Before&After&_).
pose proof(YiKx s bs pl rows n bo arr tx log builder msg fence first I Order)as IxS.
pose proof(reached_trans _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->Yj g=Yj s ->Ya g(strlit "addr")ca ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Tables z/\Key z/\YcU cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s z bs tx).
{ intros g z val At E Arg Get.
pose proof(Yd0 s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
assert(Kg:Key g).
{ destruct K as[Sep|Created];[now left|right].
exact(Yca s g _ _ _ _ _ _(Ya0 s g _ _ _ _ _ E)Created). }
assert(Both:Tables z/\Ycb g z bs tx msg fence first/\ (forall a,YD msg 176 a ->memory z a=memory g a)).
{ destruct Kg as[Sep|Created].
- destruct(YP6 input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Visit U P L Arg Sep Floor Get ltac:(lia))as(New&Keep&Words);auto.
- destruct(YZU input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Visit U P L Arg Created Floor Get ltac:(lia))as(New&Keep&Words);auto. }
destruct Both as(New&Keep&Words).
split;[exact New|split].
- destruct Kg as[Sep|Created];[now left|right];exact(Yca g z _ _ _ _ _ _ Keep Created).
- destruct(pinned_frame cacheTag s g bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After E Seed)as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
pose proof(YiKx g bs pl rows n bo arr tx log builder msg fence first L Order)as Ig.
assert(Mode:account_key_phase true g tx ca/\ Yfv g bs ca \/Yfp g tx 8 20 ca/\Yfp g bs 72 20 ca).
{ destruct(YwL bs tx msg fence first g ca Kg(proj2(proj2 Ig)))as[SepKey|Res];[left|now right].
apply(Ygo g bs tx ca(proj2(proj2 Ig))).
destruct SepKey as[KeyLow|Upper];[exact(Yp0 g bs pl rows n bo arr tx log builder msg fence first ca Ig KeyLow)|now left]. }
destruct(Y8H input ctxt initial k lower Yev d g z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(YpT tx cacheTag)items ca val ws item kb D Origin Map Root(reached_trans _ _ _ _ _ _ Rd At)U P(conj Place Rows)Before After Floor Work Mode Arg Get ltac:(lia))as(Post&Next).
split;[split;[exact(Keep sel RT)|]|].
2:{ exact(Ych s g z bs tx(Yej s s g bs tx E(Yjc s bs tx)) (YVO input ctxt initial k g z val lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Get ltac:(lia)Floor(proj1 Ig)ca Mode Arg)). }
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))). }
unshelve epose proof(YggU s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Kz&Rz&Snap).
pose proof(Yq1 z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(Yca z u _ _ _ _ _ _(fun X H=>proj1(Yv4 z u _ _ _ _ _ hp top Frame X H))Created). }
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ destruct(proj1 journal_globals_fixed)as(StableJ&JK).
rewrite(proj2(Yaf _ _ JK _ _ _ _ C StableJ Path)), <-(proj2(Yaf _ _ JK _ _ _ _ C StableJ Rd));exact J. }
destruct(YiRq input ctxt initial k d _ u bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 New)Ju)as(_&_&Buf&_&_&Cap).
assert(Su:account_snapshot s u bs tx).
{ destruct Fresh as[Ptr Stop Al Span G Dom Byte Keep _].
refine(Ych s z u bs tx Snap(YiRh cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel z u hp Rz Ptr Dom Byte _)).
intros cell Start UpperBound;apply Keep;[pose proof(proj1 Work);lia|exact UpperBound]. }
assert(Bu:YcU cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct Fresh as[Ptr Stop Al Span G Dom Byte Keep _].
refine(YGn cacheTag z u hp top bs pl rows n bo arr tx log buf msg fence first ws kb sel Ptr Stop Al Span Dom Byte _ Before After _ Rz).
- intros key Q;apply G;cbn in Q;repeat destruct Q as[<-|Q];try contradiction;discriminate.
- intros cell Start UpperBound;apply Keep;[pose proof(proj1 Work);lia|exact UpperBound]. }
destruct Bu as(RT&item&address&inner& (Placed&Cache) &Gap0&JGap&Above&Rows&Sep).
assert(ReadTx:Ynu tx ca \/Yci u bs tx msg fence first ca).
{ destruct Ku as[[Older|Upper]|Owned];[left;left;lia|left;now right|now right]. }
pose proof New as(Rm&Idx&Floors&All).
destruct(YgyJ u last bs pl rows n bo arr tx log builder msg fence first v ca(path_mapped _ _ _ _ M At)Rm Idx Floors All Order Buf Before After Ju Cap A ReadTx Body)as(_&_&_&_&Move&_&Early).
assert(Gap:YpC log inner item).
{ intros b0 len c0 size[(-> & ->)|(q0&In0&Seg)]Cell.
- exact(JGap c0 size Cell).
- pose proof(proj1 Sep q0 In0 c0 size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
destruct(Yk9 u ws bs item(proj1 Cache)Placed)as(Base&Span).
destruct(YiV4 bs pl rows n bo arr tx log buf address msg fence first(YpT tx cacheTag)boot u last v ca inner ws item kb Map(reached_trans _ _ _ _ _ _ Root Path)Base Span Gap Order High After New Buf Rows Cache A(YBn _ _ _ _ _ _ _ Ku)Body)as(Slast&Rend&Cend).
split;[|exact(Yej s last t bs tx End(Ych s u last bs tx Su Slast))].
apply(pinned_frame cacheTag last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After End).
split;[exact(Move sel RT)|].
exists item,address,inner;refine(conj(conj _ Cend)(conj Gap0(conj JGap(conj Above(conj Rend Sep))))).
apply(Yhg u last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros cell Low Top;assert(Min:88<=w2n cell)by lia;exact(Early cell(conj Min Top)).
Qed.
Theorem YiW0 sel ws kb input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log buf msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let builder:=BuilderKeyBuffer buf in Ya1 boot ws ->w2n(YE bs)+64<=w2n log ->let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in let Key:=fun u:S=>Ycp bs tx msg fence first u ca in reached QG.entry_call boot Yz d ->reached Yz d nonce s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YcU cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->YcU cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s t bs tx.
Proof.
intros D boot builder Work High Tables Key Root Rd U P M I Addr K J Floor Call Time Seed.
pose proof(evaluate_decls_functions _ guestAst initial D:code boot=Yi)as C.
destruct dispatch_after_init_checked as(Closed&Base&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Base Bad Root)as(q&st&Q&Init&From).
pose proof(Yc7 Yeg _ _ _ _ C Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
exact(YiVz sel ws kb input ctxt initial k st s t ca lower bs pl rows n bo arr tx log buf msg fence first ret D Init(reached_trans _ _ _ _ _ _ From Rd)U P M I Addr K J Floor Call Time Seed).
Qed.
End TrackCache.
End QcW0.
Module QcW1.
Import QcW0 QcP Qra.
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
Import Qbt QWa QfZ Qvv Qdl QbZ QeA Qas QT QU Qkq Q0f QAn QcN1 QwB Q7K Qko QaF Qap Qbl QaE QaV Qsl QQ QbF Qf2 Qac Qai Qaq QJ QbR Qab Q8j QcTo QcRe Qy3 QcTz QcOs QlZ QcOt Qfz QY QN Qc5 SiteTracker QG Qaz.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YiW1 sel ws kb input ctxt s0 k lower(a u en o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->forall branch h root,(branch=gc_col/\root=gc_col \/branch=YcK/\root=before_mark Yp8 YcK) ->reached Yby en branch h ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) -> (exists child,YDQ h child msg) ->forall site args,YJ site(strlit "increment_nonce")args ->Yhc root h(Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "increment_nonce")args.
Proof.
intros D start builder Work High Before After U P Site R DRun Low M Fr Gap branch h root Kind At Journal(child&Packet)site args Here x p ls rt r z Route(Live&Bundle&Snap)Enter Body Fl.
split;[exact(YiLO input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site R DRun Low M Fr Gap branch h root Kind At Journal(ex_intro _ child Packet)site args Here x p ls rt r z Route Live Enter Body Fl)|].
destruct Live as(Bank&Quiet&Words&Ix&Pack).
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(reached_trans _ _ _ _ _ _ R At)as Rh.
pose proof(Y8 _ _ _ _ Route)as Reach.
pose proof(path_mapped _ _ _ _ Mh Reach)as Mx.
assert(Visit:reached Yz a p(set_locals ls(dec_clock x))).
{ destruct Kind as[(-> & ->)|(-> & ->)].
- exact(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Rh Reach) (YLW x site _ args p ls rt Here Enter)).
- exact(proj2(Ysk a u h x z Yp8 YcK site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)). }
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit DRun Body)as Bound.
assert(Time:lower<=clock z)by lia.
assert(Hit:exists hit,lreach(nonce_part hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route. }
destruct Hit as(hit&L).
pose proof Packet as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Act&_).
destruct(Yi9S h x child hit site args Mh Act L Here)as(Gas&Names& ->).
destruct(YiLN x child bs pl rows n bo arr tx log builder msg fence first(YiBJ h x child msg Packet Gas Names)Ix)as(Tables&Floor&sender&Sender&Key).
assert(J:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "journal")=Some(ValWord log)).
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj1 journal_globals_fixed));exact Journal. }
destruct Enter as(vs&Args&Lookup&_);rewrite(proj1 Mx)in Lookup;assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity);destruct(Yed _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->);cbn[QWa.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as<-.
all:destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all:try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YjH(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)nonce_evm_check _ _ Body ex eq_refl)].
all:set(c:=set_locals ls(dec_clock x))in*;pose proof(Yd0 x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;assert(Kc:Qdl.Ycp bs tx msg fence first c sender)by(destruct Key as[Sep|Created];[now left|right];exact(Yca x c _ _ _ _ _ _(QbZ.Ya0 x c _ _ _ _ _ eq_refl)Created)).
destruct(YiW0 cacheTag sel ws kb input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log buf msg fence first rv D Work High Site Visit U P Mx Tc Addr Kc J Floor Body Time(pinned_frame cacheTag x c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Bundle))as(Pin&Step).
exact(conj Pin(Ych a x z bs tx Snap(Ych x c z bs tx(Yej x x c bs tx eq_refl(Yjc x bs tx))Step))).
Qed.
Theorem YiW2 sel ws kb input ctxt s0 k lower(a u en o e t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->w2n rec+104<=w2n ev ->YJh a en ev bs tx msg fence first ->Ya en(strlit "contract_address")ca ->Yci en bs tx msg fence first ca ->YjZ en msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en ->evaluate(Yby,en)=(r,t) ->Yah r ->let Q:=Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in Q t \/exists m last,reached Yby en YcK m/\Q m/\evaluate(YcK,m)=(r,last) /\Yj t=Yj last/\ (exists child,YDQ m child msg) /\ (forall site args,YJ site(strlit "increment_nonce")args ->Yhc(before_mark Yp8 YcK)m Q site(strlit "increment_nonce")args).
Proof.
intros D start builder Work High Before After U P Site R Body Low M Gap Seed Arg Key Link Journal Init Run Flow Q.
pose proof Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&Lo&Hi&Aa&_).
assert(Sender:Y0n en ev bs tx msg fence first).
{ exists pl0,rows0,n0,bo0,arr0,log0,builder0,sp;do 10(split;[assumption|]);exact Aa. }
assert(Ready:forall w,reached Yby en Ygg w ->YiEK msg a w ev).
{ intros w At;exact(proj2(YiEM input ctxt s0 k lower a u en w ev bs tx msg fence first D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached Yby en branch h ->(branch=gc_col \/branch=YcK) ->exists child,YDQ h child msg).
{ intros branch h At Kind;refine(YiEJ msg input ctxt s0 k lower a u en h branch D U P Site R Body Low M At Kind _).
intros w s Hit Warm;exact(YiEL msg a w s ev(path_mapped _ _ _ _ M Hit)(Ready w Hit)Warm). }
pose proof(YiW1 sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first D Work High Before After U P Site R Body Low M Fr Gap)as Nonce.
destruct(YiSK cacheTag sel ws kb input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log buf msg fence first ca t r D Work Before After U P Site R Body Low M Gap Sender Arg Key Link Init(fun h At=>Nonce gc_col h gc_col(or_introl(conj eq_refl eq_refl))At Journal(Contract _ _ At(or_introl eq_refl)))Run Flow)as[Done|(m&last&Visit&Live&Tail&End)].
- now left.
- pose proof(Contract _ _ Visit(or_intror eq_refl))as Facts.
right;exists m,last;refine(conj Visit(conj Live(conj Tail(conj End(conj Facts _))))).
exact(Nonce YcK m _(or_intror(conj eq_refl eq_refl))Visit Journal Facts).
Qed.
End TrackCache.
End QcW1.
Module QcW2.
Import QcW0 QcP Qra.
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
Import QfZ QHf QcA Quw Qas QB4 Qji QkC Qlt Qqz QT QU Qkq Q2L Q0f QwB Q8U Qli Qaw Qko QaF Qap Qbl Qah QaE QaV QCw Qbo QaM QQ Qf2 Qac Qai QgV Qaq QJ QbR Qab Qaj QcRg Qy3 QcW1 QcOg QlZ Qfz QY QN Qkc SiteTracker QG Qaz QSe Qos.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation prefix:=(before_mark Yp8 YcK).
Lemma YiW3 sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first mark body site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a body h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YJ site(strlit "child_message")args ->Yhc(before_mark mark body)h(Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "child_message")args.
Proof.
intros D start builder Before After U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route(Live&Bundle&Snap)Enter Body Fl.
split;[exact(YiLQ input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first mark body site args D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Live Enter Body Fl)|].
destruct Live as(Ix&Quiet&Words&Idx&Pack).
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Y8 _ _ _ _ Route)as At.
destruct(Yg4 mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
pose proof(Yxt _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YdMo start a Yz lower site' x args Map(Qaw.Yaa _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs&_&Look&_);rewrite C in Look.
destruct(YI3(dec_clock x)vs p ls rt Look)as(-> &gas&bank&Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(Yh guestFn_child_message,set_locals ls(dec_clock x))C ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
pose proof Ga as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
destruct(YTT(set_locals ls(dec_clock x))z fp sp gas bank rv C Sp Fp Order Typed Body)as(region&Rlo&Rhi&Outside).
destruct(Yft x ev rec(proj1(proj1 Ix)))as(q&Q&_&Cap).
rewrite Sp in Q;injection Q as<-.
destruct(YPx(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m&_&_&_&Gm).
change(globals z=globals x|+ (strlit "scratch_ptr",ValWord m))in Gm.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(Keep:forall b,w2n b+8<=scratchStart ->memory z b=memory x b).
{ intros b L;apply Outside;left;lia. }
split;[|exact(Ych a x z bs tx Snap(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel x z Bundle Dom Byte Keep))].
apply(YiQz cacheTag x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After);[|exact Bundle].
refine(refund_trans x(set_locals ls(dec_clock x))z(YEd x(set_locals ls(dec_clock x))eq_refl) (refund_scratch _ _ _ _ Body _ Keep)).
intros key Diff;rewrite Gm,FLOOKUP_UPDATE;destruct(decide _)as[E|E];[exfalso;apply Diff;auto|reflexivity].
Qed.
Theorem YiW4 sel ws kb input ctxt s0 k lower(a u en o e t:S)ev rec r bs pl rows n bo arr tx log buf msg fence first ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby en ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped en ->w2n rec+104<=w2n ev ->YJh a en ev bs tx msg fence first ->Ya en(strlit "contract_address")ca ->Yci en bs tx msg fence first ca ->YjZ en msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel en ->evaluate(Yby,en)=(r,t) ->Yah r ->let Q:=Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in Q t \/exists h z w last v,reached Yby en YcK h/\Q h/\Yj t=Yj z/\ evaluate(YcK,h)=(r,z) /\reached YcK h YhP w/\Q w/\ evaluate(YhP,w)=(v,last) /\Yj t=Yj last/\ ((v=None/\r=Some(panSem.Return(ValWord(n2w 1)))) \/ (v=r/\exists err,r=Some(Exception(strlit "EvmErr")err))).
Proof.
intros D start Work High Before After U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow Q.
pose proof Seed as(_&_&_&_&_&_&_&_&Fr&_).
destruct(YiW2 cacheTag sel ws kb input ctxt s0 k lower a u en o e t ev rec r bs pl rows n bo arr tx log buf msg fence first ca D Work High Before After U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow)as[Done|(h&z&At&Bank&Rest&Exit&Info&Inc)];[now left|].
pose proof(path_mapped _ _ _ _ Me At)as Mh.
assert(Check:forall pre v,evaluate(prefix,h)=(v,pre) ->YaX v ->Q pre).
{ intros pre v Prefix Good.
refine(YiS8 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After h pre _ v YPf YiDm Mh Fr Gap Bank _ Prefix Good).
intros site f args Name Here;unfold YPf,YNK in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc site args Here).
- exact(YiW3 sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first Yp8 YcK site args D Before After U P Site(reached_trans _ _ _ _ _ _ R At)DRun Low Fr Gap Here). }
assert(Cases:evaluate(prefix,h)=(r,z) \/exists w last,caller_path Yp8(Seq YhP(panLang.Return(panLang.Const(n2w 1))))w YcK h/\ reached Yby en(Seq YhP(panLang.Return(panLang.Const(n2w 1))))w/\ evaluate(Seq YhP(panLang.Return(panLang.Const(n2w 1))),w)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(Yhh _ _ _ _ sc_cut _ _ _ _ _ At Rest)as(w&last&Path&Visit&_&Bind).
right;exists w,last;auto.
- exact(YDG _ _ _ sc_cut _ _ _ _ _ _ At Rest). }
destruct Cases as[Early|(w&last&Path&Visit&Bind)].
{ left;assert(Go:YaX r)by(destruct r;[exact Flow|exact Logic.I]).
exact(YiS3 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After z t Fr Gap(f_equal(@Yx HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Check z r Early Go)). }
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z' &Back&Final);rewrite Rest in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Iw:Q w).
{ destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
refine(YiS3 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After pre w Fr Gap(eq_sym Data)_ _(Check pre None Exec Logic.I)).
- rewrite Dom,(proj2 Mh),(proj2(path_mapped _ _ _ _ Me Visit));reflexivity.
- rewrite Byte,(reached_byte_order _ _ _ _ Visit),(reached_byte_order _ _ _ _ At);reflexivity. }
pose proof(reached_child _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ Path)(seq_left_run _ _ _))as Call.
right;exists h,z,w.
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Ret)|(_&Test)].
- exists m,None;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test _))))))).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(_<=?_)in Ret;injection Ret as<- <-;try contradiction Flow;split;[exact(eq_trans Exit Final)|left;auto].
- exists last,r;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test(conj(eq_trans Exit Final)_)))))))).
right;split;[reflexivity|].
destruct r as[[| | | |ret|tag err|evt]|];try contradiction.
+exfalso;exact(YiDn w last ret Test).
+change(tag=strlit "EvmErr")in Flow;subst tag;exists err;reflexivity.
Qed.
End TrackCache.
End QcW2.
Module QcW3.
Import Qra QcP.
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
Import alist.
Import extra.
Import Qlu Qbdc QCm QTg QbdJ QbdI QbdE QEF QcMM Qan Qap QbD QaE QcB QQ Qac Qfb QoQ QN Qae Qar Qad.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Packet.
Context(e:S) (ev rec bs pl rows n bo arr tx log msg fence first:word 64).
Variable ws kb buf:word 64.
Variable sel:word 64->N->Prop.
Variable watch:word 64.
Definition YiW5(x:S):= (((Ylt e x ev ev ev ev ev ev rec watch/\ (YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb sel/\QcP.account_snapshot e x bs tx)) /\ Yad x ev/\YZ x) /\record_words e x rec).
Lemma YiW6 second early:w2n rec<=w2n watch ->mapped e ->Yb5 e YcZ YcY YG ->w2n YG<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Y3T(creation_cut early second)e(YiW5).
Proof.
intros Level M Layout Floor Fe Gap Front Before After.
apply Ygai;[exact M|].
intros k size f args x hp en b ls rt val z Fill Visit I P Cap Bound Mem Gl D B Key Enter Run.
assert(Room:w2n hp+w2n size<=w2n(Yac hp size)).
{ destruct I as(((_&_) &_&h0&fp&sp& (Hp&_) &_&Top&_) &_).
unfold Yn in P;rewrite Hp in P;injection P as ->;apply Bound;exact Top. }
enough(Out:fresh_output x z hp(Yac hp size)).
{ destruct I as((((_&Cell) &Ix&Snap) &Buf&Ga) &Words).
destruct(YgZh x z hp _ ev rec Out Fe Gap e watch Level Cell Buf Ga)as(Cz&Bz&Az&Wz).
assert(Iz:YcU cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct Out as[H T Al Span G Dom Byte Keep High].
refine(YGn cacheTag x z hp _ bs pl rows n bo arr tx log buf msg fence first ws kb sel H T Al Span Dom Byte _ Before After _ Ix).
- intros key A;apply G;cbn in A;repeat destruct A as[<-|A];try contradiction;discriminate.
- intros q Lo End;apply Keep;lia. }
assert(Empty:Qlu.Yfz e z ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
assert(Sz:QcP.account_snapshot e z bs tx).
{ destruct Out as[H T Al Span G Dom Byte Keep High].
refine(Ych e x z bs tx Snap(YiRh cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel x z hp Ix H Dom Byte _)).
intros q Lo End;apply Keep;lia. }
refine(conj(conj(conj(conj Empty Cz)(conj Iz Sz))(conj Bz Az))_).
intros i L;exact(eq_trans(Wz i L)(Words i L)). }
pose proof(path_mapped _ _ _ _ M Visit)as Me.
pose proof(YgbW e en second _ M Layout(YgaX early second e en f args Visit))as ScratchE.
destruct(Ygal en k size f args hp b ls rt(proj1 Me)Fill Key Enter)as(Kind&Dest).
set(entry:=set_locals ls(dec_clock en))in*.
refine(Ygaj x entry z hp size b val P Cap Room Mem Gl D B Run _).
assert(Ptr:Yn entry(Yac hp size)).
{ change(Yn en(Yac hp size));unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct Kind as[(-> &_& ->)|(-> & [(_& ->)|(_& ->)])].
- refine(Ygak entry z hp val(proj1 Me)Dest _ Run).
change(w2n hp+32<=w2n(Yac hp(n2w 32)))in Room.
change(w2n Yy)with scratchStart in Cap;lia.
- exact(Yi6r entry z hp(Yac hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yac;apply aligned_align)Room Cap Dest Run).
- exact(Yi6s entry z hp(Yac hp(n2w 24))val Me ScratchE Ptr ltac:(unfold Yac;apply aligned_align)Room Cap Dest Run).
Qed.
End Packet.
End TrackCache.
End QcW3.
Module QcW4.
Import Qra QcP QPD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qlu QBv QEb Qdl Qas QZ QT QcMG QcMF QcML QcMP QoG Qan QaF Qaa Qap Qah QaE Qf8 Q6b Qql Qsl QQ Qba QtJ Qnz Qac QQH QWL Qai Qaq QJ QbK QbR QcW3 QP0 QcPe QlZ Qnu QY QN Qkc QG Qak.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiW7 sel q ws kb input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh guestFn_op_create)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yaj bs tx ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->w2n rec<=w2n q ->YJ site(strlit "get_account")args ->YcR(creation_prefix false)e(YiW5 cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q)site(strlit "get_account")args.
Proof.
intros D start builder Work Before After U P Site Rd DRun Low M Fr Gap Floor Order(Ie& (Idx&Target) &_)Level Here x p ls rt r z At((((_&Cell) &Seed&Snap) &Buf&Ga) &Words)Enter Body Fl.
assert(Ix:rjbL x ev rec x)by exact(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Iz:rjbL x ev rec z).
{ refine(Yi4Q input ctxt s0 k lower a u e x ev rec YjM(Yh guestFn_op_create)site args D U P Site Rd DRun Low Fr Gap Here _ x p ls rt r z At Ix Enter Body Fl).
intros x' p' ls' rt' At' Enter'.
exact(Yi6P start e x' ev rec bs pl rows n bo arr tx log builder msg fence first site args p' ls' rt' C Root M Fr Gap Ie Idx Target At' Here Enter'). }
destruct(Ysk a u e x z YjM(Yh guestFn_op_create)site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Time&Rp).
destruct(Yi6p start e x ev rec bs pl rows n bo arr tx log builder msg fence first site args p ls rt C Root M Fr Gap Ie Idx Target At Here Enter)as(key&Addr&Key&Phase).
destruct(Yi6O start e x ev rec site args C Root M Fr Gap Ie At Here)as(((Dom&Byte&Keys&Writes) &Slot) &V).
pose proof(proj1(proj1(proj1(proj1 Ie))))as Ev.
assert(SameEv:FLOOKUP(globals x)(strlit "ev")=FLOOKUP(globals e)(strlit "ev"))by exact(eq_trans V(eq_sym Ev)).
pose proof(proj2(YFQ ev bs pl rows n bo arr tx log builder msg fence first e x(conj Ev Idx)Keys SameEv Dom Byte(fun a A=>Writes a(or_introl A))))as Index.
destruct Enter as(vs&_&L&_);pose proof L as Lg;rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YpA(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(YiX x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
destruct(Yft x ev rec(proj1(proj1 Ix)))as(sp&Sp&Lo&Hi).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory c q).
{ intros qq B;exact(YKL input ctxt s0 k c z rv qq sp lower bs pl rows n bo arr tx log builder msg fence first D Into(proj1 Ic)key Phase Addr Sp ltac:(lia)ltac:(lia)U P Body Time). }
assert(Empty:Yfz e z ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
destruct Iz as((Sz&_) &Bz&Az).
refine(conj(conj(conj(conj Empty(conj Sz(conj _(eq_trans(High q Level)(proj2(proj2 Cell))))))_)(conj Bz Az))_).
- assert(Same:forall i,i=8 \/i=232 ->Yl z ev i=Yl x ev i).
{ intros i I;apply High.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite Same in E,F by auto;exact(proj1(proj2 Cell)base cap E F).
- destruct(pinned_frame cacheTag x c bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Seed)as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Mode:account_key_phase true c tx key/\ Yfv c bs key \/Yfp c tx 8 20 key/\Yfp c bs 72 20 key).
{ destruct(YwL bs tx msg fence first c key Key(proj2(proj2 Ic)))as[SepKey|New];[left|now right].
apply(Ygo c bs tx key(proj2(proj2 Ic))).
destruct SepKey as[KeyLow|UpperKey];[exact(Yp0 c bs pl rows n bo arr tx log builder msg fence first key Ic KeyLow)|now left]. }
destruct(YiRp input ctxt s0 k lower a c z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(YpT tx cacheTag)items key rv ws item kb D M0 Site Rp U P(conj Place Rows)Before After Floor Work Mode Addr Body Time)as(Post&Next).
split.
2:{ exact(Ych e x z bs tx Snap(Ych x c z bs tx(Yej x x c bs tx eq_refl(Yjc x bs tx)) (YVO input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first D Into U P Body Time Floor(proj1 Ic)key Mode Addr))). }
split.
+exact(proj1(YiGO sel input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first D Into U P Body Time Floor key(YwL bs tx msg fence first c key Key(proj2(proj2 Ic)))Addr Ic sel RT)).
+exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
- intros i L0;rewrite<-(Words i L0);apply High.
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.
End TrackCache.
End QcW4.
Module QcW5.
Import Qra QcP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlu QCm QBv QbcG QbdE Qdl QL7 Qas QcMP Qli Qaw QdX QdM Qan QaF Qap QbD Qah QaE QaV Qfp QbFL QcB Q6b Qbo QrE Qpf Qql QQ Qba Qbu Qac Qai Qaq QJ QbR Qab Qaj QYe QcRJ QcW4 QcW3 QlZ QyE QcRI Qfb Qsv QY QN QG QpF Qar Qa7.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma expand_create_bundle sel ws kb(start e x z:S)site ev rec args p ls rt r q bs pl rows n bo arr tx log msg fence first buf:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec q ->YiW5 cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q x ->QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YiW5 cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q z.
Proof.
intros Before After Cs Root Here Mx Fr Gap Clear((((_&Cell) &Bundle&Snap) &Buf&Ga) &Words)Enter Body Fl.
assert(I:rjbL x ev rec x)by exact(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buf Ga)).
destruct(YiKf start x z e site ev rec args p ls rt r q Cs Root Here Mx Fr Gap Clear(conj Cell(conj Buf Ga))Enter Body Fl)as(Cz&Bz&Az).
pose proof(YiKh start x z site ev rec args p ls rt r Cs Root Here Mx Fr Gap I Enter Body Fl)as Wz.
destruct(YiVj x ev rec 88 Fr Gap(proj1 Cell)eq_refl)as(_&_&_&_&Slot).
assert(Id:Yfz x x bs tx msg fence first).
{ intros own R;exists own;split;auto. }
destruct(YiVp cacheTag start x z x ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel site args p ls rt r Cs Root Here Mx Fr Gap Enter Body Fl Before After(conj(conj(conj(conj Id Slot)(conj Bundle(fun _ _=>eq_refl)))(conj Buf Ga))(fun _ _=>eq_refl)))as((((_&Stored&_) &_) &_) &Step).
assert(Empty:Yfz e z ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
exact(conj(conj(conj(conj Empty Cz)(conj Stored(Ych e x z bs tx Snap Step)))(conj Bz Az))(fun i L=>eq_trans(Wz i L)(Words i L))).
Qed.
Lemma YiW8 sel ws kb input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YcU cacheTag e bs pl rows n bo arr tx log buf msg fence first ws kb sel ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfB d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yaj bs tx ->Yb5 e YcZ YcY YG ->sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaX r ->forall q,Ye0 ev rec q ->Yfq ev rec q ->cellP e ev rec q(memory e q) ->YiW5 cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q pre.
Proof.
intros D start builder Work Front Before After Bundle U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow q Clear Hand Cell.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(reached_trans _ _ _ _ _ _ Site Rd)as Root.
pose proof(proj1(proj2(proj2 Clear)))as Level.
set(Layout:=fun x:S=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb sel/\QcP.account_snapshot e x bs tx).
assert(Shift:forall x z,Ypn x z ev ->Layout x ->Layout z).
{ intros x z D0(Old&Snap);split.
- exact(YtI cacheTag x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(proj1 D0)Old).
- destruct D0 as((_&Dom&Byte&Below) &_).
exact(Ych e x z bs tx Snap(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel x z Old Dom Byte Below)). }
refine(YgaY e ev ev ev ev ev ev rec q Fr Gap Clear Hand Layout Shift e false d M _(YiW6 cacheTag e ev rec bs pl rows n bo arr tx log msg fence first ws kb buf sel q d false Level M Scratch Floor Fr Gap Front Before After)e r pre(reached_root _ _)_ Run Flow).
- intros site f args[->|(-> & ->)]Here.
+intros x p ls rt rr z At I Enter Body Fl.
destruct(Yg4 YjM _ _ _ _ _ _ _ _ Root At Here)as(w&V&Hw).
exact(expand_create_bundle sel ws kb start e x z w ev rec args p ls rt rr q bs pl rows n bo arr tx log msg fence first buf Before After C V Hw(path_mapped _ _ _ _ M At)Fr Gap Clear I Enter Body Fl).
+exact(YiW7 cacheTag sel q ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf site args D Work Before After U P Site Rd DRun Low M Fr Gap Floor Order Seed Level Here).
- destruct Seed as((_&Buf&Ga) & (Ix&_) &_).
assert(Empty:Yfz e e ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
exact(conj(conj(conj(conj Empty Cell)(conj Bundle(Yjc e bs tx)))(conj Buf Ga)) (fun _ _=>eq_refl)).
Qed.
Lemma YiW9 sel ws kb root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first buf d:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YcU cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfB d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yj e=Yj a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->Yad a ev ->YfM a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaX r ->YcU cacheTag pre bs pl rows n bo arr tx log buf msg fence first ws kb sel/\QcP.account_snapshot a pre bs tx.
Proof.
intros D start builder Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb(Floor&Order&Ix&_)Target pre r Run Flow.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity. }
pose proof(YG8 start a Yz M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
assert(ScratchE:Yb5 e YcZ YcY YG).
{ unfold Yb5;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
assert(Seed:sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e).
{ exact(conj I(conj(conj(Yfg a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (Yfh bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))). }
destruct(YkK e ev rec 112 Fr Gap(proj1(proj1 I))eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qa7.YdI in Alias;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(YiW8 sel ws kb input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d D Work Front Before After(pinned_frame cacheTag a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ea Bundle)U P Site Handler Body Low Me Fr Gap Floor Order ScratchE Seed pre r Run Flow _ Cls Hand Cell)as(((_&Stored&Snap) &_) &_).
exact(conj Stored(Ych a e pre bs tx(Yej a a e bs tx Ea(Yjc a bs tx))Snap)).
Qed.
End TrackCache.
End QcW5.
Module QcW6.
Import QcP Qra.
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
Import QXZ QfZ Qyi QGR Qdl QEF QHf Qas QZ QU Qkq Q8V Q0f QVx QwB QdM Qko Qan QaF QbD Qah QGj QaE QaV Qfp QRF Qbo Qs4 QrE Qpf QQ Qbu Qac Qai Qct QJ QbR Qab Qaj Q91 QcRM Qy3 QcW2 Q1j QcW5 Qru QlZ Qzi Q4P Qfb Qey QY QN QG Qaz QpF Qar.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Lemma YiWA sel ws kb root stack tail l input ctxt s0 k lower(a u e t:S)ev rec bs pl rows n bo arr tx log msg fence first buf d r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YcU cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->w2n(YE bs)+64<=w2n log ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(YfB d)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yj e=Yj a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->Yad a ev ->YfM a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->YKs d e ev rec ->evaluate(YfB d,e)=(r,t) ->Yah r -> (forall en,reached(YfB d)e Yby en ->YJh a en ev bs tx msg fence first/\ exists ca,Ya en(strlit "contract_address")ca/\Yci en bs tx msg fence first ca/\YjZ en msg 152) -> (forall w last v,reached Yz a YhP w ->Yrg cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->Yu0 w msg ->evaluate(YhP,w)=(v,last) -> (v=None \/exists err,v=Some(Exception(strlit "EvmErr")err)) ->YcU cacheTag last bs pl rows n bo arr tx log buf msg fence first ws kb sel/\QcP.account_snapshot w last bs tx) ->YcU cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel/\QcP.account_snapshot a t bs tx.
Proof.
intros D start builder Work Front Before After Bundle High Journal U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain(_&_&Setup)Run Flow Sender Child.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YiW9 cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first buf d D Work Front Before After Bundle U P Site Handler Body Low Ea Nest X Arena Pb Layout Target)as EarlyB.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Handler))as Me.
pose proof(YiKm root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain)as Prefix.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(YRt e t d r Me Shape Run)as[(ex&Early)|(pre&caller&ls&rt&mid&Pre&Data&Path&Enter&At&Outcome)].
- exact(EarlyB t _ Early eq_refl).
- destruct(Prefix pre None Pre Logic.I)as(Fields&Cells&Words&Ix&Pass).
set(en:=set_locals ls(dec_clock caller))in*.
destruct(YVN d e en(proj1 Me)At)as(z&Exec&Eq).
rewrite Pre in Exec;injection Exec as<-.
assert(C:YOc a en ev).
{ intros c q Fr0 Gap0 Cl Hand Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yx HostMemory.HostMemory)Eq)(Cells c q Fr0 Gap0 Cl Hand Cell)). }
assert(W:record_words e en rec).
{ intros i Hi;unfold Yl;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
pose proof(Yfg pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)as Index.
pose proof(YiS a pre en _ _ _ _ _ _ Pass(Ypf pre en _ _ _ _ _ _ Eq))as Pn.
destruct(EarlyB pre None Pre Logic.I)as(Bpre&Spre).
pose proof(pinned_frame cacheTag pre en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Bpre)as Ben.
pose proof(Yej a pre en bs tx Eq Spre)as Sen.
assert(Step:forall rr,evaluate(Yby,en)=(rr,mid) ->Yah rr -> (YcU cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws kb sel/\QcP.account_snapshot a mid bs tx) /\ (Ya9 mid ev rec \/ (rr=Some(panSem.Return(ValWord(n2w 1))) \/exists ex,rr=Some(Exception(strlit "EvmErr")ex)))).
{ intros rr BodyRun Good.
destruct(Setup pre None Pre Logic.I)as((Banks&Buffer&_) &Entry).
assert(Init:YsK a e e ev rec bs pl rows n bo arr tx log builder msg fence first en).
{ refine(conj(Yho e pre en ev rec Eq(conj Banks Buffer))(conj _(conj W(conj Index Pn)))).
intros c q Fr0 G Cl Hand _;exact(C c q Fr0 G Cl Hand). }
destruct(Sender en At)as(Seed&ca&Arg&Key&Link).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(reached_trans _ _ _ _ _ _ Handler At)as Rh.
destruct(YiW4 cacheTag sel ws kb input ctxt s0 k lower a u en e e mid ev rec rr bs pl rows n bo arr tx log buf msg fence first ca D Work High Before After U P Site Rh Body Low Men Gap Seed Arg Key Link Journal(conj Init(conj Ben Sen))BodyRun Good)as[(((((St&_) &_) &_) &_) &Done)|(h&z&w&last&v&V&Live&Zframe&Rest&Call&Iw&Test&Exit&Cases)].
{ exact(conj Done(or_introl St)). }
assert(F:YrA rr).
{ destruct Cases as[(_&Ret)|(_&Err)];[left;eexists;exact Ret|now right]. }
pose proof(YiEX input ctxt s0 k lower a u en h w z ev rec rr bs tx msg fence first ca D U P Site Rh Body Low Men Gap Seed Arg Key Link V(proj1(proj1(proj1(proj1 Live))))Call Rest F)as Launch.
split;[|right;destruct Cases as[(_&Ret)|(_&Err)];auto].
assert(ChildCase:v=None \/exists ex,v=Some(Exception(strlit "EvmErr")ex)).
{ destruct Cases as[(-> &_)|(-> &Err)];auto. }
destruct(Child w last v(reached_trans _ _ _ _ _ _ Rh(reached_trans _ _ _ _ _ _ V Call))Iw Launch Test ChildCase)as(Blast&StepChild).
exact(conj(pinned_frame cacheTag last mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Exit Blast) (Yej a last mid bs tx Exit(Ych a w last bs tx(proj2(proj2 Iw))StepChild))). }
destruct Outcome as[(err& -> &Throw&Back)|(val&w&Call&Tail&Back)].
+destruct(Step _ Throw eq_refl)as((Pin&Snap) &_).
exact(conj(pinned_frame cacheTag mid t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back Pin) (Yej a mid t bs tx Back Snap)).
+set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in*.
assert(F:Yj post=Yj mid)by exact(QVx.frame_set_var mid _ val _).
assert(Out:YcU cacheTag w bs pl rows n bo arr tx log buf msg fence first ws kb sel/\QcP.account_snapshot a w bs tx).
2:{ exact(conj(pinned_frame cacheTag w t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Back(proj1 Out)) (Yej a w t bs tx Back(proj2 Out))). }
destruct(Step _ Call Logic.I)as((Bmid&Smid) &Alt).
pose proof(Yej a mid post bs tx F Smid)as Spost.
pose proof(pinned_frame cacheTag mid post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After F Bmid)as Bpost.
destruct Alt as[St|[E|(ex&E)]].
*assert(Mp:mapped post)by exact(YI _ _ _ _ Call(path_mapped _ _ _ _ Me At)).
assert(Go:YaX r)by(destruct r;[exact Flow|exact Logic.I]).
pose proof(refund_stack _ post w ev rec 1 _ started_tail_checked Mp Fr(YiU mid post ev rec(f_equal(@Yx HostMemory.HostMemory)F)St)Tail Go)as Refund.
exact(conj(YiQz cacheTag post w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Refund Bpost) (Ych a post w bs tx Spost(YiRi cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel post w Bpost Refund))).
*injection E as H;subst val.
assert(Hs:Ya post(strlit "started")(n2w 1))by(unfold Ya,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y2x post w _ Hs Tail)as(ret& ->).
split;[|exact(Yej a post w bs tx ltac:(rewrite(QGj.started_skip post w ret Hs Tail);reflexivity)Spost)].
exact(pinned_frame cacheTag post w _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After ltac:(rewrite(QGj.started_skip post w ret Hs Tail);reflexivity)Bpost).
*discriminate E.
Qed.
End TrackCache.
End QcW6.
Module QIC.
Import Qra QcP.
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
Import QCi QbfL Qxd QDs QbnU Qas Qci Qag Qca Qaw QcK Qan Qap QaG Qah Qce QaE QhB QQ Qf5 QXv QdI Qaf Qaq QJ QbK Qfb QoQ QY QN Qc5 QG Qj9.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(buf kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>You pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yzd pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Lemma YiWB input ctxt s0 k(p:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YF p child ->YH child ->sourceBase<=w2n bs ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->forall site args,YJ site(strlit "run_precompile")args ->YcR prologue p(fun u=>(Ready u/\Step u) /\account_snapshot p u bs tx)site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Low Front Before After site args Here x b ls rt r y At((Init&Old) &Snap)Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YN _ _(proj1 M)_ _ Root)as Cp.
pose proof(YN _ _ Cp _ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=Yia)by(rewrite(Qca.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&Bs&_).
destruct(Y1W x y(strlit "run_precompile")args Yia ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(stop&End&Span).
assert(Range:YgZ en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(Yaa _ _ _ D)as Base.
assert(Pure:Yg8 Yia=true)by(vm_compute;reflexivity).
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base) (Yia,en)Hit Pure _ _ Run(Y3f r Flow)(N.le_0_l _)Range)as(other&Ptr' &_&_&Align).
rewrite End in Ptr';injection Ptr' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a Above Below.
destruct Old as(_&item&address&inner& (_&Cache) &_).
destruct(proj1 Cache)as(_&_&_&_&_&World&_).
exact(Ygy4 input ctxt s0 k p en child ws hp a r y D Root Visit A Fr Front World Ptr Lim Above Below Run Flow).
}
split;[|exact(Ych p x y bs tx Snap(YiRh cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y hp Old Ptr Dom Byte Keep))].
split.
- exact(Ygg8 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Root Ev Fr Low site args Here x Yia ls rt r y At Init Enter Run Flow).
- refine(YGn cacheTag x y hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr End Align Span Dom Byte _ Before After Keep Old).
+intros key I0.
pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check.
apply andb_true_iff in Check as[Pair B];apply andb_true_iff in Pair as[Cl _].
exact(Yao _ _ Cl(Yia,en)C B _ _ Run).
Qed.
End Prologue.
End TrackCache.
End QIC.
Module QID.
Import Qra QcP.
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
Import QCi QbXb QbXd Qxd QbfG QDs QbfI Qas Qgu QT Qag Qca QcK Qil Qaa Qap QiK QaG Qah QaE QaV QQ Qac QdF QjF QAP QdI QbCI Qaf Qaq QJ QbK Qaj Qfb Qsv QoQ Q0S QY QN Qc5 QG Qj9.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(buf kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>You pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yzd pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Lemma YiWC input ctxt s0 k(x y:S)child floor rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->YH child ->YF x child ->scratchStart<=w2n floor ->Yhy x child floor ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ready x ->Step x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Step y/\account_snapshot x y bs tx.
Proof.
intros D start M Reach Fr Ev Lo Fresh Before After Init Old Run.
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Ptr&Al&Lim&_).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(YgNP x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a).
{ intros a _ Low.
refine(Y1s input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Low _ Run).
destruct Fresh as(l&data&L&Fit&Hi&Slot&Data&Count&Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap))_)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i&I& ->)|Band];[rewrite Yq by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
}
split;[|exact(YiRh cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y hp Old Ptr Dom Byte Keep)].
refine(YGn cacheTag x y hp top bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr Stop Align Span Dom Byte _ Before After Keep Old).
- intros key I0.
pose proof(proj1(forallb_forall _ _)storage_global_check key I0)as Check.
apply andb_true_iff in Check as[Pair _];apply andb_true_iff in Pair as[C B].
exact(Yao _ _ C(Yh guestFn_emit_transfer_log,x)(proj1 Mx)B _ _ Run).
Qed.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Local Abbreviation Both:=(fun x:S=>Ready x/\Step x).
Lemma YiWD(x y:S):Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Both x ->Both y.
Proof.
intros E D B(Init&Old);split.
- exact(Ygg4 pre bs pl rows n bo arr tx log builder msg fence first x y E D B Init).
- apply(YtI cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After);[|exact Old].
exact(conj(f_equal snd E)(conj D(conj B(fun a _=>f_equal(fun p=>fst p a)E)))).
Qed.
Lemma YiWE input ctxt s0 k(p z:S)child floor lower r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YF p child ->YH child ->scratchStart<=w2n floor ->Yhy p child floor -> (forall w,w2n floor<w2n w ->YxS p w) ->Both p ->evaluate(prologue,p)=(r,z) ->Yah r ->lower<=clock z -> (forall site s args body ls rt,reached prologue p site s ->YJ site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Both t/\account_snapshot p t bs tx) -> (forall site args,YJ site(strlit "run_precompile")args ->YcR prologue p(fun u=>Both u/\account_snapshot p u bs tx)site(strlit "run_precompile")args) ->Both z/\account_snapshot p z bs tx.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof Ygg3 as Check.
set(Tracked:=fun u=>Both u/\account_snapshot p u bs tx).
assert(Data:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Tracked x ->Tracked y).
{ intros x y Eq Dom Byte(Ix&Sx);split;[exact(YiWD x y Eq Dom Byte Ix)|].
exact(Ych p x y bs tx Sx(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y(proj2 Ix)Dom Byte(fun a _=>f_equal(fun d=>fst d a)Eq))). }
refine(YvW prologue p Tracked Data YIC _ Mp _ Check p r z(reached_root _ _)(conj Init(Yjc p bs tx))Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(Y5T f Name)as[->|[->| ->]].
- intros x b ls rt v y At _ Enter Body Good;exact(Move site x args b ls rt At Here Enter v y Body Good).
- exact(Precompile site args Here).
- intros x b ls rt v y At(Prev&Sx)Enter Body Good.
assert(F:Yhy x child floor).
{ apply(YuF p x child floor Fr Fresh).
intros w Later.
refine(YZn input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YN _ _(proj1 Mp)_ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(YcD x y(strlit "emit_transfer_log")args b ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(B:b=Yh guestFn_emit_transfer_log)by(rewrite(Qca.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
pose proof(YR5 pre bs pl rows n bo arr tx log builder msg fence first x(set_locals ls(dec_clock x))eq_refl(proj1 Prev))as TablesX.
destruct(YiWC input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M(reached_trans _ _ _ _ _ _ Root Visit)Fr A Lo F Before After TablesX(proj2(YiWD x(set_locals ls(dec_clock x))eq_refl eq_refl eq_refl Prev))Body)as(Pin&Snap).
split;[split;[|exact Pin]|].
+exact(Ygg0 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M(reached_trans _ _ _ _ _ _ Root Visit)Fr A Lo F TablesX Body).
+exact(Ych p x y bs tx Sx(Ych x(set_locals ls(dec_clock x))y bs tx(Yej x x(set_locals ls(dec_clock x))bs tx eq_refl(Yjc x bs tx))Snap)).
Qed.
End Prologue.
End TrackCache.
End QID.
Module QIz.
Import Qra QcP.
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
Import Qhr QT Qag QgH Qh6 Qcu Qaa QbQ Qap QaG QaE QbP QaV QQ QdI QJ Qab QlZ Qfb Qsv QoQ QtD QN QbB4 Qk1 QA9 Qae.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(bs pl rows n bo arr tx log buf msg fence first kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation Step:=(fun x:S=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Local Lemma paid_start_frame(x y:S):Yj y=Yj x ->Step x ->Step y.
Proof. exact(pinned_frame cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After). Qed.
Lemma YiWF(s t:S)ev rec ret:mapped s ->empty_word s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev -> (forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yj en=Yj s ->evaluate(prologue,en)=(r,z) ->Yah r ->Step z/\account_snapshot en z bs tx) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Step t/\account_snapshot s t bs tx.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(YW9 _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yao _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yao _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Step before/\account_snapshot s before bs tx).
{ destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
destruct(Keep en z _ Site Entry B Logic.I)as(Pin&Snap).
exact(conj(paid_start_frame z before S0 Pin) (Yej s z before bs tx S0(Ych s en z bs tx(Yej s s en bs tx Entry(Yjc s bs tx))Snap))).
- destruct(Yiv handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact S0.
assert(Mst:mapped st)by(change(mapped(Yj st));rewrite Hst;exact(YI _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(Yj st));rewrite Hst;change(YiN z(strlit "evm_empty")).
refine(Yuv _ en z _ _ _ B);change(empty_word(Yj en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(Yvn st u ev rec err rv Mst Em V Fr R Lo Gap Loc Hand)as(Keys&Words).
destruct(YNU st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
destruct(evaluate_invariants _ _ _ _ Hand)as(D&_&Byte&_).
destruct(Keep en z _ Site Entry B eq_refl)as(Pin&Snap).
pose proof(paid_start_frame z st Hst Pin)as Init.
pose proof(proj1 Init)as(hp&old&fresh&warm&H&Al&Lim&_).
assert(Hu:Yn u hp)by(unfold Yn;rewrite Keys by(left;reflexivity);exact H).
split.
2:{ refine(Yej s u before bs tx Res(Ych s st u bs tx(Yej s z st bs tx Hst(Ych s en z bs tx(Yej s s en bs tx Entry(Yjc s bs tx))Snap)) (YiRh cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X st u hp Init H D Byte _))).
intros q Low Bound;apply Words;change(w2n hp<=scratchStart)in Lim;lia. }
apply(paid_start_frame u before Res).
refine(YGn cacheTag st u hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X H Hu Al(conj(N.le_refl _)Lim)D Byte _ Before After _ Init).
+intros key[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]].
4:exact(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_frame_exception,st)(proj1 Mst)eq_refl _ _ Hand).
4:exact(Keys _(or_intror(or_introl eq_refl))).
4:exact(Keys _(or_intror(or_intror(or_introl eq_refl)))).
all:set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt"));refine(Yao _ allow _((Yh guestFn_frame_exception),st)(proj1 Mst)_ _ _ Hand);vm_compute;reflexivity.
+intros q Low Bound;apply Words;change(w2n hp<=scratchStart)in Lim;lia. }
destruct Pre as(R&Prev&Snap).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Byte&_).
destruct(YLE _ _ _ _ R Tail)as(G&W).
assert(Low:forall a,w2n a+8<=scratchStart ->memory last a=memory before a).
{ intros a Bound;destruct W as[->|(_&Safe)];[reflexivity|apply Safe].
intro E;subst a;rewrite Yq in Bound by(pose proof(w2n_lt ev);lia);lia.
}
split;[|exact(Yej s last t bs tx End(Ych s before last bs tx Snap(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X before last Prev D Byte Low)))].
apply(paid_start_frame last t End).
apply(YtI cacheTag before last bs pl rows n bo arr tx log buf msg fence first ws kb X Before After);[|exact Prev].
exact(conj G(conj D(conj Byte Low))).
Qed.
End Prologue.
End TrackCache.
End QIz.
Module QIK.
Import QcP Qra.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QBo Qdp QfZ QzM QGJ QbZ QDl QfK QeA Qas QZ QT Qag Qaw QcK Qap Qbk QaW QaG Qah Qa6 QmG QaE QvZ Qcd Qbd QaV QQ QbF Qba Qac Qai Qbr Qdf QdF QdI QyB Qaf Qaq Qsi QJ QbR QEp QY QaR QN Qau Qc5 QG Qaz Qbz QlS QCp.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Abbreviation move:= (Yh guestFn_move_ether).
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
  Theorem YiWG buf ws X kb input ctxt s0 k lower en r fin ev msg bs pl rows n bo arr tx log anchor fence first sender recipient:let builder:=BuilderKeyBuffer buf in let Step:=fun y=>YcU cacheTag y bs pl rows n bo arr tx log buf anchor fence first ws kb X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start prologue en ->Ya1 start ws ->Step en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->YF en ev ->YH ev ->Yl en ev 112=panSem.Word msg ->Ybu en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yl en msg 16=panSem.Word sender ->Yl en msg 32=panSem.Word recipient -> (Ycv bs sender \/YgS en bs tx anchor fence first sender) -> (Ycv bs recipient \/YgS en bs tx anchor fence first recipient) ->forall site s args body ls rt,reached prologue en site s ->YJ site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Y7 t bs tx anchor fence first X ->Step t/\account_snapshot en t bs tx.
Proof.
intros builder Step D start U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.Qsi.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Good Qdp.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YyF input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YDq input ctxt s0 k st D Init)as(sk&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(Yyj start st M(Yaa _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply Yk3;lia).
assert(Order:Yaj block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yaf _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite(proj2(Yaf _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0090.QGJ.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(YXB en s site args body ls rt ev msg sender recipient Me Visit Here Ev(Ycr en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
destruct(YcD s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in*.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yd0 en m block pl rows n bo arr tx j builder anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya7 _ _ _ _ _ _ _ _ Move Whole Run)).
pose proof(Yrx en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
assert(Preserve:Ycb en m block tx anchor fence first)by(intros O V;exact(proj1(proj2 Pre O V))).
assert(Lift:forall key,Ycv block key \/YgS en block tx anchor fence first key ->Ycv block key \/YgS m block tx anchor fence first key).
{ intros key[K|K];[now left|right;exact(YmF en m _ _ _ _ _ _ Preserve K)]. }
intro Rt.
assert(Input:YcU cacheTag m block pl rows n bo arr tx j buf anchor fence first ws kb X).
{ apply(YtI cacheTag en m block pl rows n bo arr tx j buf anchor fence first ws kb X Before BeforeTx);[|exact Old].
exact(conj G(conj Dom(conj(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same)))). }
destruct Input as(_&item&address&inner&Place&Gap0&JGap&High&Rows&Sep).
assert(Gap:YpC j inner item).
{ intros b0 len c size[(-> & ->)|(q0&I&Seg)]Cell.
- exact(JGap c size Cell).
- pose proof(proj1 Sep q0 I c size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
destruct(YiV6 input ctxt s0 k ws item inner m t v lower buf address(YpT tx cacheTag)kb block pl rows n bo arr tx j anchor fence first sender recipient D At Layout Gap AfterKey(conj Rows Place)Initial U P Run Time Sponge Sender Recipient(Lift _ SR) (Lift _ RR)Order ltac:(rewrite G;exact Buf)Before BeforeTx ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0))as((Next&Post) &Snap).
split;[|exact(Ych en m t block tx(Y3W cacheTag block pl rows n bo arr tx j buf anchor fence first ws kb X en m Old Dom(reached_byte_order _ _ _ _ Visit)(fun a _=>f_equal(fun d=>fst d a)Same))Snap)].
split;[exact Rt|].
exists item,address,inner;exact(conj Post(conj Gap0(conj JGap(conj High(conj Next Sep))))).
Qed.
Theorem YiWH buf ws X kb input ctxt s0 k lower en r fin ev msg bs pl rows n bo arr tx log anchor fence first sender recipient:let builder:=BuilderKeyBuffer buf in let Step:=fun y=>YcU cacheTag y bs pl rows n bo arr tx log buf anchor fence first ws kb X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start prologue en ->Ya1 start ws ->Step en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->YF en ev ->YH ev ->Yl en ev 112=panSem.Word msg ->Ybu en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yl en msg 16=panSem.Word sender ->Yl en msg 32=panSem.Word recipient -> (Ycv bs sender \/Yci en bs tx anchor fence first sender) -> (Ycv bs recipient \/Yci en bs tx anchor fence first recipient) ->forall site s args body ls rt,reached prologue en site s ->YJ site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Y7 t bs tx anchor fence first X ->Step t/\account_snapshot en t bs tx.
Proof.
intros builder Step D start U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR.
exact(YiWG buf ws X kb input ctxt s0 k lower en r fin ev msg bs pl rows n bo arr tx log anchor fence first sender recipient D U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To(YBn _ _ _ _ _ _ _ SR) (YBn _ _ _ _ _ _ _ RR)).
Qed.
Theorem YiWI buf ws X kb input ctxt s0 k lower en r fin ev msg bs pl rows n bo arr tx log anchor fence first sender recipient:let builder:=BuilderKeyBuffer buf in let Step:=fun y=>YcU cacheTag y bs pl rows n bo arr tx log buf anchor fence first ws kb X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start prologue en ->Ya1 start ws ->Step en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->YF en ev ->YH ev ->Yl en ev 112=panSem.Word msg ->Ybu en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yl en msg 16=panSem.Word sender ->Yl en msg 32=panSem.Word recipient -> (Ycv bs sender \/YgS en bs tx anchor fence first sender) -> (Ycv bs recipient \/YgS en bs tx anchor fence first recipient) ->forall site s args body ls rt,reached prologue en site s ->YJ site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Y7 t bs tx anchor fence first X ->Step t.
Proof.
intros builder Step D start U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR site x args body ls rt Seen Here Enter v y Call Good RT.
exact(proj1(YiWG buf ws X kb input ctxt s0 k lower en r fin ev msg bs pl rows n bo arr tx log anchor fence first sender recipient D U P Pro Layout Old Whole Cut Ev Fr Msg Live Journal From To SR RR site x args body ls rt Seen Here Enter v y Call Good RT)).
Qed.
End TrackCache.
End QIK.
Module QcW7.
Import Qra QcP.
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
Import QCi QfZ Qvv QGk QH8 QGK QGl Qzv QHP QDs Qdl QbZ QqS QeA Qas QZ Qhw QT Qag QcS QU QC1 Qca QcK Qil Qan QaF Qaa QbQ Qap Qbk QaG Qah QaE QbP QQ QbF Qac Qai Qy5 Qaf QzN QJ QbR Qab QGL Qy3 QIG QlZ QIC QID QIz QIK Qzi Qfb Qsv QoQ QY QN Qkc Qc5 QG QE6 Qae Qbb Qa0 Qar.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(buf kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>You pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yzd pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Lemma YiWJ input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_frame_start)entry ->Ya1 start ws ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Step entry ->evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->lower<=clock final ->sourceBase<=w2n bs ->YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yl entry child 112=panSem.Word cm ->YeK(w2n cr)(globals entry) ->Yhy entry child(cr+n2w 103)%w ->Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->Yl entry cm 16=panSem.Word sender ->Yl entry cm 32=panSem.Word recipient ->Ycp bs tx msg fence first entry sender ->Ycp bs tx msg fence first entry recipient ->Step final/\account_snapshot entry final bs tx.
Proof.
intros D start U P R Work Front Before After Bundle Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(Ye8 input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
refine(YiWF cacheTag bs pl rows n bo arr tx log buf msg fence first kb ws X Before After entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(YR5 pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Act:YF p child)by(change(YF(Yj p)child);now rewrite E).
assert(Cells:forall q i,Yl p q i=Yl entry q i)by(intros;unfold Yl;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(YgB entry p _ _ _ _ _ recipient(Ya0 entry p _ _ _ _ _ E)C)as Key.
pose proof(Yghk input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgB entry p _ _ _ _ _ sender(Ya0 entry p _ _ _ _ _ E)A)Key)as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
pose proof(YhPQ input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgB entry p _ _ _ _ _ sender(Ya0 entry p _ _ _ _ _ E)A)Key)as Rel.
pose proof(pinned_frame cacheTag entry p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Bundle)as Initial.
refine((fun result=>conj(proj2(proj1 result))(proj2 result))(YiWE cacheTag pre bs pl rows n bo arr tx log buf kb ws X msg fence first Before After input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia)_ _(conj Seed Initial)Body Flow Cut _(YiWB cacheTag pre bs pl rows n bo arr tx log buf kb ws X msg fence first input ctxt s0 k p child D Visit Act Fr Low Front Before After))).
- change(Yhy(Yj p)child(cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_&_&Keep).
refine(Keep w ltac:(lia)_).
intros u y rv Seen Exit.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=Yh guestFn_move_ether)by(rewrite(Qca.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(reached_trans _ _ _ _ _ _ At Seen)as Read.
refine(YfuO input ctxt s0 k p u y rv w lower D U P(N.le_trans _ _ _ Cut(Ya7 _ _ _ _ _ _ _ _ Read Body Exit))Visit Read ltac:(lia)_ Exit).
rewrite G;destruct Order as(fp&sp&Fp&Sp&Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(YiWH cacheTag buf ws X kb input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log msg fence first sender recipient D U P Visit Work Initial Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgB entry p _ _ _ _ _ sender(Ya0 entry p _ _ _ _ _ E)A)Key site s args b ls rt Reach Here Enter outcome t Call Good(proj1(Rel site s args b ls rt Reach Here Enter outcome t Call Good X(proj1 Initial))))as(Pin&Snap).
split;[split;[|exact Pin]|exact Snap].
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt& (Rt&Kt&Lt) &_).
destruct Seed as(_&Rp&Kp&_).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.
Lemma YiWK ws kb sel input ctxt s0 k lower(a u e z last:S)ev rec bs pl rows n bo arr tx log buf msg fence first m v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->reached Yz a YeQ z ->YX6 z ev rec m(n2w 2) ->Yiz z(strlit "csnap"::YfL) ->YZ z ->Yrg cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel z ->Yu0 z msg ->evaluate(YeQ,z)=(Some(panSem.Return v),last) ->YcU cacheTag last bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot z last bs tx.
Proof.
intros D boot builder Work Front Before After U P Site DRun Time Fr Sep J0 Reach(_&Ez&Cz&Cm&Kind)Sc Arena((Bank&_&_&Ix&_) &Bundle&Previous)Launch Eval.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Reach))as Mz.
destruct(YRP z bs pl rows n bo arr tx log builder msg fence first Launch Ix)as(Tbl&Floor&cm&ca&sender&sp&fp&Cm0&Target&K&From&Sender&_&_&Room&Ptr&_).
unfold Ya in Cm0;rewrite Cm in Cm0;injection Cm0 as<-.
destruct(Yft z ev rec(proj1(proj1 Bank)))as(top&H&Bound0&Cap).
rewrite Ptr in H;injection H as<-.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Bank))))))as Empty.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(YiLa Yz a z last m ev rec v Mz Cm Kind Sc Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&Other&Call&End).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YVu op opened entry m ca ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yl;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(Ym7 z op bs pl rows n bo arr tx log builder msg fence first ca E Tbl K)as(Tp&Kp).
pose proof(YVt op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbH _ _ _ _ At)(eq_sym(YbH _ _ _ _ Path))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k a _ z _ D Site Reach(proj1 journal_globals_fixed));exact J0. }
assert(Sent:Yl entry m 16=panSem.Word sender).
{ unfold Yl;rewrite Upper;[exact From|rewrite Yq by lia;lia]. }
assert(SenderEntry:Ycp bs tx msg fence first entry sender).
{ exact(YgB z entry _ _ _ _ _ sender(Yfr z op entry _ _ _ _ _(Ya0 z op _ _ _ _ _ E)(proj1 Switch))Sender). }
pose proof(reached_trans _ _ _ _ _ _ Site At)as Entry.
assert(TimeE:lower<=clock final)by exact(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ At DRun Call)).
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Df&_&Bf&_).
assert(De:memaddrs entry=memaddrs z)by(rewrite(YbH _ _ _ _ At);symmetry;exact(YbH _ _ _ _ Reach)).
assert(Be0:be entry=be z)by(rewrite(reached_byte_order _ _ _ _ At);symmetry;exact(reached_byte_order _ _ _ _ Reach)).
assert(Id:You entry entry bs tx msg fence first).
{ split;[intros own H;exact H|split;[intros;reflexivity|]].
pose proof(proj2(proj2(proj2 Te)))as Fields.
unfold YgC;split;apply Fields;cbn[tx_rows List.In];tauto. }
pose proof(proj1 Tbl)as(hp&old&fresh&warm&H&Al&Lim&_).
assert(Placed:YcU cacheTag entry bs pl rows n bo arr tx log buf msg fence first ws kb sel).
2:{ destruct(YiWJ entry bs pl rows n bo arr tx log buf kb ws sel msg fence first input ctxt s0 k lower entry final child cr m sender ca out D U P(reached_trans _ _ _ _ _ _ Site At)Work Front Before After Placed Call TimeE Low Act C Fc Bottom Gap Link Order Fresh(conj Te Id)Journal Sent To SenderEntry(or_intror Ke))as(Fin&Snap).
assert(Dlast:memaddrs last=memaddrs final)by(now rewrite Dl,Df,De).
assert(Blast:be last=be final)by(now rewrite Bl,Bf,Be0).
assert(Older:forall q,w2n q+8<=scratchStart ->memory last q=memory final q).
{ intros;now rewrite(f_equal fst End:memory last=memory final). }
split.
- exact(YtI cacheTag final last bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After(conj(f_equal snd End)(conj Dlast(conj Blast Older)))Fin).
- refine(Ych z entry last bs tx _(Ych entry final last bs tx Snap(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel final last Fin Dlast Blast Older))).
refine(YiRh cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel z entry hp Bundle H De Be0 _).
intros q _ Bound0';change(w2n hp<=scratchStart)in Lim;apply Lower;lia. }
refine(YGn cacheTag z entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb sel H(Hp hp H)Al(conj(N.le_refl _)Lim)De Be0 _ Before After _ Bundle).
- intros key I0.
pose proof(proj1(forallb_forall _ _)YVv key I0)as Pass;apply andb_true_iff in Pass as[Cl B].
rewrite G,(Yao _ _ Cl(Yh guestFn_frame_open,op) (proj1 Mop)B _ _ Open).
cbn[snd];now rewrite Ge.
- intros q _ Bound0';change(w2n hp<=scratchStart)in Lim;apply Lower;lia.
Qed.
End TrackCache.
End QcW7.
Module QcW8.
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
Import Parameters SourceSemantics.
Import extra.
Import ListNotations.
Import QeO QaB QfZ QblL QbmA QzM Qbo3 QyT Qbfw Qbnb QEU Qas QZ QT QU QcLf QcLe QaF Qah QaE QQ Qac QJ Qab Qaj QcVY QiM QcTp QcP QY QN Qau Qc5 Qat QG Qaz QaT Qae QbE Qa0 QaA.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=Yep 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(panLang.Const(n2w 0)).
Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.
Theorem YiWL(s t:S)bs pl rows n bo arr tx log buf msg fence first addr ret ws kb sel:let builder:=BuilderKeyBuffer buf in mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->Ya s(strlit "addr")addr ->Yci s bs tx msg fence first addr ->evaluate(Yh guestFn_mark_account_created,s)=(Some(panSem.Return ret),t) ->YcU cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->YcU cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s t bs tx.
Proof.
intros builder M Before After I A K Run(R&item&address&L& (Placed&Cache) &Gap&J&High&Rows&Sep).
split.
2:{ rename M into Map,I into Ready,A into Addr,K into Safe.
rewrite created_mark_shape in Run.
destruct(YaG created_mark marked_return s t ret eq_refl Run)as(mid&Mark&Tail).
change(evaluate(panLang.Return(panLang.Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply Yqg in Tail;subst t.
pose proof(proj1 Ready)as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&BlockRows&TxRows&WarmRows&OriginalGroup&Distinct&Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(Ybv s tx _ fresh created_row TxRows Member)as(pre&stored&post&TxRowsEq& (Slot&_)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h&row&Hp&Cell&Live).
change(Yn s hp)in Ptr.
unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-.
assert(Val:Yo stored=Yo row)by(pose proof(proj2 Slot)as Stored;change(Yl s tx 56=Word(Yo stored))in Stored;change(Yl s tx 56=Word(Yo row))in Cell;congruence).
rewrite Val in Slot.
destruct(Ymj s mid 56 "addr" tx(Yo row)addr(proj1 Map)Ts Slot Addr Mark)as(en&fin&value&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Map).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
assert(Ce:Yl en tx 56=Word(Yo row))by(change(Yl(Yj en)tx 56=Word(Yo row));rewrite Entry;exact Cell).
pose proof(Yd0 s en bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx HostMemory.HostMemory)Entry)(f_equal(@memaddrs 64 HostMemory.HostMemory)Entry)(f_equal(@be 64 HostMemory.HostMemory)Entry)Ready)as LiveE.
refine(Yej s fin(empty_locals mid)bs tx Exit(Ych s en fin bs tx(Yej s s en bs tx Entry(Yjc s bs tx))_)).
exact(YiRt en fin bs pl rows n bo arr tx log builder msg fence first created_row(Yo row)value(proj1 LiveE)Member Ce Me T(or_introl(ex_intro _ addr(ex_intro _(n2w 1)(conj K(conj V Body)))))). }
destruct(YQX s t bs pl rows n bo arr tx log builder msg fence first addr ret M I A K Run)as(_&Move&_).
split;[exact(Move sel R)|].
destruct(Yguw s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(YpT tx cacheTag)L ws item kb addr ret M Before After I A K Rows Cache Run)as(Next&Post).
exists item,address,L;refine(conj(conj _ Post)(conj Gap(conj J(conj High(conj Next Sep))))).
pose proof(proj1(Yk9 s ws bs item(proj1 Cache)Placed))as Base.
apply(Yhg s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros cell Low Top;exact(YgzH s t bs pl rows n bo arr tx log builder msg fence first addr ret M I A K Run cell ltac:(lia)Top).
Qed.
Theorem YiWM input ctxt initial k d(s t:S)bs pl rows n bo arr tx log buf msg fence first addr ret ws kb sel:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let builder:=BuilderKeyBuffer buf in reached QG.entry_call boot Yz d ->reached Yz d(Yh guestFn_destroy_storage)s ->w2n(YE bs)+64<=w2n log ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->Yci s bs tx msg fence first addr ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->evaluate(Yh guestFn_destroy_storage,s)=(Some(panSem.Return ret),t) ->YcU cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->YcU cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s t bs tx.
Proof.
intros D boot builder Root Path High I K J Run(RT&item&address&inner& (Placed&Cache) &Gap0&JGap&Above&Rows&Sep).
assert(Map:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Root Path)as Visit.
pose proof(path_mapped _ _ _ _ Map Visit)as M.
destruct(Yi4K input ctxt initial k d s t bs pl rows n bo arr tx log builder msg fence first addr ret D Root Path M I K J Run)as(_&_& (_&Move) &_).
assert(Gap:YpC log inner item).
{ intros b0 len c0 size[(-> & ->)|(q0&In0&Seg)]Cell.
- exact(JGap c0 size Cell).
- pose proof(proj1 Sep q0 In0 c0 size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
destruct(Yk9 s ws bs item(proj1 Cache)Placed)as(Base&Span).
destruct(YM0 input ctxt initial k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 I)J)as(Order&Buf&Before&After&Cap).
split;[split;[exact(proj1(Move sel RT))|]|].
2:{ exact(YiV1 bs pl rows n bo arr tx log buf address msg fence first(YpT tx cacheTag)boot s t ret inner ws item kb Map Visit Base Span Gap Order High After I Buf Rows Cache Run). }
destruct(YgtT bs pl rows n bo arr tx log buf address msg fence first(YpT tx cacheTag)boot s t ret inner ws item kb Map Visit Base Span Gap Order High After I Buf Rows Cache Run)as(Rend&Cend).
exists item,address,inner;refine(conj(conj _ Cend)(conj Gap0(conj JGap(conj Above(conj Rend Sep))))).
apply(Yhg s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
destruct I as(Rm&Idx&Floors&All).
destruct(YgyG s t bs pl rows n bo arr tx log builder msg fence first ret M Rm Idx Floors All Order Buf Before After J Cap Run)as(_&_&_&_&_&Early).
intros cell Low Top;assert(Min:88<=w2n cell)by lia;exact(Early cell(conj Min Top)).
Qed.
End TrackCache.
End QcW8.
Module QcW9.
Import QcW0 QcW8 QcP.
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
Import QfZ Qvv Qbfw QeA Qas Qma QZ QU QcLf QcLe QC1 QcLn Qan QaF QQ QbF Qac Qai QJ QbR QcTo QcU0 QlZ Qfb QY QN Qc5 QG Qaz.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiWN sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower(d u s z:S):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n(YE bs)+64<=w2n log ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz d ->reached Yz d Yf5 s ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->mapped s ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->Ya s(strlit "cm")m ->Yl s m 32=panSem.Word ca ->Yci s bs tx msg fence first ca ->Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->evaluate(Yf5,s)=(None,z) ->YcU cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->YcU cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s z bs tx.
Proof.
intros D start builder Work HighLog U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre Seed.
destruct(YM0 input ctxt s0 k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 T)J)as(_&_&Before&After&_).
destruct(Yi4r s z m ca(proj1 M)Cm Kind Cell Pre)as(a&b&c&v&e&f&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E& (Et&Arg&r&Inc) &F).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Ra.
pose proof(reached_trans _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(Ym7 s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi4K input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)as(Tb&Kb&Step&High&DelKeep).
destruct(Ym7 b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YQX c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as(Tv&Keep&Hi&MarkKeep).
pose proof(Yca c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(Ym7 v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te&Ke).
pose proof(Ya7 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd).
destruct(YiWM cacheTag input ctxt s0 k d a b bs pl rows n bo arr tx log buf msg fence first ca ret ws kb sel D Root Ra HighLog Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del(pinned_frame cacheTag s a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After A Seed))as(Pb&Ab).
destruct(YiWL cacheTag c v bs pl rows n bo arr tx log buf msg fence first ca rv ws kb sel Mc Before After Tc Addr Kc Mark(pinned_frame cacheTag b c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After B Pb))as(Pv&Av).
destruct(YiW0 cacheTag sel ws kb input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log buf msg fence first r D Work HighLog Root Re U P Me Te Arg(or_intror Ke)Je Floor Inc ltac:(lia) (pinned_frame cacheTag v e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After E Pv))as(Pf&Af).
split;[exact(pinned_frame cacheTag f z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After F Pf)|].
pose proof(Ych s a b bs tx(Yej s s a bs tx A(Yjc s bs tx))Ab)as Sb.
pose proof(Ych s c v bs tx(Yej s b c bs tx B Sb)Av)as Sv.
exact(Yej s f z bs tx F(Ych s e f bs tx(Yej s v e bs tx E Sv)Af)).
Qed.
End TrackCache.
End QcW9.
Module QcWA.
Import QcP Qra.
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
Import QfZ Qvv Qbg3 QGR QeA Qas QZ Qhw QU QcLe QC1 QcLv QwB QaF Qaa Qap Qah QaE Qs4 QrE QQ QcOl Qac Qai QzN QJ QbR Qab QGL QcRP QcRQ Qy3 Q1j QcW9 QcOm QlZ Qzi Qfb Qsv QY QN Qkc QG QE6 Qaz Qar.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiWO sel ws kb input ctxt s0 k lower(a u w last e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ex:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YhP w ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yrg cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->Yu0 w msg ->evaluate(YhP,w)=(Some(Exception(strlit "EvmErr")ex),last) ->YcU cacheTag last bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot w last bs tx.
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Journal((Bank&Quiet&Words&Ix&Pack) &SeedB&Previous)Launch Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
destruct(YRP w bs pl rows n bo arr tx log builder msg fence first Launch Ix)as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&_&_&_&_&_&Sp&_).
assert(J:FLOOKUP(globals w)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k a _ w _ D Root Rd(proj1 journal_globals_fixed))Journal).
assert(Seed:Yi5E w msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca;auto 8. }
destruct(Yi5F msg w last ex(proj1 Mw)Seed Run)as(s&z& (_&Kind&Name) &At&Frame&Pre&Data).
destruct(Ym7 w s bs pl rows n bo arr tx log builder msg fence first ca Frame T K)as(Ts&Ks).
assert(Cms:Ya s(strlit "cm")m)by(unfold Ya;rewrite Name;exact Cm).
assert(CellS:Yl s m 32=panSem.Word ca)by(unfold Yl;rewrite(f_equal memory Frame:memory s=memory w);exact Cell).
assert(Js:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Frame:globals s=globals w);exact J).
assert(Sps:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite(f_equal globals Frame:globals s=globals w);exact Sp).
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
pose proof(path_mapped _ _ _ _ Mw At)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Pre)as(Dz&_&B&_).
destruct(YiWN cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z D Work HighLog U P Root Path Body Cut Ms Ts Js Floor Cms CellS Ks Kind Sps Pre(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB))as(Pin&Snap).
assert(Dom:memaddrs last=memaddrs z)by(now rewrite Dl,Dz,(f_equal memaddrs Frame:memaddrs s=memaddrs w)).
assert(Byte:be last=be z)by(now rewrite Bl,B,(f_equal be Frame:be s=be w)).
assert(Older:forall a,w2n a+8<=scratchStart ->memory last a=memory z a).
{ intros;now rewrite(f_equal fst Data:memory last=memory z). }
split.
- exact(YtI cacheTag z last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(conj(f_equal snd Data)(conj Dom(conj Byte Older)))Pin).
- exact(Ych w s last bs tx(Yej w w s bs tx Frame(Yjc w bs tx)) (Ych s z last bs tx Snap(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel z last Pin Dom Byte Older))).
Qed.
Lemma YiWP sel ws kb input ctxt s0 k lower(a u w mid e:S)ev rec bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a YhP w ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yrg cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel w ->Yu0 w msg ->evaluate(YhP,w)=(None,mid) ->exists child z last rv,reached Yz a YeQ z/\ YX6 z ev rec child(n2w 2) /\Yiz z(strlit "csnap"::YfL) /\ YZ z/\Yrg cacheTag a e e ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel z/\ Yu0 z msg/\evaluate(YeQ,z)=(Some(panSem.Return rv),last) /\Yj mid=Yj last/\account_snapshot w z bs tx.
Proof.
intros D start builder Work HighLog Before After U P Root Rd Body Cut Fr Gap Journal((Bank&Quiet&Words&Ix&Pack) &SeedB&Previous)Launch Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Root Rd))as Mw.
destruct(YiE2 w mid ev rec(proj1 Mw)(proj2(YiBG w)(ex_intro _ msg Launch))(proj1(proj1 Bank))Run)as(child&s&z&caller&last&rv&Same&Seed&Kind&Names&R&Frame&Pre&Data&At&Bind&RunO&Exit&Keys).
subst caller.
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Visit.
pose proof(reached_trans _ _ _ _ _ _ Rd R)as Path.
pose proof(path_mapped _ _ _ _ Mw R)as Ms.
pose proof(YiE3 w s msg Frame Seed Launch)as Start.
destruct(YRP s bs pl rows n bo arr tx log builder msg fence first Start(Yfg w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&From&Read&MarkS&Fs&Room&Sp&Fp).
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Base:Yi5A s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(Yi5B input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms Base(Yho e w s ev rec Frame Bank)Pre))as Iz.
pose proof(YiL0 bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(YiBH bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_&Tz&Kz&All&Close&Above).
destruct(Yft s ev rec(proj1(proj1(Yho e w s ev rec Frame Bank))))as(top&H&Bound&Cap).
rewrite Sp in H;injection H as<-.
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory w q).
{ intros q L;rewrite Above by lia;now rewrite(f_equal memory Frame:memory s=memory w). }
destruct(YiKp a e e w z ev rec Fr Gap Bank Iz High Quiet Words)as(Q&W).
assert(Time:lower<=clock(snd(evaluate(Yz,a))))by(now rewrite Body).
destruct(YiWN cacheTag sel ws kb bs pl rows n bo arr tx log buf msg fence first m ca input ctxt s0 k lower a u s z D Work HighLog U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre(pinned_frame cacheTag w s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame SeedB))as(Pin&Snap).
exists child,z,last,rv;refine(conj Visit(conj Bind(conj Keys(conj(YWY input ctxt s0 k lower _ a z D U P Root Visit Time)(conj _(conj _(conj RunO(conj Exit(Ych w s z bs tx(Yej w w s bs tx Frame(Yjc w bs tx))Snap))))))))).
{ pose proof(proj1(YM0 input ctxt s0 k a _ s bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 T)J))as Order.
split;[|exact(conj Pin(Ych a w z bs tx Previous(Ych w s z bs tx(Yej w w s bs tx Frame(Yjc w bs tx))Snap)))].
refine(conj Iz(conj Q(conj W(conj(YiKx z bs pl rows n bo arr tx log builder msg fence first Tz Order)_)))).
exact(YiS a w z _ _ _ _ _ _ Pack(YiS w s z _ _ _ _ _ _(Ypf w s _ _ _ _ _ _ Frame)Step)). }
assert(Cells:forall i,i<176 ->Yl z m i=Yl s m i).
{ intros i L;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yq by lia;reflexivity).
unfold Yl;apply Above;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj Tz(conj _(conj Floor(conj _(conj _(conj Kz(conj _(conj _(conj _(conj _(conj Room _))))))))))).
- exact(eq_trans(dispatch_journal input ctxt s0 k a YeQ z _ D Root Visit(proj1 journal_globals_fixed)) (eq_trans(eq_sym(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed)))J)).
- unfold Ya;rewrite Names by auto;exact Cm.
- rewrite Cells by lia;exact Cell.
- rewrite Cells by lia;exact From.
- destruct Read as[Sep|Cr];[now left|right;exact(Yca s z _ _ _ _ _ _ All Cr)].
- unfold Ya;rewrite Names by(right;left;reflexivity);exact MarkS.
- unfold Ya;rewrite Names by(right;right;left;reflexivity);exact Fs.
- split;rewrite Close by(cbn;tauto);assumption.
Qed.
End TrackCache.
End QcWA.
Module Qvk.
Import Qvc QcP.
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
Import Qdl Qas QZ QT QdM Qko Qan QaF Qft QbD Qah QaE Qpf QQ Qbu Qac Qai QJ QbR Qab QcW6 QcW7 QcOi QcWA Qru QcOx QlZ Qfb Qey QY QN Qkc QG Qaz QpF QdB Qkg Qa0 Qar.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiWQ sel ws kb root stack tail l input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log msg fence first buf op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->eval a Yar=Some(ValWord(n2w op)) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a -> (op=240 \/op=245) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->YZ a ->Yad a ev ->YfM a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) -> (forall d e,op=(if d:bool then 245 else 240) ->reached Yz a(YfB d)e ->Yj e=Yj a ->YKs d e ev rec) ->Yl a ev 168=Yl a msg 152 ->YjZ a msg 152 ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Yb7 a tx -> (forall spec,List.In spec tx_rows ->Ygp a tx spec) ->YcU cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb sel ->YcU cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb sel/\QcP.account_snapshot a u bs tx.
Proof.
intros D start builder Work High Front Before After Fetch U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
refine(YiSm cacheTag a u op bs pl rows n bo arr tx log buf msg fence first ws kb sel Ma Before After(or_introl Op)Fetch Body _).
intros e t r At Eq Run Flow _.
set(d:=(op=?245)%N).
assert(Kind:op=(if d then 245 else 240))by(unfold d;destruct Op as[->| ->];reflexivity).
assert(Decl:Yh(Yax op)=YfB d)by(rewrite Kind;destruct d;reflexivity).
rewrite Decl in At,Run.
pose proof(Ready d e Kind At Eq)as Ctx.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site At))as Me.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj2(YiEV input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e At Eq))as Sender.
split.
2:{ intros ex Bad;subst r.
destruct(YiDz input ctxt s0 k lower a u e t d ev rec _ D U P Site At Body Low Me Fr Gap Ctx Run eq_refl)as[(((St&_) &_) &_)|((v&Bad) &_)];[|discriminate Bad].
destruct(Yft t ev rec St)as(sp&_&L&H).
exists ev,rec;exact(conj Fr(conj(N.le_trans _ _ _ L H)(conj Gap(proj1 St)))). }
refine(YiWA cacheTag sel ws kb root stack tail l input ctxt s0 k lower a u e t ev rec bs pl rows n bo arr tx log msg fence first buf d r D Work Front Before After Seed High Journal U P Site At Body Low Eq Nest X Arena Pb Layout Target Chain Ctx Run Flow Sender _).
intros w mid v Hit Live Launch Test[->|(ex& ->)].
- destruct(YiWP cacheTag sel ws kb input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log buf msg fence first D Work High Before After U P Site Hit Body Low Fr Gap Journal Live Launch Test)as(child&z&last&rv&Vis&Bind&Keys&Ga&Lz&SeedZ&Call&Exit&Snap).
destruct(YiWK cacheTag ws kb sel input ctxt s0 k lower a u e z last ev rec bs pl rows n bo arr tx log buf msg fence first child rv D Work Front Before After U P Site Body Low Fr Gap Journal Vis Bind Keys Ga Lz SeedZ Call)as(Pin&Step).
exact(conj(pinned_frame cacheTag last mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Exit Pin) (Yej w last mid bs tx Exit(Ych w z last bs tx Snap Step))).
- exact(YiWO cacheTag sel ws kb input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log buf msg fence first ex D Work High Before After U P Site Hit Body Low Journal Live Launch Test).
Qed.
End TrackCache.
End Qvk.
Module QcWB.
Import Qvc QcP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QgA Qq7 Qe5 Qdl QbZ Qas QdM Qco QaF FrameIterationWork QbS QbJ QbD Qah QQ Qbu QhV Qai QJ Qab Qd3 Qvk Qru QfI QfJ Qfb Qpn Qtw Qey QkB QaR QN QG QdU QkK QpF Qar.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiWR input ctxt s0 k lower(x u:S)pc op ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X0 owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let a:=Ybp(YaZ(dec_clock x))pc in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w op)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=240 \/op=245) ->Y7 x bs tx msg fence first owns ->receipt_journal a bs pl rows n bo arr tx log builder msg fence first ->Yim bs pl rows n bo arr tx log buf msg fence first x ->YaC x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yad x ev ->YZ a ->FLOOKUP(globals a)(strlit "evm_key_buf")=Some(ValWord kb) ->YcA bs tx msg fence first a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) -> (forall d e,op=(if d:bool then 245 else 240) ->reached Yz a(YfB d)e ->Yj e=Yj a ->YKs d e ev rec) ->YcU cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb X0 ->YcU cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X0/\QcP.account_snapshot a u bs tx.
Proof.
intros D start a builder U P Site Fetch Call Low Op RuntimeAtX(Tables&_&Before&After&ActWarm&IxLive&CallerLinks&Jname&_)Store C Nest X Buf Arena K Target Chain Ready Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(Yem x a ev eq_refl Buf)as Pb.
pose proof(proj1 X)as Ex.
pose proof(Yoz bs pl rows n bo arr tx log builder msg fence first a(dec_clock x)eq_refl ActWarm)as Ax.
destruct(YWT x pc ev rec bs pl rows n bo arr tx log builder msg fence first Ax Ex)as(_&Links&W1&W2).
pose proof(Yi2 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(Ygw a _ _ _ _ _ _ _ _ _ _ _ _ Tables IxLive))as Lay.
pose proof Tables as(_&_&_&_&_&_&_&Fit&_&_&_&_&Bs&Ts&_).
pose proof(YvM input ctxt s0 k a bs tx log D M Site Bs Ts Jname Fit)as KeyGap.
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x a _ eq_refl(Store ev rec tail C))as Entry.
destruct(Yje input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Entry)K)as(_&w&old&_&Work&_&_&_&Cache&_).
pose proof Seed as(_&item&_&_& (_&Pref) &_).
destruct(live_cache_unique a ws item w old(proj1 Pref)(proj1 Cache))as(-> &_).
destruct(CallerLinks bs tx Bs Ts)as(Fields&Rows&_).
refine(YiWQ cacheTag X0 ws kb root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first buf op D Work KeyGap(proj1 Work)Before After Fetch U P Site Op Call Low Nest X Arena Pb Lay Target Chain Ready _ _ Jname Fields Rows Seed).
- rewrite !Ybx;exact(f_equal panSem.Word(proj1 Links)).
- pose proof RuntimeAtX as R.
destruct ActWarm as(c&cr&r&t&_&_&_&_&_& (floor&Access) &L&H).
intros h Ptr.
destruct(YyC a bs tx h msg fence first owns c floor r t(Ya0 x a bs tx msg fence first eq_refl owns R)Ptr Access L H)as(A&_&_&_&Ra&_).
exists r;split;[rewrite A,L;apply Ybx|exact Ra].
Qed.
End TrackCache.
End QcWB.
Module QZw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbdV QuM QbdU QbdR QSf QbSV Qb2 Qqq Q0X QIF Qb1 QaF Qap QzY Qft QQ QGG QbSU Qac QcMT QbG1 Qaq QJ Qab QcRy QY QaJ QN QCO QIk QbST Qg7 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Theorem YiWS(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first: (op=241 \/op=242) ->Yax op=f0 ->mapped e ->Yj e=Yj(Ya2 s(n2w op)) ->YH ev ->YaE s ev rec ->YZ s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->let P:=fun u=>Ygs u ev rec ev bs pl rows n bo arr tx log builder msg fence first in Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first ->YsM(YeM op)e P ->forall site x args p ls rt,reached(YeM op)e site x ->YJ site(strlit "warm_address")args ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Ygs x ev rec ev bs pl rows n bo arr tx log builder msg fence first/\ YGQ(set_locals ls(dec_clock x))ev.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P J Cb site x args p ls rt At Here Enter.
subst f0.
pose proof(YgAm s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YgS9 op Op)as(Cut&Only&Scan&_).
destruct(YgAP wcall wcx(YhS op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 8 Fe Fe(or_introl eq_refl)_ _ e x site false Cut Only M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(YgAM _ _ _ Here eq_refl))as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz Scan).
assert(Code:YsM(YNS op)z P).
{ intros q v av l sh R;exact(Cb q v av l sh(reached_trans _ _ _ _ _ _ Rz R)). }
pose proof(Yi7O op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi7Q op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)CD Pz Kz wcall wcx wcall_closed(paid_warm_check op Op)site x Rs(YgAM _ _ _ Here eq_refl))as(Px&Kx).
assert(Word:YGQ(set_locals ls(dec_clock x))ev).
{ destruct(wmark(YhS op)site)eqn:Mk.
- apply YgAJ in Mk;subst site;destruct Here as(_& <-).
apply(YgS1 x ev ls Fe(proj1 Px));exact(YdFF x _ _ p ls rt(path_mapped _ _ _ _ Mz Rs)Kx Enter).
- destruct(YgSB op e x site args Op M At Here Mk)as(-> & ->).
destruct(Ygaw price_site price_leaf Y6a price_leaf_closed _ _(proj1(YgbB op Op))e x delegated_warm(proj1 M)At eq_refl)as(mid&Price&Tail).
destruct(YgbH op e mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fe J Price eq_refl)as((Pm&_) &_).
destruct(YiLs(paid_tail op)_ e mid x(YhS op)ev rec ev bs pl rows n bo arr tx log builder msg fence first(proj1(proj2(YgbB op Op)))ltac:(destruct Op as[->| ->];intro Bad;discriminate Bad)M Fe Fe(or_introl eq_refl)Cb Price Pm Tail)as(key&Word&Rel).
exists key;split;[|exact Rel];exact(YdFF x _ key p ls rt(path_mapped _ _ _ _ Mz Rs)Word Enter). }
exact(conj Px Word).
Qed.
End QZw.
Module Q0b.
Import QcP Qra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlu QVs QuM Qdl QbZ QKv Qas QzG Qb2 QZ QT Qli Qav QdM Qan QaF Qaa Qcf QzY QbJ Qbl Qft QbD QaE QaV Qpf QKi Qql QQ QbF QjM Qbu Qac QUq QOk QXF Qai Qaq QJ Qab Qaj QYe QXG QZw QWj QyE Qfb QY QaJ QN QG Qae QIk Qg7 Qar Qad.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma YiWT input ctxt s0 k lower(s u h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yar=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s -> (forall v,r=Some(panSem.Return v) ->exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->YZ s ->let Q:=YVn cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in let builder:=BuilderKeyBuffer buf in Yak s bs pl rows n bo arr tx log builder msg fence first ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->YcA bs tx msg fence first s ev -> (forall site f args x p ls rt rv z, (f=strlit "get_account" \/op=241/\f=strlit "is_account_alive" \/f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") -> (f=strlit "get_account" ->sender_site site=true) ->reached(YeM op)h site x ->YJ site f args ->reached Yz s p(set_locals ls(dec_clock x)) ->rjbL x ev rec x ->Layout x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->lower<=clock z -> ((f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->YIq(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first) ->Ycb x z bs tx msg fence first/\Layout z/\account_snapshot x z bs tx) ->forall site f args,(Ydz Yh4 f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YJ site f args -> (f=strlit "get_account" ->QKv.sender_site site=true) ->YiVk cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X(before_mark Yb8(Yh f0))site f args.
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Front Before After Ms Chain N Inv Hp Layout Seed Buf Arena Q builder RM Lay Links W1 W2 Targ Wr.
pose proof(proj1 Inv)as Ex.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(YTd input ctxt s0 k lower s u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
intros site f args Name Here Sender x p ls rt rv z At Ix Enter Eval Good.
destruct(Yg4 Yb8 _ _ _ _ _ _ _ _(reached_root(Yh f0)h)At Here)as(site' &Path&Call).
assert(Visit:reached(Yh f0)h p(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact Path|];destruct site';cbn[YJ]in Call;try contradiction;destruct Call as[-> ->];econstructor;exact Enter. }
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ pose proof(reached_trans _ _ _ _ _ _ Hit Path)as LocalSite.
exact(YiVp cacheTag start x z h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X site' args p ls rt rv(evaluate_decls_functions _ guestAst s0 D) (reached_trans _ _ _ _ _ _ Site LocalSite)Call(path_mapped _ _ _ _ Ms LocalSite)Fr Gap Enter Eval Good Before After Ix). }
assert(Wm:Ydz Yh4 f=true \/f=strlit "get_account" \/op=241/\f=strlit "is_account_alive").
{ destruct Name as[W|[W|Al]];[now left|right;now left|right;right].
split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(YaR _ _ alive_closed _ _ _ _(proj1 Mh)cc_no_alive At)as No.
subst f;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate No. }
pose proof Lay as(Floor&Order&Ind&Handles).
assert(J:Ylj h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)Eq)(f_equal memaddrs Eq)(f_equal be Eq) (conj(YpW s ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2) (conj Ind Handles))). }
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ destruct(YiWS s h _ op ev rec bs pl rows n bo arr tx log builder msg fence first Op eq_refl Mh Eq Fr Ex Arena RM Links W1 W2 J Cbk site x args p ls rt At Here Enter)as((_&_&_&_&R) &Key).
exact(YiVn cacheTag h x z ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X args p ls rt rv(path_mapped _ _ _ _ Mh At)Fr Gap Before After R Enter Eval Good Key Ix). }
pose proof(reached_trans _ _ _ _ _ _ Hit Visit)as Reach.
pose proof(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Reach Body Eval))as Lz.
destruct Ix as((((R&St&Bank&Cell) &Old&High) &BG) &Record).
assert(Bx:rjbL x ev rec x)by exact(conj(conj St(fun _ _=>eq_refl))BG).
destruct(YiVc x input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Hit Body Low Op Mh Eq Fr Gap Ex Arena Lay Links W1 W2 Buf RM Targ Wm Ne Here x p ls rt rv z At Bx Enter Eval Good)as(((Sz&_) &Bz) &Keep).
enough(Result:Ycb x z bs tx msg fence first/\Layout z/\account_snapshot x z bs tx).
{ destruct Result as(Res&Next&Snap);split;[|exact Snap].
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
2:{ intros i I;unfold Yl;rewrite Keep;[exact(Record i I)|rewrite Yq by(pose proof(w2n_lt ev);lia);lia]. }
split;[|exact Bz].
split.
2:{ split;[exact Next|intros q End;rewrite Keep by lia;exact(High q End)]. }
split.
- refine(Yrd h x z _ _ _ _ _ R _);intros own Own;exists own;split;[exact(Res own Own)|auto].
- split;[exact Sz|split].
+intros b c A B;unfold Yl in A,B;rewrite Keep in A,B by(rewrite Off by lia;lia);exact(Bank b c A B).
+rewrite Keep by(rewrite Off by lia;lia);exact Cell. }
refine(Wr site f args x p ls rt rv z _ Sender At Here Reach Bx Old Enter Eval Good Lz _).
- destruct Wm as[W|[->|Al]];[|now left|now right;left].
right;right;exact(YJb f W Ne Nw).
- intro Kind.
refine(YT8 input ctxt s0 k lower op h x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt D U P Op Mh Fr Floor Order J Cbk Root At _ Kind Here Enter).
pose proof(evaluate_clock _ _ _ _ Eval)as C;change(clock(set_locals ls(dec_clock x)))with(clock x-1)in C;lia.
Qed.
End TrackCache.
End Q0b.
Module QcWC.
Import QcP Qra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm Qbeq Qbes QNA QbcG Q3c QbZ1 QbZ7 QzG QT QeY Qb1 QaF Qap Qbl QaG Q7k QaE QaV Qbo Qql QaM QQ QbF Qai Qb4 QJ Qab Qaj QlZ Qfb QY QN QG Qlk Qar Qa7.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiWU input ctxt s0 k lower(s h t:S)f0 r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t -> (f0=guestFn_op_call \/f0=guestFn_op_callcode) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb1.YaE s ev rec ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X/\account_snapshot s x bs tx in(forall pre result,evaluate(before_mark Yb8(Yh f0),h)=(result,pre) ->YaX result ->rjbL h ev rec pre/\Layout pre) -> (forall pre u en mid val,evaluate(before_mark Yb8(Yh f0),h)=(None,pre) -> (exists target,caller_path Yb8 target u(Yh f0)h) ->Yx pre=Yx u ->r=Some(panSem.Return val) ->reached(Yh f0)h Ybn en ->YF en ev ->Yx en=Yx u ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yj t=Yj mid ->YFe u en ->rjbL h ev rec pre ->Layout pre ->Layout mid) ->Layout t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs t).
Proof.
intros D start Sys Hit U P Time Kind H Exec Flow Before After Mx Fr Gap St Layout Prefix Push.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact Mx).
pose proof(YcS s ev rec St)as Lo.
assert(Reject:forall pre,rjbL h ev rec pre ->Layout pre ->Ytp pre t ev ->Layout t/\Ycs t).
{ intros pre((Ex&_) &_) (L&Snap)Tail.
destruct(YkK pre ev rec 112 Fr Gap Ex eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Watch:Ylt pre pre bs tx msg fence first ev rec(ev+n2w 112)%w).
{ split;[intros own Own;exists own;auto|exact Cell]. }
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i Ykg ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I Eq;apply YdI in Eq;cbn[Ykg List.In]in I;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Tail pre bs tx msg fence first rec _ Fr Gap Cls Away Watch)as((_& (Stack&_) &_) &Path).
split;[split;[exact(YiQz cacheTag pre t bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Path L)|exact(Ych s pre t bs tx Snap(YiRi cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X pre t L Path))]|].
exists ev,rec;auto. }
assert(Shape:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[left;now exists v|right;exists ex;now rewrite Flow]. }
destruct(Ygeq h t f0 r ev(fun _=>True)Kind Shape Exec(fun _ _=>Logic.I))as[(ex&Early&_)|(target&pre&u&last&Cut&Run&Data&Path&At&Bind&Exit&_)].
{ destruct(Prefix t _ Early eq_refl)as(LiveP&L).
destruct(Reject t LiveP L(Y2e t ev))as(R&S0);auto. }
destruct(Prefix pre None Run I)as(LiveP&L).
destruct(classic(Ytp pre t ev))as[Tail|No].
{ destruct(Reject pre LiveP L Tail)as(R&S0);auto. }
assert(Arenas:forall en,reached(Yh f0)h Ybn en ->YZ en).
{ intros en Here.
pose proof(reached_trans _ _ _ _ _ _ Hit Here)as A.
refine(YwF input ctxt s0 k lower en D U P(reached_trans _ _ _ _ _ _ Sys A)_).
destruct(evaluate(Ybn,en))as[res z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ Here Exec E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Ygf5 f0 h t r ev Kind Mh Shape Arenas(ex_intro _ target(ex_intro _ pre(ex_intro _ u(ex_intro _ last(conj Cut(conj Run(conj Data(conj Path(conj At(conj Bind(conj Exit(or_intror No)))))))))))))as(p0&u0&R0&Path0&Data0& (en&mid&val&Eq&Reach&Act&E&Call&Back&Args) &_).
rewrite Run in R0;injection R0 as<-.
split;[|rewrite Eq;intros;discriminate].
destruct(Push pre u0 en mid val Run Path0 Data0 Eq Reach Act E Call Back Args LiveP L)as(Pin&Snap).
exact(conj(pinned_frame cacheTag mid t bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Back Pin) (Yej s mid t bs tx Back Snap)).
Qed.
End Loss.
End TrackCache.
End QcWC.
Module QTK.
Import QEF Qra QcP.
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
Import alignment.
Import Parameters.
Import Qoa QCm QSr QKv QL7 QzG QZ QT Qb1 Qap Qcf Qbl QbD QaE Qbo Qql QQ QjM Qaq QyE Qfb Qsv QN Qar Qa7.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque evaluate Yi guestAst.
Section Prefix.
Context(h:S)(ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation Layout:=(fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Extra:=(fun x=>Layout x/\Yp3 h x ev).
Lemma YiWV f0 pre r: (f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->Qb1.YaE h ev rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad h ev ->YZ h ->Layout h -> (forall site f args,(Ydz Yh4 f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YJ site f args -> (f=strlit "get_account" ->QKv.sender_site site=true) ->YiVk cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X(before_mark Yb8(Yh f0))site f args) ->evaluate(before_mark Yb8(Yh f0),h)=(r,pre) ->YaX r ->rjbL h ev rec pre/\Layout pre/\QcP.account_snapshot h pre bs tx/\Yl pre ev 88=Yl h ev 88.
Proof.
intros Kind M Fr Gap St Before After Buf Arena Seed Wr Run Flow.
destruct(YiVj h ev rec 88 Fr Gap St eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 88)%w)in*.
assert(Cls:Ye0 ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Tracked:=fun x=>Extra x/\QcP.account_snapshot h x bs tx).
assert(Move:forall x y,Ypn x y ev ->Tracked x ->Tracked y).
{ intros x y(Heap&_&Above) ((L&High) &Snap);split.
- split;[exact(YtI cacheTag x y bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Heap L)|].
intros q B;exact(eq_trans(Above q B)(High q B)).
- destruct Heap as(_&Dom&Byte&Low).
exact(Ych h x y bs tx Snap(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y L Dom Byte Low)). }
assert(Inv:((Ylt h pre bs tx msg fence first ev rec a/\Tracked pre) /\Yad pre ev/\YZ pre) /\ record_words h pre rec).
{ refine(YgYO h bs tx msg fence first ev rec a Fr Gap Cls Hand Tracked Move h pre f0 r Kind M _ _ Run Flow).
- intros site f args Name Here Sender x p ls rt rv z Visit(((Watch&Ext&Snap) &BG) &Rec)Enter Body Good.
destruct(Wr site f args Name Here Sender x p ls rt rv z Visit(conj(conj(conj Watch Ext)BG)Rec)Enter Body Good)as((((Wz&ExtZ) &BGz) &RecZ) &Next).
exact(conj(conj(conj Wz(conj ExtZ(Ych h x z bs tx Snap Next)))BGz)RecZ).
- split;[|intros i I;reflexivity].
split;[|exact(conj Buf Arena)].
split;[split;[intros own Own;exists own;auto|exact Cell]|].
split;[split;[exact Seed|intros q B;reflexivity]|exact(Yjc h bs tx)]. }
destruct Inv as((((_&Stack&_&Word) & (L&High) &Snap) &BG) &Record).
refine(conj(conj(conj Stack _)BG)(conj L(conj Snap Word))).
intros q[[(i&I& ->)|Up]_];[apply Record;lia|exact(High q Up)].
Qed.
End Prefix.
End TrackCache.
End QTK.
Module QcWD.
Import QMm QcP Qra.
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
Import alignment.
Import Parameters.
Import Q18 Q3c QKv QzG QZ QT Qhh Qb1 QdM Qan QaF Qcf Qbk QbJ Qbl QaG Qft QbD QaE QaV Qbo Qql QaM QQ QjM Qbu Qac Qai Qb4 Qaq QJ Qab Qaj QlZ QcWC QTK QyE Qfb Qsv QN QG QdU Qih Qlk Qae Qar Qad.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiWW input ctxt s0 k lower(s h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->(op=241 \/op=242) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->w2n YG<=w2n ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s -> (forall v,r=Some(panSem.Return v) ->exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->YZ s -> (forall site f args,(Ydz Yh4 f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YJ site f args -> (f=strlit "get_account" ->QKv.sender_site site=true) ->YiVk cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X(before_mark Yb8(Yh f0))site f args) -> (forall pre u en mid val,evaluate(before_mark Yb8(Yh f0),h)=(None,pre) -> (exists target,caller_path Yb8 target u(Yh f0)h) ->Yx pre=Yx u ->r=Some(panSem.Return val) ->reached(Yh f0)h Ybn en ->YF en ev ->Yx en=Yx u ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yj t=Yj mid ->YFe u en ->rjbL h ev rec pre ->Yqc en ev rec ->YaC en ev rec tail ->YZ en ->Qb1.YaE en ev rec -> (exists stop,Yn mid stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->Layout en ->Layout mid/\account_snapshot en mid bs tx) -> (Layout t/\account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs t).
Proof.
intros D start f0 Site Hit U P Time Op Eq Run Flow Front Before After Ms(_&_&Chain)N Inv Hp Layout Seed Buf Arena Wr Push.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
pose proof(f_equal(@Yx HostMemory.HostMemory)Eq:Yx h=Yx s)as MG.
assert(Ah:YZ h)by(unfold YZ,YaH;rewrite(f_equal snd MG:globals h=globals s);exact Arena).
assert(Prefix:forall pre result,evaluate(before_mark Yb8(Yh f0),h)=(result,pre) ->YaX result ->rjbL h ev rec pre/\(Layout pre/\account_snapshot s pre bs tx) /\Yl pre ev 88=Yl s ev 88).
{ intros pre result E Fl.
destruct(YiWV cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X f0 pre result Kind(path_mapped _ _ _ _ Ms Hit)Fr Gap(YeG s h ev rec MG(proj1 Inv))Before After(Yem s h ev MG Buf)Ah(pinned_frame cacheTag s h bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Eq Seed)Wr E Fl)as(L&Q&Snap&Log).
refine(conj L(conj(conj Q(Ych s h pre bs tx(Yej s s h bs tx Eq(Yjc s bs tx))Snap))_));rewrite Log;exact(f_equal(fun x=>Yl x ev 88)Eq).
}
refine(YiWU cacheTag input ctxt s0 k lower s h t f0 r ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit U P Time Kind Eq Run Flow Before After Ms Fr Gap(proj1 Inv)_ _).
- intros pre rr E Fl;destruct(Prefix pre rr E Fl)as(Bank&Q&_);exact(conj Bank Q).
- intros pre u en mid v E Path Data0 Ret At Act Same Launch Fin Args Live(Q&Snap).
pose proof(eq_trans Data0(eq_sym Same))as Data.
destruct(Hp v Ret)as(stop&Ptr&Al&Max).
pose proof Live as((Ex&Obs) &_).
pose proof(YeG pre en ev rec(eq_sym Data)Ex)as St.
assert(Log:Yqc en ev rec).
{ intros p Cell;apply(YRT s ev rec(proj1(proj1(proj2 Inv)))p).
rewrite<-(proj2(proj2(Prefix pre None E I))).
unfold Yl;rewrite(f_equal fst Data:memory pre=memory en);exact Cell. }
assert(Cs:YaC en ev rec tail).
{ refine(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St)))_)).
apply(YqU s en ev rec _ _ Chain(proj1(Yra _ _ _ _ _ N))).
intros q W;rewrite<-(f_equal fst Data:memory pre=memory en),(Obs q W);exact(f_equal(fun x=>memory x q)Eq). }
assert(End:Yn mid stop)by(change(Yn(Yj mid)stop);rewrite<-Fin;exact Ptr).
assert(Heap:YlR pre en).
{ destruct(evaluate_invariants _ _ _ _ E)as(D0&_&B0&_).
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
refine(conj(eq_sym(f_equal snd Data))(conj _(conj _ _))).
*rewrite D0,(proj2 Mh);exact(proj2(path_mapped _ _ _ _ Mh At)).
*rewrite B0;exact(reached_byte_order _ _ _ _ At).
*intros;now rewrite(f_equal fst Data:memory pre=memory en).
}
destruct Heap as(Glo&Dom&Byte&Low).
assert(Aen:YZ en).
{ unfold YZ,YaH;rewrite<-(f_equal snd Data:globals pre=globals en);exact(proj2(proj2 Live)).
}
destruct(Push pre u en mid v E Path Data0 Ret At Act Same Launch Fin Args Live Log Cs Aen St(ex_intro _ stop(conj End(conj Al Max))) (YtI cacheTag pre en bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj Glo(conj Dom(conj Byte Low)))Q))as(Pin&Next).
exact(conj Pin(Ych s en mid bs tx(Ych s pre en bs tx Snap(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X pre en Q Dom Byte Low))Next)).
Qed.
End TrackCache.
End QcWD.
Module QcWE.
Import QcP Qra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QuM Q18 Q3c Qdl QbZ QKv Qas QzG Qb2 QT Qb1 QdM QaF QbJ Qbl QaG Qft QbD QaE QaV Qpf Qql QaM QQ QbF Qbu Qai Qb4 Qaq QJ QbR Qab Qaj QXf Q0b QcWD QyE Qfb QaJ QN QG Qaz Qlk Qae Qg7 Qar Qad.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma YiWX input ctxt s0 k lower(s u h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yar=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s -> (forall v,r=Some(panSem.Return v) ->exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->YZ s ->let Q:=YVn cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in let builder:=BuilderKeyBuffer buf in Yak s bs pl rows n bo arr tx log builder msg fence first ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->YcA bs tx msg fence first s ev -> (forall site f args x p ls rt rv z, (f=strlit "get_account" \/op=241/\f=strlit "is_account_alive") -> (f=strlit "get_account" ->sender_site site=true) ->reached(YeM op)h site x ->YJ site f args ->reached Yz s p(set_locals ls(dec_clock x)) ->rjbL x ev rec x ->Layout x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(rv,z) ->Yah rv ->lower<=clock z ->Ycb x z bs tx msg fence first/\Layout z/\account_snapshot x z bs tx) -> (forall pre u en mid val,evaluate(before_mark Yb8(Yh f0),h)=(None,pre) -> (exists target,caller_path Yb8 target u(Yh f0)h) ->Yx pre=Yx u ->r=Some(panSem.Return val) ->reached(Yh f0)h Ybn en ->YF en ev ->Yx en=Yx u ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yj t=Yj mid ->YFe u en ->rjbL h ev rec pre ->Yqc en ev rec ->YaC en ev rec tail ->YZ en ->Qb1.YaE en ev rec -> (exists stop,Yn mid stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->Layout en ->Layout mid/\account_snapshot en mid bs tx) -> (Layout t/\account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs t).
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Before After Ms Chain N Inv Hp Layout Seed Buf Arena Q builder RM Lay Links W1 W2 Targ Wr Push.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
refine(YiWW cacheTag input ctxt s0 k lower s h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit U P(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Hit Body Run))Op Eq Run Flow(proj1 Work)Before After Ms Chain N Inv Hp Seed Buf Arena _ Push).
refine(YiWT cacheTag input ctxt s0 k lower s u h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit U P Body Low Fa Op Eq Run Flow(proj1 Work)Before After Ms Chain N Inv Hp Seed Buf Arena RM Lay Links W1 W2 Targ _).
intros site f args x p ls rt rv z Names Sender At Here Reach Bx Old Enter Eval Good Lz Index.
destruct(classic(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost"))as[Kind|Other].
- exact(YiVv cacheTag input ctxt s0 k lower s ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X D Site U P Work KeyGap Before After Ms Fr Gap f args x p ls rt rv z Kind Reach Bx Old Enter Eval Good Lz(Index Kind)).
- exact(Wr site f args x p ls rt rv z ltac:(clear -Names Other;tauto)Sender At Here Reach Bx Old Enter Eval Good Lz).
Qed.
End TrackCache.
End QcWE.
Module QZO.
Import QcP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QVs QuM QbZ Qas QzG Qb2 QT Qqq Qli QoG QIF Qb1 QaF Qaa Qap QzY Qft QaE QaV QrE Qpf Qsl QQ QbF Qac QYH Qai Qaf Qaq QJ QbR Qab Qaj Q0B Q0A QlZ Qfb QY QN QG Qak QIk Qg7 Qar Qad.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiWY input ctxt s0 k lower(a u e:S)f0 ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh f0)e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yax 241=f0 ->mapped e ->Yj e=Yj(Ya2 a(n2w 241)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->let P:=fun v=>Ygs v ev rec ev bs pl rows n bo arr tx log builder msg fence first in YsM(YeM 241)e P ->YJ site(strlit "is_account_alive")args ->forall x p ls rt res fin,reached(YeM 241)e site x ->QJ.entry_call x(strlit "is_account_alive")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(res,fin) ->Yah res ->YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ycb x fin bs tx msg fence first/\ YcU cacheTag fin bs pl rows n bo arr tx log buf msg fence first ws kb X/\ account_snapshot x fin bs tx.
Proof.
intros D start builder Work Before After U Saved Site Rd DRun Low Lf M En Fe Gap Sx Ba(Floor&Order&Ix&Handles)Links W1 W2 P Cb Here.
subst f0.
intros x p ls rt res fin At Enter Run Fl Seed.
destruct(Ysk a u e x fin Yb8 _ site _ args p ls rt res lower Rd DRun Low At Here Enter Run)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Mk:alive_call site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
assert(J:Ylj e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)En)(f_equal memaddrs En)(f_equal be En) (conj(YpW a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2) (conj Ix Handles))). }
assert(Tx:lower<=clock x).
{ destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia. }
destruct(Yi7l input ctxt s0 k lower 241 e x ev rec bs pl rows n bo arr tx log builder msg fence first site alive_call YYm D U Saved(or_introl eq_refl)M Fe Floor Order J Cb(reached_trans _ _ _ _ _ _ Site Rd)At Tx alive_closed alive_code_path Mk eq_refl)as(z&Rz&Tail&Iz).
pose proof(Yi7m _ paid_alive_path _ _ _(YN _ _(proj1 M)_ _ Rz)Tail Mk)as Frame.
set(inner:=set_locals ls(dec_clock x)).
pose proof(Yfg z inner _ _ _ _ _ _ _ _ _ _ _ _ Frame Iz)as Ien.
pose proof(YYU 241 e ev rec bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)M Fe(proj1 J)site x args p ls rt At Here Enter)as Arg.
pose proof Enter as(vs&_&Look&_).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct res as[[| | | |rv|tag ex|evt]|];try contradiction.
- assert(Range:w2n Yy<=w2n(ev+n2w 240)%w/\w2n(ev+n2w 240)%w+20<=dimword 64).
{ pose proof Fe as(L&H&_);change(scratchStart<=w2n ev)in L;change(w2n ev+280<=2965299200)in H.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia. }
destruct(pinned_frame cacheTag x inner bs pl rows n bo arr tx log buf msg fence first ws kb X Before After eq_refl Seed)as(RT&item&address&items&Place&Gap0&Loc&High&Rows&Sep).
assert(Keep:Ycb inner fin bs tx msg fence first).
{ intros own R;exact(proj1(YiVI X input ctxt s0 k inner fin rv lower bs pl rows n bo arr tx log builder msg fence first _ D(reached_trans _ _ _ _ _ _ Site Rp)U Saved Lz Floor Ien Arg Range Run own R)). }
destruct(YiUq input ctxt s0 k a inner fin e rv lower kb bs pl rows n bo arr tx log buf address msg fence first(YpT tx cacheTag)_ ws item items D Site Rp U Saved Lz Floor Before After Work Ien Arg Range(conj Rows Place)Run)as((Next&Post) &Snap).
split;[exact(Yfr x inner fin _ _ _ _ _(Ya0 x inner _ _ _ _ _ eq_refl)Keep)|].
split;[|exact(Ych x inner fin bs tx(Yej x x inner bs tx eq_refl(Yjc x bs tx))Snap)].
split;[exact(Keep X RT)|].
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj High(conj Next Sep))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YpA(strlit "is_account_alive")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "is_account_alive")Dn _ _ _ _ Lg inner fin ex(proj1 Mx)Run).
Qed.
End TrackCache.
End QZO.
Module QZP.
Import QPD QcP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QfZ QuM QEb Qdl QbZ QKv Qas QzG Qb2 QT QoG Qb1 QaF Qap QaG Qft QbD Qah QaE Qf8 QaV Qpf Qsl QQ QtJ Qnz Qac QUq QYI QSU Qai Qaq QJ QbR Qab Qll QP0 QZX Qfb Qnu QY QaJ QN QG Qak Qg7 Qar.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Lemma YiWZ input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->Yad a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->sender_site site=true ->YJ site(strlit "get_account")args ->forall x p ls rt r z,reached(YeM op)e site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ycb x z bs tx msg fence first/\ YcU cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X/\ account_snapshot x z bs tx.
Proof.
intros D start builder Work Before After U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Yes Here x p ls rt r z At En Run Fl Seed.
pose proof(YTd input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2)as Cb.
destruct(Yi8f input ctxt s0 k lower a u e _ op ev rec bs pl rows n bo arr tx log builder msg fence first site args x D U P Site Rl Body Low Op eq_refl Me Fe Fr Gap Ex Arena Lay Links W1 W2 Cb Pb At Yes Here)as(Ix&Keep&Reg).
destruct(Ysk a u e x z Yb8 _ site _ args p ls rt r lower Rl Body Low At Here En Run)as(Lz&Rp).
assert(Ev:YF e ev)by(unfold YF;rewrite(f_equal(@globals _ _)Fe:globals e=globals a);exact(proj1(proj1 Ex))).
destruct(Yi6G op e x ev bs pl rows n bo arr tx log builder msg fence first site args p ls rt Op Me Fr Ev At Yes Here En Ix(YLy op a e x ev bs pl rows n bo arr tx log builder msg fence first Fr Fe RM Targ(fun _=>Keep)(fun pm addr Ptr Field Key=>Ymd bs tx msg fence first a x addr Reg Key)))as(key&Key&Arg).
assert(Res:Ycb x z bs tx msg fence first).
{ intros own R;exact(proj1(YiVJ X input ctxt s0 k lower x z bs pl rows n bo arr tx log builder msg fence first args p ls rt r key D U P(reached_trans _ _ _ _ _ _ Site Rp)Lz(path_mapped _ _ _ _ Me At)En Run Fl(proj1 Lay)Ix(or_introl(YwL bs tx msg fence first x key Key(proj2(proj2 Ix))))Arg own R)). }
split;[exact Res|].
pose proof(path_mapped _ _ _ _ Me At)as Mx.
destruct Seed as(RT&item&address&items&Place&Gap0&Loc&High&Rows&Sep).
destruct En as(vs&_&Found&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof(YiX x en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)as Ien.
destruct(YDS bs pl rows n bo arr tx log buf address msg fence first(YpT tx cacheTag)kb ws item items Before After x en eq_refl(conj Rows Place))as(Old&Cache).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Mode:account_key_phase true en tx key/\ Yfv en bs key \/Yfp en tx 8 20 key/\Yfp en bs 72 20 key).
{ destruct Key as[SeparateKey|New].
- assert(Mode:Yet en bs tx key).
{ destruct SeparateKey as[KeyLow|Hi];[exact(Yp0 en bs pl rows n bo arr tx log builder msg fence first key Ien KeyLow)|now left]. }
left;exact(Ygo en bs tx key(proj2(proj2 Ien))Mode).
- right;exact(YlJ en bs tx msg fence first key(Yca x en _ _ _ _ _ _(Ya0 x en _ _ _ _ _ eq_refl)New)(proj2(proj2 Ien))). }
destruct(YiRp input ctxt s0 k lower a en z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(YpT tx cacheTag)items key rv ws item kb D M0 Site Rp U P(conj Cache Old)Before After(proj1 Lay)Work Mode Arg Run Lz)as(Post&Next).
split;[split;[exact(Res X RT)|]|].
2:{ exact(Ych x en z bs tx(Yej x x en bs tx eq_refl(Yjc x bs tx)) (YVO input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Site Rp)U P Run Lz(proj1 Lay) (proj1 Ien)key Mode Arg)). }
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj High(conj Next Sep))))).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite(proj1 Mx)in Found.
exact(Yip(strlit "get_account")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex(proj1 Mx)Run).
Qed.
End TrackCache.
End QZP.
Module QFd.
Import QcP Qra.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q18 Q3c Qdl Qas QzG Qb2 QT Qb1 QdM QaF QbJ Qbl QaG Qft QbD QaE QaV Qpf Qql QaM QQ Qbu Qac QUq Qai Qb4 QJ QbR Qab Qaj QcWE QZO QZP QyE Qfb QaJ QN QG Qaz Qlk Qae Qg7 Qar Qad.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma YiWa input ctxt s0 k lower(s u h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yar=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s -> (forall v,r=Some(panSem.Return v) ->exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->YZ s ->let Q:=YVn cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in let builder:=BuilderKeyBuffer buf in Yak s bs pl rows n bo arr tx log builder msg fence first ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->YcA bs tx msg fence first s ev -> (forall pre u en mid val,evaluate(before_mark Yb8(Yh f0),h)=(None,pre) -> (exists target,caller_path Yb8 target u(Yh f0)h) ->Yx pre=Yx u ->r=Some(panSem.Return val) ->reached(Yh f0)h Ybn en ->YF en ev ->Yx en=Yx u ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yj t=Yj mid ->YFe u en ->rjbL h ev rec pre ->Yqc en ev rec ->YaC en ev rec tail ->YZ en ->Qb1.YaE en ev rec -> (exists stop,Yn mid stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->Layout en ->Layout mid/\account_snapshot en mid bs tx) -> (Layout t/\account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs t).
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Before After Ms Chain N Inv Hp Layout Seed Buf Arena Q builder RM Lay Links W1 W2 Targ Push.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
refine(YiWX cacheTag input ctxt s0 k lower s u h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Before After Ms Chain N Inv Hp Seed Buf Arena RM Lay Links W1 W2 Targ _ Push).
intros site f args x p ls rt rv z Names Sender At Here Reach Bx Old Enter Eval Good Lz.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mh.
destruct Names as[->|[-> ->]].
- exact(YiWZ cacheTag input ctxt s0 k lower s u h op ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X D Work Before After U P Site Hit Body Low Op Mh Eq Fr Gap(proj1 Inv)Arena Lay Links W1 W2 Buf RM Targ(Sender eq_refl)Here x p ls rt rv z At Enter Eval Good Old).
- pose proof(YTd input ctxt s0 k lower s u h _ 241 ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Op eq_refl Mh Eq Fr Gap(proj1 Inv)Arena Lay Links W1 W2)as Cbk.
exact(YiWY cacheTag input ctxt s0 k lower s u h _ ev rec bs pl rows n bo arr tx log buf msg fence first site args ws kb X D Work Before After U P Site Hit Body Low eq_refl Mh Eq Fr Gap(proj1 Inv)Arena Lay Links W1 W2 Cbk Here x p ls rt rv z At Enter Eval Good Old).
Qed.
End TrackCache.
End QFd.
Module QcWF.
Import Qra QcP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QfZ QuM QD9 QDQ Qdl Qas QkC Qb2 QT QdM QaF Qbk QbJ QaG Qft QbD QaE QaV Qpf QQ QbF Qbu Qac Qai Qb4 QJ QbR Qab QFd QrH QyE QEI Qfb QY QaJ Qnc QN Qc5 QG Qaz Qlk Qae Qbb Qg7 Qar Qad.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import alignment.
Lemma YiWb input ctxt s0 k lower(s u h t:S)op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let f0:=Yax op in reached QG.entry_call start Yz s ->reached Yz s(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,s)=(None,u) ->lower<=clock u ->eval s Yar=Some(ValWord(n2w op)) ->(op=241 \/op=242) ->Yj h=Yj s ->evaluate(Yh f0,h)=(r,t) ->Yah r ->Ya1 start ws ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s -> (forall v,r=Some(panSem.Return v) ->exists stop,Yn t stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->let Layout:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in Layout s ->Yad s ev ->YZ s ->let Q:=YVn cacheTag h ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X in let builder:=BuilderKeyBuffer buf in Yak s bs pl rows n bo arr tx log builder msg fence first ->YfM s bs pl rows n bo arr tx log builder msg fence first ->Ybi s ev msg ->YbO s msg 152 ->YbO s msg 160 ->YcA bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) -> (forall h,reached Yz s(Yh(Yax op))h ->Yj h=Yj(Ya2 s(n2w op)) ->forall pre,evaluate(YeM op,h)=(None,pre) ->lower<=clock pre ->exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,Ybu pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) -> (forall en mid,reached Yz s Ybn en ->lower<=clock mid ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Y14 en en bs tx msg fence first ->YgyP en mid rec -> (exists stop,Yn mid stop/\aligned 3 stop/\w2n stop<=w2n Yy) ->Layout en ->Layout mid/\account_snapshot en mid bs tx) -> (Layout t/\account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs t).
Proof.
intros D start f0 Site Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Before After Ms Chain N Inv Hp Layout Seed Buf Arena Q builder RM Lay Links W1 W2 Targ Journal Fields Push.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
refine(YiWa cacheTag input ctxt s0 k lower s u h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit U P Body Low Fa Op Eq Run Flow Work KeyGap Before After Ms Chain N Inv Hp Seed Buf Arena RM Lay Links W1 W2 Targ _).
intros pre v en mid val Prefix(tgt&Path)Data Ret Reach Act Same0 Call End Args Live Between Cs Ga St Stop Len.
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as At.
assert(Time:lower<=clock pre).
{ destruct(evaluate(tgt,v))as[flag last]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Final.
destruct(YAg _ _ _ _ _ Path)as(w&RunW&L).
rewrite Prefix in RunW;injection RunW as<-;lia. }
destruct(YiF3 input ctxt s0 k lower s u op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Op Fr Gap(proj1 Inv)Arena Lay Links W1 W2 Buf RM Targ Journal Fields h Hit Eq pre Prefix Time)as(Tables&Log&Key).
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals _ _)Eq:globals h=globals s);exact(proj1(proj1(proj1 Inv)))).
destruct(YTe h pre v en ev f0 tgt bs tx msg fence first Kind(path_mapped _ _ _ _ Ms Hit)Fr Ev Path Data Args Key)as(sender&recipient&From&To&Sender&Recipient).
pose proof(eq_trans Same0(eq_sym Data))as Same.
destruct(evaluate_invariants _ _ _ _ Prefix)as(D0&_&B&_).
assert(Pass:forall addr,Ycp bs tx msg fence first pre addr ->Ycp bs tx msg fence first en addr).
{ intros addr[K|K];[now left|right].
refine(Yca pre en bs tx msg fence first addr _ K).
intros owns R.
refine(Yji pre en bs tx msg fence first owns R _ _ _ _).
- rewrite D0;exact(YbH _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach).
- intros key _;now rewrite(f_equal snd Same:globals en=globals pre).
- intros q _;now rewrite(f_equal fst Same:memory en=memory pre). }
assert(Ien:Ybu en bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yd0 pre en _ _ _ _ _ _ _ _ _ _ _ _ Same _ _ Tables).
- rewrite D0;exact(YbH _ _ _ _ Reach).
- rewrite B;exact(reached_byte_order _ _ _ _ Reach). }
assert(Jen:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(now rewrite(f_equal snd Same:globals en=globals pre)).
assert(Keys:Y14 en en bs tx msg fence first).
{ exists sender,recipient;exact(conj From(conj To(conj(Pass sender Sender)(Pass recipient Recipient)))). }
refine(Push en mid At(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ At Body Call))Call Ien Jen Keys _ Stop Len).
refine(YgyR en en mid ev rec tail root stack(path_mapped _ _ _ _ Ms At)Ga eq_refl Fr Gap St Cs N Between _ Call).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,recipient.
exact(conj Ien(conj Jen(conj From(conj To(conj(Pass sender Sender)(Pass recipient Recipient)))))).
Qed.
End TrackCache.
End QcWF.
Module QcWG.
Import QcP.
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
Import QCi Qzv QIw Qc2b QDs QDQ QbZ Qas QZ QT QaF Qap QaG Qah QaV QQ Qac Qai QdI Qaq QJ QbR Qab Qaj QIK Qfb QpW QY QaR QN Qc5 QG Qlk.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(buf kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>You pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yzd pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Lemma YiWc sys input ctxt s0 k lower(en entry p:S)child cm:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz sys ->reached Yz sys Ybn en ->Ya1 start ws ->Step p ->Y7 pre bs tx msg fence first X ->Yx en=Yx pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->reached Ybn en(Yh guestFn_frame_start)entry -> (forall key,List.In key Yzh ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) -> (forall a,w2n a<scratchStart ->memory entry a=memory en a) ->transfer_arguments en entry cm ->Y14 pre en bs tx msg fence first ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->YF entry child ->YH child ->Yl entry child 112=panSem.Word cm ->reached(Yh guestFn_frame_start)entry prologue p ->Yj p=Yj entry ->lower<=clock(snd(evaluate(prologue,p))) ->forall site s args body ls rt,reached prologue p site s ->YJ site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Step t/\account_snapshot p t bs tx.
Proof.
intros D start U P Sys Main Layout Old Owners Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Ygj3 pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _(path_mapped _ _ _ _ M Root)Data Dom Byte At Keys Low Args Rows T J)as(H&Te&Je&sender&recipient&From&To&A&C).
pose proof(YR5 pre bs pl rows n bo arr tx log builder msg fence first entry p E(conj Te H))as Seed.
destruct Seed as(Tp&R&K&Links).
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Pro))as Visit.
destruct(evaluate(prologue,p))as[r last]eqn:Whole;cbn[snd]in Time.
intros site s args body ls rt Reach Here Enter outcome t Run Good.
assert(Cells:forall q i,Yl p q i=Yl entry q i)by(intros;unfold Yl;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(proj2(YhPR pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower en entry p child cm D U P Root Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E ltac:(rewrite Whole;exact Time)))as Rel.
exact(YiWH cacheTag buf ws X kb input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log msg fence first sender recipient D U P(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Pro))Layout Old Whole Time ltac:(unfold YF;rewrite G;exact Ev)Fr(eq_trans(Cells _ _)Ptr)Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgB entry p _ _ _ _ _ sender(Ya0 entry p _ _ _ _ _ E)A) (YgB entry p _ _ _ _ _ recipient(Ya0 entry p _ _ _ _ _ E)C)site s args body ls rt Reach Here Enter outcome t Run Good(proj1(Rel site s args body ls rt Reach Here Enter outcome t Run Good X Owners))).
Qed.
End Prologue.
End TrackCache.
End QcWG.
Module QcWH.
Import Qra QcP.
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
Import QCi QD9 QDs Qbgb QDQ QbgV Qas Qil Qan QaF Qaa Qbk QaG Qah QaE QbP QQ Qac Qai QJ QaU QbR Qab Qaj QlZ QIC QcWG QID QIz Qfb Qsv QoQ QY QN Qc5 QG Qlk Qae.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(buf kb ws:word 64)(X:word 64->N->Prop).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>You pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yzd pre bs pl rows n bo arr tx log builder msg fence first).
Import ListNotations.
Local Abbreviation Step:=(fun x:S=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Lemma YiWd sys input ctxt s0 k lower(en t:S)rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz sys ->reached Yz sys Ybn en ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n ws ->Ya1 start ws ->Step pre ->Yx en=Yx pre ->memaddrs en=memaddrs pre ->be en=be pre ->lower<=clock(snd(evaluate(Ybn,en))) ->sourceBase<=w2n bs ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->Y14 pre en bs tx msg fence first ->YgyP en t rec ->memaddrs t=memaddrs en ->be t=be en ->Step t/\account_snapshot pre t bs tx.
Proof.
intros D start U P Sys Main Before After Front Layout Prior Data Dom Byte Time Low T J Rows(entry&final&child&cr&cm&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&_&_&Ptr&Mode&Args&Keys&Older&Globals)Dt Bt.
pose proof(reached_trans _ _ _ _ _ _ Sys Main)as Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(Ye8 input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).
assert(Started:Step final/\account_snapshot entry final bs tx).
2:{ destruct Started as(Final&Snap).
assert(LowWord:forall q,w2n q+8<=scratchStart ->memory t q=memory final q).
{ intros;now rewrite(f_equal fst End:memory t=memory final). }
split.
- exact(YtI cacheTag final t bs pl rows n bo arr tx log buf msg fence first ws kb X Before After(conj(f_equal snd End)(conj(eq_trans Dt(eq_sym(eq_trans Df Di)))(conj(eq_trans Bt(eq_sym(eq_trans Bf Bi)))LowWord)))Final).
- refine(Ych pre entry t bs tx _(Ych entry final t bs tx Snap(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X final t Final(eq_trans Dt(eq_sym(eq_trans Df Di))) (eq_trans Bt(eq_sym(eq_trans Bf Bi)))LowWord))).
pose proof(proj1 T)as(hp&old&fresh&warm&Ptr0&Al&Lim&_).
refine(YiRh cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X pre entry hp Prior Ptr0(eq_trans Di Dom) (eq_trans Bi Byte)_).
intros a _ Bound;change(w2n hp<=scratchStart)in Lim.
rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
refine(YiWF cacheTag bs pl rows n bo arr tx log buf msg fence first kb ws X Before After entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaP _ _ _ _ Pro))as TimeP.
destruct(Ygj5 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower en entry p child cm D U P Root Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed&Move).
assert(A:YF p child)by(change(YF(Yj p)child);now rewrite E).
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
assert(Initial:Step p).
{ apply(pinned_frame cacheTag entry p bs pl rows n bo arr tx log buf msg fence first ws kb X Before After E).
pose proof(proj1 T)as(hp&old&fresh&warm&Ptr0&Al&Lim&_).
assert(H:Yn entry hp).
{ unfold Yn;rewrite Keys by(left;reflexivity).
rewrite(f_equal snd Data:globals en=globals pre);exact Ptr0. }
refine(YGn cacheTag pre entry hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr0 H Al(conj(N.le_refl _)Lim) (eq_trans Di Dom) (eq_trans Bi Byte)_ Before After _ Prior).
- intros key I0;rewrite(Globals key I0),(f_equal snd Data:globals en=globals pre);reflexivity.
- intros a _ Bound;change(w2n hp<=scratchStart)in Lim.
rewrite Older by lia;now rewrite(f_equal fst Data:memory en=memory pre). }
pose proof(YiWc cacheTag pre bs pl rows n bo arr tx log buf kb ws X msg fence first sys input ctxt s0 k lower en entry p child cm D U P Sys Main Layout Initial(proj1 Prior)Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as Frame.
rewrite Body in TimeP;cbn[snd]in TimeP.
refine((fun result=>conj(proj2(proj1 result))(proj2 result))(YiWE cacheTag pre bs pl rows n bo arr tx log buf kb ws X msg fence first Before After input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _(conj Seed Initial)Body Flow TimeP _(YiWB cacheTag pre bs pl rows n bo arr tx log buf kb ws X msg fence first input ctxt s0 k p child D Visit A Fr Low Front Before After))).
- change(Yhy(Yj p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(Y0C input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
- intros site x args body ls rt Seen Here Enter v y Call Good.
destruct(Frame site x args body ls rt Seen Here Enter v y Call Good)as(Pin&Snap).
exact(conj(conj(Move site x args body ls rt Seen Here Enter v y Call Good)Pin)Snap).
Qed.
End Prologue.
End TrackCache.
End QcWH.
Module QcWI.
Import Qvc Qra QcP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qq7 QuM Qe5 Qdl Qas QT QdM Qan QaF FrameIterationWork QbS QbJ Qft QbD Qah QTa QQ Qbu Qac Qhb QhV Qai QJ QgY Qab Qd3 QlZ QcWF QcWH QfI QfJ Qfb Qpn Qtw QaR QN Qc5 QG QdU Qae QkK Qar.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiWe input ctxt s0 k lower(x u y:S)pc op ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let a:=Ybp(YaZ(dec_clock x))pc in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w op)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->Yj y=Yj u ->Y7 y bs tx msg fence first owns ->receipt_journal(dec_clock x)bs pl rows n bo arr tx log builder msg fence first ->Yim bs pl rows n bo arr tx log buf msg fence first x ->YaC x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yad x ev ->YZ a ->FLOOKUP(globals a)(strlit "evm_key_buf")=Some(ValWord kb) ->YcA bs tx msg fence first a ev -> (forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj(Ya2 a(n2w op)) ->forall pre,evaluate(YeM op,h)=(None,pre) ->lower<=clock pre ->exists bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0,Ybu pre bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0) ->YcU cacheTag a bs pl rows n bo arr tx log buf msg fence first ws kb X ->YcU cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X/\account_snapshot a u bs tx.
Proof.
intros D start a builder U P Site Fetch Call Low Op End(stop&_&_&_&Ptr&Al&Max&_) (_&_&Before&After&AW&Core&_&Journal&_)Store Chain N Inv Buf Arena K Target Fields Seed.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
destruct(YWT x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW(proj1 Inv))as(RM&Links&W1&W2).
pose proof(Ygw(dec_clock x)bs pl rows n bo arr tx log builder msg fence first(Ycu a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(Yi2 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YNW(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
pose proof RM as(_&_&_&_&_&_&_&Fit&_&_&_&_&Bs&Ts&_).
pose proof(YvM input ctxt s0 k a bs tx log D M Site Bs Ts Journal Fit)as KeyGap.
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x a _ eq_refl(Store ev rec tail Chain))as Entry.
destruct(Yje input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first kb D Site(proj1 Entry)K)as(_&w&old&_&Work&_&_&_&Cache&_).
pose proof Seed as(_&item&_&_& (_&Pref) &_).
destruct(live_cache_unique a ws item w old(proj1 Pref)(proj1 Cache))as(-> &_).
destruct Chain as(E&Cur&Spill).
assert(Ca:YaC a ev rec tail)by exact(conj E(conj Cur(Yhj x a ev rec _ eq_refl Spill))).
assert(Ops:(op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250))by(right;destruct Op as[->| ->];[now left|right;now left]).
refine(YiSm cacheTag a u op bs pl rows n bo arr tx log buf msg fence first ws kb X Ma Before After Ops Fetch Call _).
intros h t r Hit Eq Run Flow Fin.
refine(YiWb cacheTag input ctxt s0 k lower a u h t op r ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb X D Site Hit U P Call Low Fetch Op Eq Run Flow Work KeyGap Before After Ma Ca N Inv _ Seed(Yem x a ev eq_refl Buf)Arena RM Lay Links W1 W2 Target Journal Fields _).
- intros v R;exists stop;split;[|exact(conj Al Max)].
change(Yn(Yj t)stop);rewrite<-(Fin v R),<-End;exact Ptr.
- intros en mid Reach Cut Body Index Name Keys Opening _ Old.
destruct(evaluate_invariants _ _ _ _ Body)as(Dt&_&Bt&_).
assert(Base:sourceBase<=w2n YG)by(vm_compute;discriminate).
refine(YiWd cacheTag en bs pl rows n bo arr tx log buf kb ws X msg fence first a input ctxt s0 k lower en mid rec D U P Site Reach Before After(proj1 Work)Work Old eq_refl eq_refl eq_refl _(N.le_trans _ _ _ Base(proj1 Lay))Index Name Keys Opening Dt Bt).
rewrite Body;exact Cut.
Qed.
End TrackCache.
End QcWI.
Module QpX.
Import Qvc Qra QkJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import lemmas.
Import extra.
Import ListNotations.
Import QdN QlE BBCopy BBPc QeJ Qas Qdv Qaw QdM Qan QaF Qcm FrameIterationWork Qa3 QbS Qam QbJ QbD Qah Qcj Qbp QaP QQ QaH Qbu Qb7 Qac Qai Qcc Qay Qb4 QoY QJ Qab Qaj QcUO QhK QgQ QdL QcUi QcUk Qn6 Qk4 QcUn QfI QfJ QcUo QcUt QpB QcVL QcVM Qim QcVO QcSG QY QaJ QaR QN QG Qao Qaz Qcp.
Import QcVe Q5b Qm4 Qp2 Qq7 QhV QkK Qhb QgA Qpf QjV Qdl QiV Qpn QcVg Qo7 QcRD Qfb QcSM Qi4 QcVz QcOh QcWB QcWI Qgs QdU.
Import QiM Q8r.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prefix.
Context {F:Type}(start head:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=YsA start bs pl rows n bo arr tx log buf msg fence first.
Definition YiWf(Live:state 64 F->Prop):=forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->source_work YA YR(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->YhM start head bs pl rows n bo arr tx log buf msg fence first Live x ->Yj y<>Yj x ->YbS(dec_clock x)y j ->Yim bs pl rows n bo arr tx log buf msg fence first y/\Yq8 x y.
Definition YiWg(Live:state 64 F->Prop):=forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->source_work YA YR(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->Yj y<>Yj x -> (YbS(dec_clock x)y j ->Yim bs pl rows n bo arr tx log buf msg fence first y/\Yq8 x y) /\ (forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in ~YbS(dec_clock x)y j ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) ->Yj y=Yj u -> ~Ye6 a op ->reached driver head Yz a ->List.In(w2n op)Yf2 ->Yim bs pl rows n bo arr tx log buf msg fence first y/\ Yq8 x y).
End Prefix.
Theorem YiWh input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first owns(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->Yjv head msg owns -> (forall x,Live x ->Y7 x bs tx msg fence first owns/\ Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yav x) ->Y1F start(lower+1) ->forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower+1<=clock y ->source_work YA YR(dec_clock x)=Some j ->Live x ->Live y ->YsA start bs pl rows n bo arr tx log buf msg fence first x ->YhM start head bs pl rows n bo arr tx log buf msg fence first Live x ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in ~YbS(dec_clock x)y j ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc -> ~Ye6 a op ->List.In(w2n op)Yf2 ->List.In(w2n op)Ypd ->Yim bs pl rows n bo arr tx log buf msg fence first y/\Yq8 x y/\ YiVE a u bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros D start At U P Query Tables LaunchReady x y j Past On Run Next Low W Lx Ly Old Head pc u op a NC Pc Site Fetch Call EndClock No Writer Byte.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(End:Yj y=Yj u)by(rewrite EndClock;reflexivity).
assert(TimeU:lower+1<=clock u)by(rewrite EndClock in Low;exact Low).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(Yme start x Yce(lower+1)M(Yaa _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
destruct(LaunchReady head bs pl rows n bo arr tx log buf msg fence first Live At(fun z L=>ex_intro _ owns(conj(proj1(Tables z L))Query)))as(Selected&Cr&WarmHead&Launches&Quiet&Paid&Create).
destruct(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(_&_&Before&_).
refine(YiVF input ctxt s0 k head(lower+1)bs pl rows n bo arr tx log buf msg fence first(fun z=>Live z/\YhM start head bs pl rows n bo arr tx log buf msg fence first Live z) (fun z=>Yo4 bs tx msg fence first z/\Yp2 head bs msg z)D Launches Quiet Paid Create x y j Past On Run Next ltac:(lia) (conj Lx Head) (conj(proj2(proj1 Head))(proj1(proj1(proj2(proj2 Head))))) (proj1(proj1 Head))W Old pc u op Pc Site Fetch Call NC EndClock No Writer Byte Arena ltac:(lia)_).
intros root stack ev rec tail l ws kb C N X Buf Res _ Fields Key stamp Bundle.
destruct(classic(w2n op=244 \/w2n op=250))as[IsQuiet|OtherLaunch].
{ change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch.
exact(proj1(YiVy stamp input ctxt s0 k(lower+1)x u y pc(w2n op)ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb _ owns D U P Site Fetch Call ltac:(lia)IsQuiet End(proj1(Tables y Ly)) (proj2(proj2(proj2 Head))Past Lx(dec_clock x)eq_refl) (proj2(proj2(proj2(proj2 Old))))C N X Buf Arena Key Bundle)). }
destruct(classic(w2n op=241 \/w2n op=242))as[IsPaid|OtherPaid].
{ pose proof(YBk(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yw5 _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
destruct(Selected head x y j At Past On Run Next ltac:(lia) (proj1(proj1 Head))W pc u op AS NC N1 N2(fun B=>Skip(proj1 B))NK Pc Site Call EndClock Fetch IsPaid ev rec(proj1 X)Fr Gap)as(b0&p0&r0&n0&o0&a0&t0&l0&g0&m0&f0&i0&_&_&_&Carry).
assert(Target:YiQ bs tx msg fence first x ev).
{ destruct(classic(YtC x ev rec tail))as[Saved|Missing].
- exact(Yuz x bs tx msg fence first ev rec tail C(proj2(proj1 Head))Saved).
- exact(YuM head x bs tx msg fence first ev owns Query(proj1(Tables x Lx)) (YuQ head bs msg x ev rec tail(proj1(proj1(proj2(proj2 Head))))C Missing)). }
change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch.
refine(proj1(YiWe stamp input ctxt s0 k(lower+1)x u y pc(w2n op)ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb _ owns D U P Site Fetch Call ltac:(lia)IsPaid End(proj1(Tables y Ly)) (proj2(proj2(proj2 Head))Past Lx(dec_clock x)eq_refl) (proj2(proj2(proj2(proj2 Old))))C N X Buf Arena Key(Yfh bs tx msg fence first x a ev eq_refl Target)_ Bundle)).
intros h AtH En pre Prefix Time.
exists b0,p0,r0,n0,o0,a0,t0,l0,g0,m0,f0,i0.
exact(proj1(proj2(Carry(Yem x a ev eq_refl Buf)Arena h pre AtH En Prefix Time))). }
assert(CreateByte:w2n op=240 \/w2n op=245)by(clear -Byte OtherLaunch OtherPaid;cbn[Ypd List.In]in Byte;intuition congruence).
pose proof(YBk(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yw5 _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(YiDx input ctxt s0 k(lower+1)D U P WarmHead Cr head x y j At Past On Run Next ltac:(lia) (proj1(proj1 Head))W pc u op AS NC N1 N2(fun B=>Skip(proj1 B))NK Pc Site Call EndClock Fetch CreateByte Arena ev rec(proj1 X)Fr Gap(Yem x a ev eq_refl Buf))as Ready.
assert(Target:YiQ bs tx msg fence first x ev).
{ destruct(classic(YtC x ev rec tail))as[Saved|Missing].
- exact(Yuz x bs tx msg fence first ev rec tail C(proj2(proj1 Head))Saved).
- exact(YuM head x bs tx msg fence first ev owns Query(proj1(Tables x Lx)) (YuQ head bs msg x ev rec tail(proj1(proj1(proj2(proj2 Head))))C Missing)). }
change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch.
refine(proj1(YiWR stamp input ctxt s0 k(lower+1)x u pc(w2n op)ev rec root stack tail l bs pl rows n bo arr tx log buf msg fence first ws kb _ owns D U P Site Fetch Call ltac:(lia)CreateByte(proj1(Tables x Lx)) (proj2(proj2(proj2 Head))Past Lx a eq_refl) (proj2(proj2(proj2(proj2 Old))))C N X Buf Arena Key(Yfh bs tx msg fence first x a ev eq_refl Target)Res _ Bundle)).
intros d e Kind Hit Eq;exact(proj1(proj2(Ready d e Kind Hit(reached_trans _ _ _ _ _ _ Site Hit)Eq))).
Qed.
Theorem YiWi input ctxt s0 k head lower high bs pl rows n bo arr tx log buf msg fence first floor owns(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->lower<=high ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor ->w2n YG<=w2n bs ->Yjv head msg owns -> (forall x,reached driver head Yce x ->YbC x log) -> (forall x,Live x ->Y7 x bs tx msg fence first owns/\ Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yav x) -> (forall x,live_history Live head x ->Yam Yap x=true ->high+1+1<=clock x ->YhM start head bs pl rows n bo arr tx log buf msg fence first Live x) ->Yqx start(lower+1) ->Y1F start(lower+1) ->YiM9 head(lower+1)bs tx msg fence first Live ->YiWf start head(high+1)bs pl rows n bo arr tx log buf msg fence first Live ->YiWg start head(high+1)bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start At High U P Bound Geo Front Query Journal Tables Heads Light LaunchReady Pass Rule x y j Past On Run Next Low W Lx Hist Ly Old Diff.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(Heads x Hist On ltac:(lia))as Head.
split;[exact(Rule x y j Past On Run Next Low W Lx Hist Ly Old Head Diff)|].
intros pc u op a NC Pc Site Fetch Call End No Here Writer.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(proj1(path_mapped _ _ _ _ M Site))as Code.
destruct(Qb7.Yfo x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _(Yck head x Past)(while_body_run _ _ _ w Guard NZ Cl))as Inside.
destruct(Yg5L _ head(dec_clock x)y Code Inside Run)as[Fin|(q&result&Q&LocalSite&RunCall&EndClock)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done1&Fm&FinRun& ->).
destruct(Yaz YA Ybo mid)as(j' &J').
apply(YCC(dec_clock x)_ j(12+j')Code Run W).
exists mid,fin,j';split;[exact Sel|split;[exact Done1|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as<-.
change(evaluate(Yz,a)=(None,result))in RunCall.
rewrite Call in RunCall;injection RunCall as<-.
assert(TimeU:high+1<=clock u)by(rewrite EndClock in Low;exact Low).
destruct(Pass x Past On ltac:(lia)Lx Hist a u op eq_refl Here Fetch No Writer Call ltac:(lia))as(Move&Copy).
destruct(classic(List.In(w2n op)Yoi))as[IsLog|NotLog].
{ pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(Yme start x Yce(lower+1)M(Yaa _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
destruct(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(_&_&_&After&_).
destruct(YiTg input ctxt s0 k x a u y bs pl rows n bo arr tx log buf msg fence first op D M Site IsLog Fetch eq_refl End ltac:(lia) (proj1(proj1 Head))Old Arena(Copy(or_intror IsLog))After Call Move)as(Ch&LogMotion).
exact(conj Ch LogMotion). }
destruct(classic(w2n op=85 \/w2n op=255))as[Write|OtherWrite].
{ pose proof(proj1(proj1 Head))as Bank.
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&Launch&_&Buf&_).
pose proof Old as(Full&Stack&Owned&Order&Store).
pose proof(proj1 Exec)as(E&Cur&_).
assert(Chain:YaC x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X) &_).
assert(Entry:Yj a=Yj x)by reflexivity.
pose proof(YfR x a root stack ev rec tail l Nest(f_equal(@Yx _)Entry)(f_equal(@memaddrs 64 _)Entry)X)as Xa.
pose proof(proj1(Ygt start x bs tx msg fence first Full Stack Owned))as AllRes.
pose proof(Yib x a bs tx msg fence first _(f_equal(@memory 64 _)Entry) (f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)(proj2 AllRes ev rec tail Chain))as Res.
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x a _ Entry(Store ev rec tail Chain))as Storage.
assert(Buffer:Yad a ev)by(change(Yad(Yj a)ev);now rewrite Entry).
destruct(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(Runtime&_&Before&After&Warm&Core&Links&J&_).
pose proof(YBk(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yw5 _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
assert(NCp:~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)))by(intros[I _];contradiction).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
destruct Write as[IsStore|Destruct].
2:{ pose proof(proj1(proj2(proj2 Light)))as DestructSite.
pose proof(DestructSite head x y j At Past On Run Next ltac:(lia)Bank W pc u op AS NC N1 N2 NCp NK Pc Site Call EndClock Fetch Destruct ev rec(proj1 Xa)Fr Gap)as Cells.
change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Destruct in Fetch.
pose proof(Yi2 input ctxt s0 k a bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Site(Ygw a _ _ _ _ _ _ _ _ _ _ _ _ Runtime Core))as Layout.
pose proof(Yoz bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a(dec_clock x)eq_refl Warm)as Ax.
destruct(YWT x pc ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Ax(proj1 Xa))as(_&Child&_).
pose proof Runtime as(hp&_&_&_&Ptr&_).
assert(Ca:YaC a ev rec tail)by exact(conj E(conj Cur(Yhj x a ev rec _ eq_refl Spill))).
assert(Target:YiQ bs tx msg fence first x ev).
{ destruct(classic(YtC x ev rec tail))as[Saved|Missing].
- exact(Yuz x bs tx msg fence first ev rec tail Chain(proj2(proj1 Head))Saved).
- exact(YuM head x bs tx msg fence first ev owns Query(proj1(Tables x Lx)) (YuQ head bs msg x ev rec tail(proj1(proj1(proj2(proj2 Head))))Chain Missing)). }
pose proof(proj2(Ygt start x bs tx msg fence first Full Stack Owned)ev rec tail Chain ev rec(or_introl eq_refl))as Log.
destruct(YiVC input ctxt s0 k a u ev rec(lower+1)bs pl rows n bo arr tx log buf msg fence first root stack tail l hp D U P Site Fetch Call ltac:(lia)Layout Child(Yfh bs tx msg fence first x a ev Entry Target)J Cells Before After Ca Nest Xa Ptr Buffer Res(Yta x a bs tx msg fence first ev Entry Log) (YEJ x a Entry Order)(YzZ x a msg Entry Stack) (YDa x a bs tx msg fence first Entry Owned)Move Storage)as((Xu&_&Obs) &Post&Motion).
exact(conj(YiNk start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first Entry End ltac:(lia)Nest Spill Launch Xu Obs Post)(YiQt x a u y Entry End Motion)). }
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Light))))))as Writes.
pose proof(Writes head x y j At Past On Run Next ltac:(lia)Bank W pc u op AS NC N1 N2 NCp NK Pc Site Call EndClock Fetch IsStore ev rec(proj1 Xa)Fr Gap)as Cells.
change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite IsStore in Fetch.
destruct(YiUc input ctxt s0 k(lower+1)head x a u ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns D U P Site Entry Front Before After Query(proj1(Tables x Lx))Chain(proj2(proj1 Head)) (proj1(proj1(proj2(proj2 Head))))Core Warm Buffer J Stack Owned Links ltac:(lia)Cells Fetch Call Move Nest Xa Res Storage)as(Xu&Obs&Keep).
destruct(YiUb input ctxt s0 k(lower+1)head x a u ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns D U P Site Entry Front Before After Query(proj1(Tables x Lx))Chain(proj2(proj1 Head)) (proj1(proj1(proj2(proj2 Head))))Warm Buffer J Stack Owned Links ltac:(lia)Cells Fetch Call Move Nest Xa Res Storage(YiTn a u root stack ev rec tail l Nest Xa Obs Keep))as(Post&Motion).
exact(conj(YiNk start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first Entry End ltac:(lia)Nest Spill Launch Xu Obs Post)(YiQt x a u y Entry End Motion)). }
destruct(classic(YiTu(w2n op)))as[Byte|OtherByte].
2:{ assert(NotStationary:~YiMA(w2n op)).
{ unfold YiTu,YiMX in OtherByte;unfold YiMA;cbn[List.In];intuition congruence. }
pose proof(YiME _ Writer NotStationary NotLog(fun H=>OtherWrite(or_intror H)))as Byte.
destruct(YiWh input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first owns Live D At U P Query Tables LaunchReady x y j Past On Run Next ltac:(lia)W Lx Ly Old Head pc u op NC Pc Site Fetch Call EndClock No Writer Byte)as(Post&Motion&_);exact(conj Post Motion). }
pose proof(YiTy input ctxt s0 k head(lower+1)bs pl rows n bo arr tx log buf msg fence first floor owns Live D U P Bound Geo Front Query Journal Tables)as Step.
refine(YiTo start head x y a u(lower+1)bs pl rows n bo arr tx log buf msg fence first(YiTw start head bs pl rows n bo arr tx log buf msg fence first Live)YiTu op Step Past On ltac:(lia)_ eq_refl End ltac:(lia)Site Fetch Call ltac:(lia)Move Copy Byte(proj1(proj1 Head))Old _).
- exact(conj(conj Lx(conj Head(proj2(proj2(proj2(proj2 Old))))))(conj(proj2(proj1 Head))(proj1(proj1(proj2(proj2 Head)))))).
- intros root stack ev rec tail l Nest Chain X Buffer Res Storage Back.
destruct(classic(w2n op=71))as[Self|NotSelf].
{ change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Self in Fetch.
destruct(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(Runtime&_&Before&After&_&_&Links&_).
exact(YiTl input ctxt s0 k(lower+1)head x a u ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns D U P Site eq_refl Front Before After Query(proj1(Tables x Lx))Chain(proj2(proj1 Head)) (proj1(proj1(proj2(proj2 Head))))Runtime Links ltac:(lia)Fetch Call Move Nest X Res Storage Back). }
destruct(classic(w2n op=93))as[Is|Not].
2:{ destruct Byte as[[B93|B71]|[Acc|Load84]].
- contradiction.
- contradiction.
- destruct(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(_&_&_&After&Warm&Core&_&J&_).
unfold w2w in Fetch.
exact(YiTB input ctxt s0 k(lower+1) (w2n op)a u ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l D U P Site Acc(fun E=>Copy(or_introl E))Buffer Front Warm Core J After ltac:(lia)Fetch Call Move Nest X Res Storage Back).
- change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Load84 in Fetch.
destruct(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(_&_&Before&After&Warm&_&Links&J&_).
exact(YiTd input ctxt s0 k(lower+1)head x a u ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns D U P Site eq_refl Front Before After Query(proj1(Tables x Lx))Chain(proj2(proj1 Head)) (proj1(proj1(proj2(proj2 Head))))Warm Buffer J(proj1(proj2 Old)) (proj1(proj2(proj2 Old)))Links ltac:(lia)Fetch Call Move Nest X Res Storage Back). }
change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Is in Fetch.
destruct(proj2(proj2(proj2 Head))Past Lx a eq_refl)as(Runtime&_&Before&After&_&_&Links&J&Cap).
refine(YiUh input ctxt s0 k a u ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l D M Site After Links Fetch Call Move Nest X Res Storage Back _).
intros z(regions0&basecache&lencache&Rtcache&Ocache&Highcache&Apartcache&Cellcache).
destruct(YaK _ _ _ Nest)as((Frcache&Gapcache&_) &_).
refine(transient_packet_observe input ctxt s0 k a u ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first z D Site Fetch Call(proj1 X)Frcache Gapcache Runtime Before After J Cap _).
exists regions0,basecache,lencache;exact(conj Rtcache(conj Ocache(conj(or_intror(conj Highcache Apartcache))Cellcache))).
Qed.
Theorem YiWj input ctxt s0 k head lower high bs pl rows n bo arr tx log buf msg fence first floor owns(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->lower<=high ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor ->w2n YG<=w2n bs ->Yjv head msg owns -> (forall x,reached driver head Yce x ->YbC x log) -> (forall x,Live x ->Y7 x bs tx msg fence first owns/\ Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yav x) -> (forall x,live_history Live head x ->Yam Yap x=true ->high+1+1<=clock x ->YhM start head bs pl rows n bo arr tx log buf msg fence first Live x) ->Yqx start(lower+1) ->Y1F start(lower+1) ->YiM9 head(lower+1)bs tx msg fence first Live ->YiWf start head(high+1)bs pl rows n bo arr tx log buf msg fence first Live ->YiSd start head(high+1)bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start At High U P Bound Geo Front Query Journal Tables Heads Light LaunchReady Pass Rule x y j Past On Run Next Low W Lx Hist Ly Old Diff.
destruct(YiWi input ctxt s0 k head lower high bs pl rows n bo arr tx log buf msg fence first floor owns Live D At High U P Bound Geo Front Query Journal Tables Heads Light LaunchReady Pass Rule x y j Past On Run Next Low W Lx Hist Ly Old Diff)as(End&Other).
split;[exact(fun C=>proj1(End C))|]. intros pc u op a NC Pc Site Fetch Call EndFrame No Here Writer.
exact(proj1(Other pc u op NC Pc Site Fetch Call EndFrame No Here Writer)).
Qed.
End QpX.
Module QcWJ.
Import Qia QcPL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qoa Qd2 QuE QbSI QcE Qgp Qhh Qmj Qaa Qcm FrameIterationWork Qa3 Qap QfB QbJ QaG Qbp QaP QaH Qbu QCW Qai Qct QJ QfI Qux Qfb QN QG Qa2 Qih Qs7.
Import QkF QiM Qat Q8r QcD Qe5.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:YfQ).
Import ListNotations.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Definition YiWk(s t:T)child top ev rec tail bs pl rows n bo arr tx log buf msg fence first:=exists ws kb Y,YcU cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb Y/\ (forall b len,YnF s((child,top)::(ev,rec)::tail)b len ->Y b len) /\ (forall b len,YcF t ev b len ->Y b len).
Lemma YiWl(start s t:T)child top ev rec tail root stack bs pl rows n bo arr tx log buf msg fence first:YaC s child top((ev,rec)::tail) ->nested_frames root stack((child,top)::(ev,rec)::tail) ->Yv2 start s ->Ya9 t ev rec ->Yeu s t ev rec ->YiWk s t child top ev rec tail bs pl rows n bo arr tx log buf msg fence first ->Yim bs pl rows n bo arr tx log buf msg fence first t.
Proof.
intros Current Nested Head(Et&Ct&_)Obs(ws&kb&Y&Bundle&Old&Parent).
destruct(proj2 Head _ _ _ Current)as((_&_& (_&All&_) &_) &_).
pose proof(proj2(proj2 Current))as Ch.
inversion Nested as[|? stack0 ? ? ? ? ? N Fc Above0 Gap0];subst.
assert(C:spill_chain s ev rec((ev,rec)::tail)).
{ inversion Ch as[|? ? a b k m fs Kind Link Rest];subst.
destruct(spill_head _ _ _ _ Rest)as(rest&Eq);injection Eq as<- <- <-;exact Rest. }
assert(Full:YzI s tail)by exact(fun p r I=>All p r(or_intror I)).
destruct(YaK _ _ _ N)as(((_&Roof&_) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(YqU s t ev rec _ _ C(proj1(Yra _ _ _ _ _ N))Obs)as Sp.
assert(High:Yp3 s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Only:forall e q rest,YaC t e q rest ->e=ev/\q=rec/\rest=tail).
{ intros e q rest(E&R&Chain).
unfold YF in Et,E;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(YmQ t ev rec _ Sp _ Chain)as Eq;injection Eq as<-;auto. }
assert(Back:forall p r,List.In(p,r)tail ->forall b len,YcF t p b len ->YcF s p b len).
{ intros p r I;destruct(Ymh _ _ _ _ _ N p r I)as(Above&Fr).
exact(Y54 s t ev p r High Fr Above(Full p r I)). }
intros e q rest Next.
destruct(Only _ _ _ Next)as(-> & -> & ->).
apply(YiPV t bs pl rows n bo arr tx log buf msg fence first _ ws kb Y(proj1(YiQv bs pl rows n bo arr tx log buf msg fence first ws kb Y cacheTag t Bundle))).
intros p r[Pair|I]b len Item.
- injection Pair as<- <-;exact(Parent b len Item).
- apply Old;exists p,r;split;[right;now right|exact(Back p r I b len Item)].
Qed.
End TrackCache.
Import Parameters SourceSemantics.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiWm input ctxt s0 k cut head bs pl rows n bo arr tx log buf msg fence first(x y:T)j(Extra:Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start(cut+1) ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->YwX start cut ->reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->cut+1<=clock y ->Yb4 start x ->YbS(dec_clock x)y j ->Yv2 start x -> (forall child rec parent prev rest,YaC x child rec((parent,prev)::rest) ->YH parent ->w2n child+280<=w2n parent ->Ya9 y parent prev ->Yeu x y parent prev ->Extra/\ exists cacheTag ws0,Yay x ws0(fst cacheTag) /\ YiWk cacheTag x y child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first) ->Yim bs pl rows n bo arr tx log buf msg fence first y/\Yq8 x y/\ Extra.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Bx Step Full Effect.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO&SM&CB).
destruct(YiFT input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)as(child&rec&parent&prev&rest&root&stack&fp&Ex&N&Ch&L&Pk&PB&Fm&Buf&W&E&R3&R5&R6&R9&R8).
assert(Obs:Yeu x y parent prev)by(intros a A;exact(W a(or_introl A))).
assert(C:YaC x child rec((parent,prev)::rest))by exact(conj(proj1(proj1 Ex))(conj(proj1(proj2(proj1 Ex)))Ch)).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Ymh _ _ _ _ _ N parent prev(or_introl eq_refl))as(Above&Fr).
pose proof N as N0.
inversion N0 as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
destruct(YaK _ _ _ Sub)as((_&Gap&_) &_).
assert(St:Ya9 y parent prev)by exact(conj R5(conj R6(conj E R8))).
destruct(Effect child rec parent prev rest C Fr ltac:(lia)St Obs)as(More&tag&w&AtX&Post).
split;[exact(YiWl tag start x y child rec parent prev rest _ _ bs pl rows n bo arr tx log buf msg fence first C N Full St Obs Post)|].
split;[|exact More].
destruct Post as(ws1&kb&Y&Bundle&_).
pose proof(proj2(YiQv bs pl rows n bo arr tx log buf msg fence first ws1 kb Y tag y Bundle))as AtY.
intros hp ws item next Top0 Initial0 Final0.
destruct(live_cache_unique x w(fst tag)ws item AtX Initial0)as(_&Eq).
destruct(live_cache_unique y ws1(fst tag)ws next AtY Final0)as(_&Eq2).
subst item next;intros base len Min Size Bound Clear;exact Clear.
Qed.
End QcWJ.
Module QcWK.
Import QZ Qaa.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QhD Qb2 QJn QT QU Qx5 Qap QQ QvD QbEB Qay Qnc QaR QN Qau Qao.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Import ListNotations.
Import QjU Qaa QcP QcTl QeR QazI QaT.
Lemma YiWn {F}(s t:state 64 F)bs tx msg fence first hp old fresh warm owns:YIA s bs tx msg fence first hp old fresh warm owns ->memaddrs t=memaddrs s ->be t=be s -> (forall a,Yi1 bs tx msg(old++fresh)a ->memory t a=memory s a) ->account_snapshot s t bs tx.
Proof.
intros(_&_&_&BT&TF&FM&MF&FH&_&_&Bl&_&_&Group&_)D B Keep.
refine(Y7Z s t bs tx hp old D B Bl _ _).
- intros i J;unfold Yl;apply Keep;left;unfold YD.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros r Old.
assert(I:List.In r(old++fresh))by(apply in_or_app;auto).
split;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|].
intros b len a Seg Cell;apply Keep;do 3 right;exists r,b,len;auto.
Qed.
Lemma YiWo {F}(s t:state 64 F)child bs tx msg fence first bound account storage(owns:word 64->N->Prop):mapped s ->Ya s(strlit "child")child ->YH child ->YfF s bound child account storage ->Ybi s child msg ->Y7 s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->evaluate(YiJ,s)=(None,t) ->account_snapshot s t bs tx.
Proof.
intros M Ch Fr Access Links Rt Bs Tx Msg Call.
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&Byte&_).
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YYa s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yaz YA(Yh guestFn_rollback_child_access)en)as(k&Debit).
destruct(YfRA en last bs tx msg fence first owns child bound account storage ret k M Name Fr(Yi5 s en bound child account storage eq_refl Access)Links(Yji s en bs tx msg fence first owns Rt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))Bs Tx Msg Body Debit)as(_&_&_&_&hp&o&f&Layout&Cold).
refine(Ych s en(set_locals(locals s)last)bs tx(Yej s s en bs tx eq_refl(Yjc s bs tx))_).
exact(YiWn en(set_locals(locals s)last)bs tx msg fence first hp o f[account;storage]owns Layout D Byte Cold).
Qed.
End QcWK.
Module QcWL.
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
Import QeR Qn9 QTb QaR QN Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import ListNotations.
  Definition YiWp(owns:word 64->N->Prop) (h top b:word 64)len:=owns b len \/ (w2n h<=w2n b/\24<=len/\w2n b+len<=w2n top).
Lemma YiWq {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first h top os fs ws owns:w2n h<=w2n top ->Yhe s bs pl rows n bo arr tx log builder msg fence first h os fs ws ->Yhe t bs pl rows n bo arr tx log builder msg fence first top os fs ws ->Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first(YiWp owns h top).
Proof.
intros Grow(H&_&_&_&_&_&_&Room&_&_&O&R&W&Group&_) (Pt&Al&Max&Bl&Tx&Fence&Msg&Top&Bs&Ts&Ot&Rt&Wt&Gt&Unique&_) (h' &os' &fs' &ws' &H' &_&_&_&_&_&_&_&_&_&O' &R' &W' &Group' &_&Bounds').
unfold Yn in H';rewrite H in H';injection H' as<-.
assert(Os:os=os').
{ apply(Yxk s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(Yxk s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
assert(Ws:ws=ws').
{ apply(Yxk s h h msg _ ws ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_intror I)))). }
subst os' fs' ws';exists top,os,fs,ws.
refine(conj Pt(conj Al(conj Max(conj Bl(conj Tx(conj Fence(conj Msg(conj Top(conj Bs(conj Ts(conj Ot(conj Rt(conj Wt(conj _(conj Unique _))))))))))))))).
2:{ intros b len[I|(Low&Size&End)].
- specialize(Bounds' b len I);lia.
- split;[lia|auto]. }
split;[|exact(proj2 Gt)];intros item I;split;[exact(proj1(proj1 Gt item I))|].
intros b len c k[Old|(Floor&_)]Seg.
- exact(proj2(proj1 Group' item I)b len c k Old Seg).
- right;pose proof(proj2(proj2(YKA s h item c k(proj1(proj1 Group item I))Seg)));lia.
Qed.
End QcWL.
Module QcWM.
Import QaD QcWK QcP.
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
Import QyT Qbxu Qbbu QbOt Qbbt Qas QZ Qa4 QU Qmt QDW Qwr Qmj Qap QfB QrX QaE QnT QeR QQ QY5 Qm4 QcWL Qn9 Qfb Qey Qbh QN Qau QbAX Qae QkF QiM Qat QcD.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque Yi evaluate.
Import ListNotations.
Theorem YiWr {F}(s t:state 64 F)child parent previous bs pl rows n bo arr tx log buf msg fence first ws kb X:let builder:=BuilderKeyBuffer buf in mapped s ->YH parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->YeN s parent previous bs pl rows n bo arr tx log builder msg fence first ->Ycx s bs tx msg fence first[(parent,previous)] ->YcG s parent previous ->YLj s parent bs pl rows n bo arr tx log builder msg fence first ->Ywe s parent fence ->w2n log+YP<=w2n tx -> (forall b len,YcF s parent b len ->X b len) ->YcU cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->evaluate(Ydt,s)=(None,t) ->account_snapshot s t bs tx/\exists hp top,Yn s hp/\Yn t top/\ YcU cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb(YiWp X hp top).
Proof.
intros builder M Fr Above Ch Ix Chain Pk Logs Floor After Parent(RT&item&address&L& (Placed&Prefix) &Gaps&Loc&High&Rows&Saved&Pin)E.
assert(ItemAway:Yau(YcF s parent)item).
{ intros b len c k A Seg;exact(High b len(Parent b len A)c k Seg). }
assert(RowAway:forall q,List.In q L ->Yau(YcF s parent)q).
{ intros q I b len c k A Seg;exact(Saved q I b len c k(or_introl(Parent b len A))Seg). }
pose proof Prefix as(Cache&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep).
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&_).
pose proof(YgWf s t child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Chain(or_introl eq_refl)Pk M Fr Above Ch Ix Logs Floor hp old fresh warm(conj Lay(proj2 Ix))E)as Keep.
destruct(Yf74 s t hp M H A Max E)as(top&Pt&Al&Span).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(Keys:forall k,List.In k[strlit "ws";journal_key;strlit "journal";strlit "journal_cap";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;refine(YbU k _(YbM k 12)_ _ s t _(proj1 M)E).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity. }
assert(Early:forall a,w2n a+8<=w2n fence ->memory t a=memory s a)by(intros;apply Keep;left;now right).
assert(LK:forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a)by(intros;apply Keep;left;left;left;now left).
assert(Protected:forall r,Yau(YcF s parent)r ->forall b len a,YV r b len ->YD b len a ->w2n b+len<=w2n hp ->memory t a=memory s a).
{ intros r Away b len a Seg Cell End;apply Keep;right;unfold YD in Cell;split;[lia|].
intros p k Alloc;pose proof(Away p k b len Alloc Seg)as Clear;unfold YU in Clear;lia. }
pose proof(Ysg s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay Pt Al Span(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte LK)as Post.
split.
{ refine(YiWn s t bs tx msg fence first hp old fresh warm(YS bs pl rows n bo arr tx log builder fence first)Lay Dom Byte _).
intros a Case;apply LK;destruct Case as[C|[C|[C|(q&b&len&I&Seg&Cell)]]].
- now left.
- right;now left.
- right;right;now left.
- do 3 right;exists q,b,len;split;[apply in_or_app;auto|auto]. }
exists hp,top;refine(conj H(conj Pt(conj _ _))).
{ exact(YiWq s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm X(proj1 Span)Lay Post RT). }
exists item,address,L;refine(conj(conj _ _)(conj Gaps(conj Loc(conj _(conj _ _))))).
3:{ intros b len[I|(Low&_)]c k Seg;[exact(High b len I c k Seg)|].
destruct Cache as(h&H0&_&_&Base&C0).
unfold Yn in H,H0;rewrite H in H0;injection H0 as<-.
right;exact(N.le_trans _ _ _(proj2(proj2(Yl7 s hp ws item Base C0 c k(or_intror Seg))))Low). }
4:{ split;[|exact Pin]. intros q I b len c k[[Old|(Low&_)]|Region]Seg.
- exact(Saved q I b len c k(or_introl Old)Seg).
- pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
pose proof(proj1(YE6 s bs pl rows n bo arr tx log builder msg fence first L q Ext I hp old fresh warm Lay))as R.
right;exact(N.le_trans _ _ _(proj2(proj2(YKA s hp q c k R Seg)))Low).
- exact(Saved q I b len c k(or_intror Region)Seg). }
{ apply(Yhg s t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros;apply Early;lia. }
2:{ refine(YgWg s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(YpT tx cacheTag)hp top old fresh warm L Rows Lay After Dom Byte _(Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))_ Pt Al Span).
- intros k I;apply Keys;cbn in I|-*;tauto.
- intros a[[B|[T|[Msg|(r&b&len&I&S&W)]]]|J].
+apply Early;unfold YD in B;lia.
+apply Early;unfold YD in T;lia.
+apply LK;right;right;now left.
+apply in_app_or in I as[Inner|Outer].
2:{ apply LK;do 3 right;exists r,b,len;auto. }
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
destruct(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl Inner)))as((Base&Width&Wide&Rep) &_).
exact(Protected r(RowAway r Inner)b len a S W(proj2(proj2(YcE s hp _ _ _ _ Rep Base Wide b len S)))).
+apply Early;unfold YD in J;lia. }
split.
+destruct Cache as(h&H0&_&_&Low&C0).
unfold Yn in H,H0;rewrite H in H0;injection H0 as<-.
exists top;split;[exact Pt|split;[exact Al|split;[exact(proj2 Span)|split;[exact Low|]]]].
refine(Yjd s t hp top ws item C0(proj1 Span) (Keys _(or_introl eq_refl))Dom Byte _).
intros b len a[(-> & ->)|Seg]Cell.
*pose proof Placed as(_&_&_&tab&_&_&_&_&Id&End&_).
pose proof C0 as(_& (_&Slot) &_&Earlier&_).
unfold Yl in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
apply Early;unfold YD in Cell;lia.
*exact(Protected item ItemAway b len a Seg Cell(proj2(proj2(Yl7 s hp ws item Low C0 b len(or_intror Seg))))).
+split;[exact Apart|split;[exact KeyBuf|exists top,old,fresh,warm;split;[|exact Sep]]].
exact Post.
Qed.
Theorem YiWs(s t:state 64 HostMemory.HostMemory)child parent previous bs pl rows n bo arr tx log buf msg fence first ws kb X:let builder:=BuilderKeyBuffer buf in mapped s ->YH parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->YeN s parent previous bs pl rows n bo arr tx log builder msg fence first ->Ycx s bs tx msg fence first[(parent,previous)] ->YcG s parent previous ->YLj s parent bs pl rows n bo arr tx log builder msg fence first ->Ywe s parent fence ->w2n log+YP<=w2n tx ->Yi25 s parent -> (forall b len,YcF s parent b len ->X b len) ->YcU cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->evaluate(Ydt,s)=(None,t) ->account_snapshot s t bs tx/\exists Y,YcU cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb Y/\ (forall b len,X b len ->Y b len) /\ (forall b len,YcF t parent b len ->Y b len).
Proof.
intros builder M Fr Above Ch Ix Chain Pk Logs Floor After Big Parent Start Run.
destruct(YiWr s t child parent previous bs pl rows n bo arr tx log buf msg fence first ws kb X M Fr Above Ch Ix Chain Pk Logs Floor After Parent Start Run)as(Snap&hp&top&Ptr&Stop&Next).
split;[exact Snap|].
exists(YiWp X hp top);split;[exact Next|split;[intros;now left|]].
pose proof(proj1 Start)as(h&_&_&_&H&Al&Max&_).
pose proof(Ydo s hp h Ptr H)as Eq;subst h.
destruct(YhHg s t parent previous hp child M Fr Above(proj1(proj1 Ix))Ch Ptr Max Al Pk Run)as(Extent&Del&l&Pre&Post&Vec).
intros b len[I|(v&cap&Slot&Data&Size&Small&Low& ->)].
- destruct(Del b len I)as[Old|New].
+left;apply Parent;now left.
+right;exact(conj New(Extent top Stop b len I)).
- rewrite Post in Slot;injection Slot as<-.
destruct(Vec top Stop b cap Data Size Small)as[(D&C)|(AboveHp&End&_& [Min|One])].
+left;apply Parent;right;exists l,cap;auto 8.
+right;split;[exact AboveHp|split;[lia|exact End]].
+destruct Pk as(_&_&_&_&_&_&_&_&_&_& (q&d0&count&cap0&Slot0& (Data0&_) &_) &_).
rewrite Pre in Slot0;injection Slot0 as<-;exfalso;exact(Big l d0 Pre Data0 One).
Qed.
End TrackCache.
End QcWM.
Module QcWN.
Import QcP.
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
Import QI8 Qas QU Qmt Qmj Qap QfB QbJ QrX QaE QUO QQ Qm4 QcWJ QcWM QcQH QIa Qux Qey QN QkF QiM Qat.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:YfQ).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Theorem YiWt(s u z:T)child top parent prev rest bs pl rows n bo arr tx log buf msg fence first ws kb:let builder:=BuilderKeyBuffer buf in let X:=YnF s((child,top)::(parent,prev)::rest)in YaC s child top((parent,prev)::rest) ->YtB s msg ->Yu7 s ->YH parent ->w2n child+280<=w2n parent ->YcG u parent prev ->mapped u ->Ya u(strlit "child")child ->YeN u parent prev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ydt,u)=(None,z) ->YiIF s u parent ->w2n log+YP<=w2n tx ->YcU cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb X ->account_snapshot u z bs tx/\YiWk cacheTag s z child top parent prev rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros builder X C Floor Order Fr Gap Full M Ch I Run Prefix After Seed.
pose proof(proj1 Seed)as Ru.
destruct(YiII s u parent Prefix)as(Back&Headers).
assert(Big:Yi25 u parent).
{ intros l data Slot Data One.
destruct(Headers l data 1 Slot Data One)as(Old&Base&Cap).
exact(proj1(proj1(proj2(Order child top _ C)))l data Old Base Cap). }
assert(Both:forall b len,YcF u parent b len ->X b len/\w2n msg+176<=w2n b).
{ intros b len A;pose proof(Back b len A)as Old.
split;[exists parent,prev;split;[right;now left|exact Old]|exact(Floor child top _ C parent prev(or_intror(or_introl eq_refl))b len Old)]. }
assert(Chain:Ycx u bs tx msg fence first[(parent,prev)]).
{ exists X;split;[exact Ru|].
intros p r[Eq|[]]b len Part;injection Eq as<- <-;exact(Both b len(or_introl Part)). }
assert(LogSpace:Ykl u bs tx msg fence first parent).
{ intros l data cap Slot Data Size Small Low.
assert(A:YcF u parent data(8*cap))by(right;exists l,cap;auto 8).
destruct(Both _ _ A)as(Item&High);split;[exact High|exists X;auto]. }
destruct(YCH u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(h&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_&_&FM&MF&FH&_).
change(w2n h<=scratchStart)in Limit.
destruct(YfzT u bs pl rows n bo arr tx log builder msg fence first parent prev Fr Full FM ltac:(lia)LogSpace)as(Logs&Base).
destruct(YiWs cacheTag u z child parent prev bs pl rows n bo arr tx log buf msg fence first ws kb X M Fr Gap Ch I Chain Full Logs Base After Big(fun b len A=>proj1(Both b len A))Seed Run)as(Snap&Post).
split;[exact Snap|exists ws,kb;exact Post].
Qed.
Lemma YiWu(s z t:T)child top parent prev rest bs pl rows n bo arr tx log buf msg fence first:YiWk cacheTag s z child top parent prev rest bs pl rows n bo arr tx log buf msg fence first ->YiIF z t parent -> (forall ws kb Y,YcU cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb Y ->YcU cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb Y) ->YiWk cacheTag s t child top parent prev rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros(ws&kb&Y&Bundle&Old&New)Headers Pass.
exists ws,kb,Y;split;[now apply Pass|split;[exact Old|]].
intros b len A;exact(New b len(proj1(YiII z t parent Headers)b len A)).
Qed.
End TrackCache.
End QcWN.
Module QcWO.
Import QcP Qra.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QYN QyT QbNd Qas QVS Qgl Qag Qap QfB QaE QQ Qct Qab QlZ QcQO QcWN QcWJ QcQP QcQH Qfb QpW Qnc QN Qdu QkF QiM Qat.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:YfQ).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition storage_keys:=Yzh++[strlit "ws";strlit "journal_n";strlit "journal";strlit "journal_cap"].
Lemma YiWv(s t:S)stmt r bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->evaluate(stmt,s)=(r,t) -> (forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->YcU cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->YcU cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros Before After Run Keys Low(RT&item&address&L& (Placed&Prefix) &Gaps&Loc&High&Rows&Sep).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Tables:forall k,List.In k Ynv ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k I;apply Keys;apply in_or_app;left;cbn in I|-*;tauto).
split.
{ refine(Yji s t _ _ _ _ _ _ RT D B _ Low).
intros k I;apply Keys;apply in_or_app;now left. }
exists item,address,L;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
- apply(Yhg s t ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix Placed).
pose proof Prefix as(_&_&_&hp&_&_&_& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
change(w2n hp<=scratchStart)in Max.
intros q _ Bound;apply Low;lia.
- refine(YzN ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s t Tables _ D B Low Prefix).
apply Keys;apply in_or_app;right;now left.
- refine(Yfvp bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(YpT tx cacheTag)L Before After s t stmt r Rows Run Tables _ Low).
intros k I;apply Keys;apply in_or_app;right;now right.
Qed.
Lemma YiWw(z y:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped z ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya9 y ev rec -> (Yj y=Yj z \/exists h u,Yj h=Yj z/\ evaluate(Yyh,h)=(None,u) /\Yj y=Yj u) ->YcU cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->YcU cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L M Fr Lo Room St Exit Seed.
pose proof(YiIf z y ev rec M Fr Lo Room St Exit)as(_&_&Kept&_).
destruct Exit as[Eq|(h&u&H&Run&Y)].
- exact(pinned_frame cacheTag z y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B L Eq Seed).
- assert(Mh:mapped h)by(change(mapped(Yj h));now rewrite H).
apply(pinned_frame cacheTag u y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B L Y).
refine(YiWv h u Yyh None _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B L Run _ _(pinned_frame cacheTag z h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B L H Seed)).
+intros k I;set(allow:=fun f=>bool_decide(f=strlit "frame_exception") ||bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yao k allow _(Yyh,h)(proj1 Mh)_ _ _ Run);destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]];vm_compute;reflexivity.
+intros a End;rewrite<-(f_equal memory Y:memory y=memory u),(f_equal memory H:memory h=memory z).
apply Kept;lia.
Qed.
Lemma YiWx(z y:S)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped z ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya9 y ev rec -> (Yj y=Yj z \/exists h u,Yj h=Yj z/\ evaluate(Yyh,h)=(None,u) /\Yj y=Yj u) ->YcU cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X ->QcP.account_snapshot z y bs tx.
Proof.
intros B L M Fr Lo Room St Exit Seed.
pose proof(YiIf z y ev rec M Fr Lo Room St Exit)as(_&_&Kept&_).
destruct Exit as[Eq|(h&u&H&Run&Y)].
- exact(Yej z z y bs tx Eq(Yjc z bs tx)).
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
refine(Yej z u y bs tx Y(Ych z h u bs tx(Yej z z h bs tx H(Yjc z bs tx)) (Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X h u(pinned_frame cacheTag z h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B L H Seed)D Byte _))).
intros a End;rewrite<-(f_equal memory Y:memory y=memory u),(f_equal memory H:memory h=memory z).
apply Kept;lia.
Qed.
Lemma YiWy(x z y:S)child top ev rec rest bs pl rows n bo arr tx log buf msg fence first:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped z ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya9 y ev rec -> (Yj y=Yj z \/exists h u,Yj h=Yj z/\ evaluate(Yyh,h)=(None,u) /\Yj y=Yj u) ->YcG z ev rec ->YiWk cacheTag x z child top ev rec rest bs pl rows n bo arr tx log buf msg fence first ->YiWk cacheTag x y child top ev rec rest bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros B L M Fr Lo Room St Exit Full Resume.
refine(YiWu cacheTag x z y child top ev rec rest bs pl rows n bo arr tx log buf msg fence first Resume _ _).
- destruct Resume as(ws&kb&Y& (Rt&_) &_).
destruct Rt as(hp&_&_&_&Ptr&_&Limit&_).
change(w2n hp<=scratchStart)in Limit.
pose proof(YiIg z y ev rec Fr Lo Room(YiIf z y ev rec M Fr Lo Room St Exit))as(_&_&Keep&_).
apply(YiIG z y ev rec Full).
intros a A;apply Keep.
destruct(YAd z ev rec hp a(YfC z ev rec Full)Fr Ptr A)as[H|H];[left;lia|now right].
- intros ws kb Y;exact(YiWw z y ev rec _ _ _ _ _ _ _ _ _ _ _ _ ws kb Y B L M Fr Lo Room St Exit).
Qed.
End TrackCache.
End QcWO.
Module QcWP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qat Qau Qae QZ QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QaJ.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import QaE Qx2 Qb55 QzU QbE Qb90 Qb9S QazI QlC Qbi Qbm Qa9 Qbh QaD.
  Theorem YiWz {F}(x y:state 64 F)bs pl rows n bo arr tx log address builder msg fence first prior:YsC x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior ->YLa x y log ->w2n bs+80<dimword 64/\ exists hp old,List.Forall2(YaU x bs)(block_rows++[YaL])old/\ Ycf(fun b len=>b=bs/\len=80)x y/\ forall q,List.In q old ->Ybl x hp q/\Ycf(YV q)x y.
Proof.
intros(count&inners&N&_& (_&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &Hist& (hp&old&fresh&warm&Lay) &_&Ext&Cv)Pass.
pose proof Lay as(H&Al&Lim&BsTx&_&_&_&_&_&_&Bl&Bind&_&_&ND&Bounds).
destruct(Ext hp old fresh warm Lay)as(Group&Diff).
set(allrows:=inners++fresh).
destruct(Yf2a(fun _=>True)allrows)as(items&Unique&Sub&Cover).
assert(Journal:forall i tab,w2n i<w2n count ->Yl x(YhU log i)0=Word tab ->List.In tab(map Yo items)).
{ intros i tab Lt T;apply Cover;[exact I|].
destruct(Hist i Lt)as(t&key&val&Sl&_&_&Known);rewrite T in Sl;injection Sl as<-.
apply in_map_iff.
assert(SlotMember:forall off,List.In off[16;32;48;64] ->Yl x tx off=Word tab ->exists r,Yo r=tab/\List.In r allrows).
{ intros off Io S;destruct(YY2 off Io)as(spec&Tin&_&Eq);subst off.
destruct(Ybv x tx _ _ spec Bind Tin)as(pre&q&post&E& ((_&Sq) &_)).
exists q;split;[congruence|unfold allrows;apply in_or_app;right;rewrite E;apply in_elt]. }
destruct Known as[(off&Io&_&S)|[Eq|Reg]].
+apply(SlotMember off);[cbn in Io|-*;tauto|exact S].
+apply(SlotMember 32);[cbn;auto|congruence].
+destruct(Cv tab Reg)as(q&I&E);exists q;split;[exact E|unfold allrows;apply in_or_app;now left]. }
assert(Inside:forall r,List.In r items ->List.In r(inners++(old++fresh)++warm)).
{ intros r Ir;destruct(Sub r Ir)as(J&_);apply in_app_or in J as[J|J];apply in_or_app;[now left|right].
apply in_or_app;left;apply in_or_app;now right. }
assert(Protect:forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n hp -> (forall r,List.In r items ->forall c k,YV r c k ->YU b len c k) ->forall a,YD b len a ->memory y a=memory x a).
{ intros b len Low Size End Away.
assert(Fit:forall h,Yn x h ->w2n b+len<=w2n h).
{ intros h P;unfold Yn in H,P;rewrite H in P;now injection P as<-. }
refine(proj2(Pass b len(fun _=>False)Low Size Fit _)).
exists hp,items,count;refine(conj H(conj Al(conj Lim(conj N(conj _(conj Unique(conj Journal _))))))).
- split.
+intros r Ir;destruct(proj1 Group r(Inside r Ir))as(R&Apart);split;[exact R|].
intros d l c k[[-> ->]|[-> ->]]Seg.
*exact(Away r Ir c k Seg).
*apply(Apart log YP c k);[|exact Seg].
left;left;right;right;right;left;right;split;reflexivity.
+intros r q Ir Iq;exact(proj2 Group r q(Inside r Ir)(Inside q Iq)).
- intros t Bad;contradiction. }
assert(Bs:YS bs pl rows n bo arr tx log builder fence first bs 80)by(left;left;left;split;reflexivity).
split;[pose proof(w2n_lt tx);lia|].
exists hp,old;split;[exact Bl|split].
- intros b len a(-> & ->)C;destruct(Bounds bs 80 Bs)as(L&K&E).
exact(Protect bs 80 L K E(fun r Ir c k S=>proj2(proj1 Group r(Inside r Ir))bs 80 c k Bs S)a C).
- intros q Iq.
assert(J:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now left).
assert(Q:List.In q(inners++(old++fresh)++warm))by(apply in_or_app;now right).
pose proof(proj1(proj1 Group q Q))as Ready;split;[exact Ready|].
intros b len a Seg C;destruct Ready as(L&_&Wide&Live).
destruct(YcE x hp _ _ _ _ Live L Wide b len Seg)as(B&K&E).
refine(Protect b len B K E _ a C).
intros r Ir c k S;refine(proj2 Group r q(Inside r Ir)Q _ b len c k Seg S).
destruct(Sub r Ir)as(Ir0&_);apply in_app_or in Ir0 as[I0|I0];[exact(Diff r q I0 J)|].
rewrite<-List.app_assoc in ND;intros Eq.
apply(YeXB old _ q r ND Iq(in_or_app _ _ _(or_introl I0)));now symmetry.
Qed.
Import QcTl QcP QfJ Qlx Qm2 Qab Qaa Qas.
Lemma YiX0 {F}(x ep fin t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames:Yf9 bs pl rows n bo arr tx log buf msg fence first x frames ->evaluate(epilogue_call,x)=(None,ep) ->YLa x ep log ->evaluate(YoO,ep)=(None,fin) ->Yj t=Yj fin ->account_snapshot x t bs tx.
Proof.
intros(_&_&_&address&lo&prior&_&R&_)Epi Pass Root End.
destruct(YiWz x ep bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first prior R Pass)as(Fit&hp&old&Rows&Block&Keep).
destruct(evaluate_invariants _ _ _ _ Epi)as(D&_&B&_).
destruct(evaluate_invariants _ _ _ _ Root)as(D1&_&B1&_).
refine(Yej x fin t bs tx End _).
refine(Y7Z x fin bs tx hp old(eq_trans D1 D)(eq_trans B1 B)Rows _ _).
- intros i Bound;unfold Yl;rewrite(YO6 ep fin Root).
apply(Block bs 80 _(conj eq_refl eq_refl)).
unfold YD;rewrite Yq by lia;lia.
- intros q I;destruct(Keep q I)as(Q&Same);split;[exact Q|].
intros b len a Seg C;rewrite(YO6 ep fin Root);exact(Same b len a Seg C).
Qed.
End QcWP.
Module QcWQ.
Import Qaa QcWP QcTl QcP.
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
Import alignment.
Import QaD QfL Qml QyT Qbbm Qas QZ Qdz Qag Qdv QUD QzU Qb51 Qyg QaE QnT QQ Qab QcF QlZ Qb9T Qfb QjJ QaJ QN Qau Qo3 QaT Qae Qcp QkF QiM Qat QcD.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate Yi.
Lemma YiX1 {F}(x y:state 64 F):mapped x ->witer journal_guard journal_body x y ->be y=be x/\FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws").
Proof.
intros M Run;enough(mapped y/\be y=be x/\FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws"))by tauto.
induction Run as[|w wv r u Wi(Mw&Byte&Name)Guard Nz Tick B Rr];[auto|].
split;[exact(YI _ _ _ _ B Mw)|split].
- destruct(evaluate_invariants _ _ _ _ B)as(_&_&E&_);exact(eq_trans E Byte).
- refine(eq_trans _ Name).
exact(Yao _ _(proj1 decoder_keeps_ws) (journal_body,dec_clock w)(proj1 Mw)ltac:(vm_compute;reflexivity)_ _ B).
Qed.
Theorem YiX2 {F}(x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first floor ws kb X:mapped x ->Yav x ->YbW bs tx log bo arr floor ->witer journal_guard journal_body x y ->YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->YcU cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X/\QcP.account_snapshot x y bs tx.
Proof.
intros M Links Bounds Run(Rx0&item&address&L& (Placed&C) &Gaps&Loc&High& (prior& (rn&State) &Floor) &Saved&Pin).
pose(builder:=BuilderKeyBuffer buf).
pose(lo:=YpT tx cacheTag).
pose proof Bounds as(Before&Aft&Bo&Arr&_).
assert(After:w2n log+YP<=w2n tx)by lia.
pose proof State as(N&Cap&Dir&Hist&Rm&O&Ext0&Cv0).
pose proof Rm as(h0&os0&fs0&ws0&_&_&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&Bounds0).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp&outer&members&_&_&Id0& (_& (_&SlotO) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite<-Id0;exact SlotO. }
destruct(YNj x y bs pl rows n bo arr tx log buf address msg fence first floor M Links Bounds(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State)))Run)as(_&_& (_&_&Dom&Mono) &Preserve&Pass).
pose(owns:=YnU ws item bs pl rows n bo arr tx log builder fence first).
pose proof(YG4 x ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Rt.
assert(Rx:YsC x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first prior)by(exists rn,L;exact State).
split.
2:{ destruct(YiWz x y bs pl rows n bo arr tx log address builder msg fence first prior Rx Pass)as(Fit&heap&tabrows&Bl&Block&Keep).
refine(Y7Z x y bs tx heap tabrows Dom(proj1(YiX1 x y M Run))Bl _ Keep).
intros i Bound;unfold Yl;apply(Block bs 80 _(conj eq_refl eq_refl)).
unfold YD;rewrite Yq by lia;lia. }
assert(Reg:YS bs pl rows n bo arr tx log builder fence first log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(proj1(Bounds0 _ _ Reg))as Low.
pose proof(Yes5 x y tx first log(n2w 0)address prior rn bs pl rows n bo arr builder msg fence first L M ltac:(lia)Ord Low Cap N Dir Hist Reg Before After Rm O Ext0 Cv0 Run)as Ry.
destruct(YgWR y bs pl rows n bo arr tx log address builder msg fence first lo prior Ry Floor)as(L' &Rows&Only).
pose proof State as(_&_&_&_& (h&old&fresh&warm&Lay) &_&Ext&Cv).
pose proof(proj1(Ext h old fresh warm Lay))as(Each&_).
pose proof(proj1 C)as(hp&H&Al&Lim&Base&Cache).
pose proof Cache as(_& (_&Slot) &_&Earlier&_).
pose proof Placed as(l&u&_&tab&_&_&_&_&Id&End&_).
unfold Yl in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
assert(WS:88<=w2n ws)by(unfold sourceBase in Base;lia).
set(early:=n2w 88:word 64).
set(span:=w2n bs+80-88).
assert(E:YS bs pl rows n bo arr tx log builder fence first early span)by(left;left;right;right;right;right;right;split;reflexivity).
assert(Replay:forall b len, (b=early/\len=span) \/YoH ws item b len -> (forall a,YD b len a ->memory y a=memory x a) /\ (forall top r,Yn y top ->Ybl y top r ->YgF prior(Yo r) ->forall c k,YV r c k ->YU b len c k)).
{ intros b len Choice.
refine(YgWT x y bs pl rows n bo arr tx log address builder msg fence first prior owns b len Rx Rt _ Pass _).
- destruct Choice as[(-> & ->)|S];[left;exact E|now right].
- intros top r P Ready Registered c k Seg.
destruct(Cv _ Registered)as(q&I&A).
destruct(Each q(in_or_app _ _ _(or_introl I)))as(Q&Away).
assert(q=r)by exact(Yba x h top q r Q Ready A);subst q.
destruct Choice as[(-> & ->)|[(-> & ->)|S]].
+exact(Away _ _ _ _ E Seg).
+pose proof(Away _ _ _ _ E Seg)as Clear.
unfold YU,early,span in*;change(w2n(n2w 88:word 64))with 88 in Clear;lia.
+exact(Saved r I b len c k(or_intror(or_intror S))Seg). }
assert(New:Yay y ws item).
{ pose proof Ry as(_&_&_&_&_&_& (stop&os&fs&wm&Ptr&Align&Bound&_) &_).
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Lim))))as(p&P&Grow&_).
unfold Yn in Ptr;rewrite Ptr in P;injection P as<-.
exists stop;refine(conj Ptr(conj Align(conj Bound(conj Base _)))).
destruct(YiX1 x y M Run)as(Byte&Name).
refine(Yjd x y hp stop ws item Cache Grow _ Dom Byte _).
+exact Name.
+intros b len a S;exact(proj1(Replay b len(or_intror S))a). }
split;[exact(Preserve X Rx0)|].
exists item,address,L';refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj Rows _))))).
- apply(Yhg x y ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros a A B;apply(proj1(Replay early span(or_introl(conj eq_refl eq_refl)))).
unfold YD,span,early;change(w2n(n2w 88:word 64))with 88;lia.
- refine(YRo y ws item kb bs pl rows n bo arr tx log builder msg fence first New(proj1(proj2 C))(proj1(proj2(proj2 C)))(Preserve owns Rt)).
- split;[|exact Pin]. intros r I b len c k Region Seg.
pose proof Rows as(_& (_&_&_&_&_& (top&os&fs&wm&Layout) &_&ExtY&_) &_).
pose proof(proj1(proj1(proj1(ExtY top os fs wm Layout))r(in_or_app _ _ _(or_introl I))))as Ready.
destruct Region as[Old|S].
+refine(proj2(YgWT x y bs pl rows n bo arr tx log address builder msg fence first prior X b len Rx Rx0 Old Pass _)top r(proj1 Layout)Ready(Only r I)c k Seg).
intros h1 q Ptr Rq Registered d size Cell.
destruct(Cv _ Registered)as(other&J&Eq).
pose proof(proj1(Each other(in_or_app _ _ _(or_introl J))))as Qo.
assert(other=q)by exact(Yba x h h1 other q Qo Rq Eq);subst other.
exact(Saved q J b len d size(or_introl Old)Cell).
+exact(proj2(Replay b len(or_intror S))top r(proj1 Layout)Ready(Only r I)c k Seg).
Qed.
Theorem YiX3(x y:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first floor ws kb X:mapped x ->Yav x ->YbW bs tx log bo arr floor -> (exists e w,Yj e=Yj x/\witer journal_guard journal_body e w/\Yj y=Yj w) ->YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->YcU cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X/\QcP.account_snapshot x y bs tx.
Proof.
intros M Links Bounds(e&w&Fe&W&Fw)Seed.
pose proof Bounds as(B&L&A&T&_).
assert(After:w2n log+YP<=w2n tx)by lia.
assert(Me:mapped e)by(change(mapped(Yj e));now rewrite Fe).
destruct(YiX2 e w bs pl rows n bo arr tx log buf msg fence first floor ws kb X Me(Ycc x e Fe Links)Bounds W(pinned_frame cacheTag x e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Fe Seed))as(Pin&Snap).
exact(conj(pinned_frame cacheTag w y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Fw Pin) (Yej x w y bs tx Fw(Ych x e w bs tx(Yej x x e bs tx Fe(Yjc x bs tx))Snap))).
Qed.
Theorem YiX4(x y:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first floor ws kb X:mapped x ->Yav x ->YbW bs tx log bo arr floor -> (exists e w,Yj e=Yj x/\witer journal_guard journal_body e w/\Yj y=Yj w) ->YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->YcU cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros M Links Bounds Route Seed.
exact(proj1(YiX3 x y bs pl rows n bo arr tx log buf msg fence first floor ws kb X M Links Bounds Route Seed)).
Qed.
Theorem YiX5(x y:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first floor ws kb X:mapped x ->Yav x ->YbW bs tx log bo arr floor ->evaluate(epilogue_call,x)=(None,y) ->YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->YcU cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X/\QcP.account_snapshot x y bs tx.
Proof.
intros M Links Bounds Run Seed.
pose proof Bounds as(B&L&A&T&_).
assert(After:w2n log+YP<=w2n tx)by lia.
destruct(Y9Y x y(proj1 M)Run)as[Fr|(e&w&sw&Fe&_&_&W&_&Fw)].
- split;[|exact(Yej x x y bs tx Fr(Yjc x bs tx))]. exact(pinned_frame cacheTag x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Fr Seed).
- exact(YiX3 x y bs pl rows n bo arr tx log buf msg fence first floor ws kb X M Links Bounds(ex_intro _ e(ex_intro _ w(conj Fe(conj W Fw))))Seed).
Qed.
Theorem YiX6(x y:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf msg fence first floor ws kb X:mapped x ->Yav x ->YbW bs tx log bo arr floor ->evaluate(epilogue_call,x)=(None,y) ->YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->YcU cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros M Links Bounds Run Seed.
exact(proj1(YiX5 x y bs pl rows n bo arr tx log buf msg fence first floor ws kb X M Links Bounds Run Seed)).
Qed.
End TrackCache.
End QcWQ.
Module QcWR.
Import Qia QcP Qfb.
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
Import QfL Qd2 Qbxk QcE Qgl Qgx Qdz Qdv QZl Qgp Qcs QfH QcO Qiu Qcm FrameIterationWork Qa3 Qap QfB QbJ QaG Qah Qcj QaE QaX Qbp QaP QQ QaH Qbu Qb7 Qac Qai Qct QJ QbR Qab QlZ QhK QgQ QcWO QcWQ QcWJ Qpe QpX QfI Qux Qfb QY QN QG Qa2 Qs7 Qcp.
Import QkF QiM Qat Q8r.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:YfQ).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Definition YiX7(start x y:T)bs pl rows n bo arr tx log buf msg fence first:=forall child rec parent prev rest,YaC x child rec((parent,prev)::rest) ->YH parent ->w2n child+280<=w2n parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Ya9 y parent prev ->Yeu x y parent prev ->forall mid ep en result z,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj x ->evaluate(Yex,YaZ(dec_clock x))=(None,mid) ->evaluate(Qdz.epilogue_call,mid)=(None,ep) ->follows_route YwE YR(dec_clock x)YmH(set_var(strlit "err2")(ValWord(n2w 0))ep) ->child_run YmH(set_var(strlit "err2")(ValWord(n2w 0))ep)Qcs.finish_body en ->reached YR(dec_clock x)Qcs.finish_body en ->Yj en=Yj ep ->mapped en ->evaluate(Qcs.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->clock y<=clock z ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev) ->forall ws kb,Ya1 start ws ->FLOOKUP(globals x)YeE=Some(ValWord kb) ->YcU cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb(YnF x((child,rec)::(parent,prev)::rest)) ->account_snapshot en z bs tx/\YcG z parent prev/\YiWk cacheTag x z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first.
End TrackCache.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Definition YiX8(x y:T)bs pl rows n bo arr tx log buf msg fence first:=account_snapshot x y bs tx/\exists ws kb X,Yjw x bs pl rows n bo arr tx log buf msg fence first ws kb X/\ forall tag,YcU tag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->exists w k Y,YcU tag y bs pl rows n bo arr tx log buf msg fence first w k Y.
Theorem YiX9 input ctxt s0 k cut head bs pl rows n bo arr tx log buf msg fence first floor(x y:T)j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start(cut+1) ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->YwX start cut ->reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->cut+1<=clock y ->Yb4 start x ->YbS(dec_clock x)y j ->YsA start bs pl rows n bo arr tx log buf msg fence first x ->Yav x ->YbW bs tx log bo arr floor -> (forall cacheTag,YiX7 cacheTag start x y bs pl rows n bo arr tx log buf msg fence first) ->Yim bs pl rows n bo arr tx log buf msg fence first y/\Yq8 x y/\ YiX8 x y bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros D start Layout Release P Res HeadSite Pre On Run Next Low Bank Step Inv Links Geo Body.
refine(YiWm input ctxt s0 k cut head bs pl rows n bo arr tx log buf msg fence first x y j _ D Layout Release P Res HeadSite Pre On Run Next Low Bank Step(proj1 Inv)_).
intros child rec parent prev rest Chain Fr Gap St Obs.
pose proof(reached_trans _ _ _ _ _ _ HeadSite(Yck head x Pre))as Site.
assert(Ms:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Ms Site)as M.
pose proof Geo as(B&L&Bo&Arr&_).
assert(After:w2n log+YP<=w2n tx)by lia.
destruct(YiPX input ctxt s0 k x child rec _ bs pl rows n bo arr tx log buf msg fence first D Site Chain ltac:(lia)Inv)as(ws&kb&Work&Key&OldSeed).
enough(Keep:forall tag,YcU tag x bs pl rows n bo arr tx log buf msg fence first ws kb(YnF x((child,rec)::(parent,prev)::rest)) ->account_snapshot x y bs tx/\YiWk tag x y child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first).
{ split.
- destruct(YXz bs pl rows n bo arr tx log buf msg fence first ws kb(YnF x((child,rec)::(parent,prev)::rest))x OldSeed)as(tag0&Pin0).
split;[exact(proj1(Keep tag0 Pin0))|].
exists ws,kb,(YnF x((child,rec)::(parent,prev)::rest));split;[exact OldSeed|].
intros tag Pin;destruct(Keep tag Pin)as(_&w&k0&Y&New&_);exists w,k0,Y;exact New.
- destruct(YXz bs pl rows n bo arr tx log buf msg fence first ws kb(YnF x((child,rec)::(parent,prev)::rest))x OldSeed)as(tag&Pin).
exists tag,ws;exact(conj(proj2(YiQv bs pl rows n bo arr tx log buf msg fence first ws kb _ tag x Pin))(proj2(Keep tag Pin))). }
intros cacheTag Seed.
pose proof Bank as(ev&r&fs&root&stack&Ex&N&Spill&_).
pose proof(proj1 Ex)as(E&R&_).
pose proof Chain as(A&RecX&Ch).
unfold YF in E;rewrite A in E;injection E as<-.
rewrite RecX in R;injection R as<-.
pose proof(YmQ _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
assert(Act:Ym1 y)by(destruct(Yfo y Next)as(w&G&Pos&_);exists w;split;assumption).
destruct(Yg8Z(dec_clock x)y j(proj1 M)Run Act Step)as(mid&ep&en&At&Mid&Sel&Call&Route&Edge&Visit&End&Raw).
assert(Actual:exists result z,evaluate(Qcs.finish_body,en)=(Some result,z) /\ ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) /\clock y<=clock z/\ (Yj y=Yj z \/exists h u,Yj h=Yj z/\evaluate(Yyh,h)=(None,u) /\Yj y=Yj u)).
{ destruct Raw as[(rv&z&E0&Eq&Time)|(exn&z&E0& (h&u&_&H&_&Catch&U) &Time)].
- exists(panSem.Return rv),z;split;[exact E0|];split;[left;now exists rv|];split;[lia|now left].
- exists(Exception(strlit "EvmErr")exn),z;split;[exact E0|];split;[right;now exists exn|];split;[exact Time|right;exists h,u;auto]. }
destruct Actual as(result&z&BodyRun&Flow&Time&Exit).
pose proof(proj1(Ymh _ _ _ _ _ N parent prev(or_introl eq_refl)))as Above.
pose proof(proj1(proj1(proj1(YaK _ _ _ N))))as BaseChild.
assert(Room:w2n prev+104<=w2n parent).
{ inversion N as[|? stack0 ? ? ? ? ? Sub Fc Above0 Gap0];subst.
exact(proj1(proj2(proj1(YaK _ _ _ Sub)))). }
assert(Me:mapped en)by exact(path_mapped _(dec_clock x)_ _ M Visit).
assert(Mz:mapped z)by exact(YI _ _ _ _ BodyRun Me).
assert(Out:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord prev)).
{ destruct Exit as[Eq|(h&u&H&Catch&U)].
- rewrite<-(f_equal globals Eq:globals y=globals z);exact(proj1(proj2 St)).
- assert(Mh:mapped h)by(change(mapped(Yj h));now rewrite H).
assert(Su:Ya9 u parent prev)by(change(Ya9(Yj u)parent prev);now rewrite<-U).
rewrite<-(f_equal globals H:globals h=globals z).
exact(proj1(proj2(YhHQ h u parent prev Mh Fr Room Su Catch))). }
assert(Mm:mapped mid)by(change(mapped(Yj mid));now rewrite Mid).
pose proof(pinned_frame cacheTag x mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Mid Seed)as S1.
destruct(YiX5 cacheTag mid ep bs pl rows n bo arr tx log buf msg fence first floor ws kb _ Mm(Ycc x mid Mid Links)Geo Call S1)as(S2&PreSnap).
pose proof(pinned_frame cacheTag ep en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After End S2)as S3.
destruct(Body cacheTag child rec parent prev rest Chain Fr Gap ltac:(lia)Room St Obs mid ep en result z At Mid Sel Call Route Edge Visit End Me BodyRun Flow Time Out ws kb Work Key S3)as(Snap&Packet&Resume).
split.
{ destruct Resume as(w&k0&Y&Post&_).
refine(Ych x mid y bs tx(Yej x x mid bs tx Mid(Yjc x bs tx))_).
refine(Ych mid en y bs tx(Yej mid ep en bs tx End PreSnap)_).
exact(Ych en z y bs tx Snap(YiWx cacheTag z y parent prev bs pl rows n bo arr tx log buf msg fence first w k0 Y B After Mz Fr ltac:(lia)Room St Exit Post)). }
exact(YiWy cacheTag x z y child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first B After Mz Fr ltac:(lia)Room St Exit Packet Resume).
Qed.
End QcWR.
Module QcWS.
Import QcP Qra.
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
Import QfL Qbh3 Q2k Qup QT QU QPO Qdv Q5Z QD7 QWF QBm Qap QaG Qtb QaE QnT QQ Qab Qb9T QcWQ QcR2 QjJ QN Qcp QkF QiM Qat.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiXA(h u:T)bs pl rows n bo arr tx log buf msg fence first floor ws kb X:mapped h ->Yav h ->YbW bs tx log bo arr floor -> (exists e w,Yj e=Yj h/\witer journal_guard journal_body e w/\Yj u=Yj w) ->YcU cacheTag h bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yk4 h u.
Proof.
intros M Links Bounds(e&w&E&Run&W) (_&item&address&L&_&_&_&_& (prior& (rn&State) &_) &_).
assert(Me:mapped e)by(change(mapped(Yj e));now rewrite E).
destruct(YNj e w bs pl rows n bo arr tx log buf address msg fence first floor Me(Ycc h e E Links)Bounds(Y8G h e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State))))Run)as(_&_&Prot&_).
exact(YpL h e u(Ynq h e E)(YpL e w u Prot(Ynq w u W))).
Qed.
Theorem YiXB(s en z h last t:T)child err empty bs pl rows n bo arr tx log buf msg fence first floor ws kb X:mapped s ->YH child ->YF s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yav s ->YbW bs tx log bo arr floor ->Yj en=Yj s ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->Yj h=Yj z ->Ya h(strlit "err")err ->evaluate(Yf27,h)=(None,last) ->Yj t=Yj last ->YcU cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->YcU cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X/\QcP.account_snapshot s t bs tx.
Proof.
intros M Fr Act Empty Links Bounds Pre Run Caught Err Handler End Seed.
pose proof Bounds as(BL&Lo&Bo&Arr&_).
assert(LT:w2n log+YP<=w2n tx)by lia.
destruct(Ygkr s en z h child err M Act Pre Run Caught)as(NZ&Fee).
pose proof Fee as(G&D0&Byte&_).
pose proof(YtI cacheTag s h bs pl rows n bo arr tx log buf msg fence first ws kb X BL LT(conj G(conj D0(conj Byte(Ygkq _ _ _ Fr Fee))))Seed)as Sh.
destruct(YiK1 s h child bs tx msg fence first X Fr Fee(proj1 Seed))as(_&_&Lh&_).
assert(Mh:mapped h).
{ change(mapped(Yj h));rewrite Caught;apply(YI _ _ _ _ Run).
change(mapped(Yj en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YNv _ _ _ _ Handler)as(u&Restore&Tail).
pose proof(Ygks h u Mh Restore)as Path.
pose proof(YiXA h u bs pl rows n bo arr tx log buf msg fence first floor ws kb X Mh(Lh Links)Bounds Path Sh)as High.
destruct(YiX3 cacheTag h u bs pl rows n bo arr tx log buf msg fence first floor ws kb X Mh(Lh Links)Bounds Path Sh)as(Su&Snap).
pose proof(YI _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YF u child)by(unfold YF;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Yl4 _ Y1u eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(Ygkp u last child err empty Mu Fr Au Erru Eu Tail)as(G0&Flag&Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
assert(Change:YNo u t child).
{ refine(conj(eq_trans(f_equal(@globals _ _)End)G0)(conj(eq_trans(f_equal(@memaddrs _ _)End)D) (conj(eq_trans(f_equal(@be _ _)End)B)_))).
intros a A;rewrite(f_equal(@memory _ _)End:memory t=memory last);exact(Keep a A). }
destruct Change as(Gl&Dom&Order&Words).
split.
2:{ exact(Ych s h t bs tx(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X s h Seed D0 Byte(Ygkq _ _ _ Fr Fee)) (Ych h u t bs tx Snap(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X u t Su Dom Order(Ygkq _ _ _ Fr(conj Gl(conj Dom(conj Order Words))))))). }
refine(YtI cacheTag u t bs pl rows n bo arr tx log buf msg fence first ws kb X BL LT _ Su).
exact(conj Gl(conj Dom(conj Order(Ygkq _ _ _ Fr(conj Gl(conj Dom(conj Order Words))))))).
Qed.
End TrackCache.
End QcWS.
Module QcWT.
Import QcP Qra.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import Qml QyT QbZ Qc0E QFa Qas QZ Qag QzB Qap QfB QaE QQ Qeh QvD Qct QcQs QcQS QcQM QcQH QCG Qb5m QN Qau QbcV Qae QkF QiM Qat QcD.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:YfQ).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Local Definition YiXC:=Eval vm_compute in call_closure 5000[] (map strlit["set_retdata";"stack_push";"address_to_u256"]).
Local Definition YiXD f:=existsb(fun g=>bool_decide(g=f))YiXC.
Lemma YiXE(s t:T)p r: (p=YAM \/p=YuE \/p=YJJ) ->mapped s ->evaluate(p,s)=(r,t) ->forall k,List.In k(strlit "ws"::strlit "bs"::strlit "ts"::rollback_counter_keys) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros Which M Run k I;refine(Yao k YiXD _(p,s)(proj1 M)_ _ _ Run).
- destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity.
- destruct Which as[->|[->| ->]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];vm_compute;reflexivity.
Qed.
Lemma YiXF(s t:T)ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YcG s ev rec ->be t=be s -> (forall k,List.In k(strlit "ws"::strlit "bs"::strlit "ts"::rollback_counter_keys) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall hp,Yn s hp ->w2n hp<=scratchStart -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) /\ YUI s s t ev[] /\forall bs tx msg fence first,Ycb s t bs tx msg fence first) ->YcU cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->YcG t ev rec/\YiIF s t ev/\ YcU cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X/\account_snapshot s t bs tx.
Proof.
intros BL LT Full Byte Keys Effects Seed.
pose proof Seed as(Rt&item&address&L& (Placed&C) &Gaps&Loc&High&Rows&Saved).
pose proof(proj1 C)as(hp&H&Al&Lim&Base&Cache).
destruct(Effects hp H Lim)as(Keep& (Dom&Mono&Words&_) &Pass).
split;[exact(YoF s t ev rec Full Dom Mono Words)|].
split;[exact(YiIG s t ev rec Full Words)|].
split;[|exact(YiRh cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X s t hp Seed H Dom Byte(fun a _=>Keep a))].
split;[exact(Pass bs tx msg fence first X Rt)|].
pose proof(Pass bs tx msg fence first X Rt)as(stop&_&_&_&Ptr&Align&Bound&_).
destruct(Mono(w2n hp)(ex_intro _ hp(conj H(conj(N.le_refl _)Lim))))as(h&P&Grow&_).
unfold Yn in Ptr;rewrite Ptr in P;injection P as<-.
pose(builder:=BuilderKeyBuffer buf).
exists item,address,L;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Saved))))).
- refine(Yhg s t ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed _).
pose proof Rt as(h0&_&_&_&H0&_&_&BT&TF&FM&MF&FH&_).
unfold Yn in H0;rewrite H in H0;injection H0 as<-;intros;apply Keep;lia.
- refine(YRo t ws item kb bs pl rows n bo arr tx log builder msg fence first _(proj1(proj2 C))(proj1(proj2(proj2 C))) (Pass bs tx msg fence first _(YG4 s ws item kb bs pl rows n bo arr tx log builder msg fence first C))).
exists stop;refine(conj Ptr(conj Align(conj Bound(conj Base _)))).
refine(Yjd s t hp stop ws item Cache Grow(Keys _(or_introl eq_refl))Dom Byte _).
intros b len a Part W;apply Keep.
pose proof(Yl7 s hp ws item Base Cache b len Part);unfold YD in W;lia.
- refine(YxN s t hp stop bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(YpT tx cacheTag)L Rows _ _ BL LT).
+constructor;[exact H|exact Ptr|exact Align|exact(conj Grow Bound)|apply Keys;right;now left|apply Keys;do 2 right;now left|exact Dom|exact Byte|exact Keep].
+intros k I;apply Keys;do 3 right;exact I.
Qed.
Lemma YiXG(s t:T)p ev rec r bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (p=YAM \/p=YuE \/p=YJJ) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya9 s ev rec ->Yl s ev 216=panSem.Word(n2w 0) ->Yjb s ev ->YGe s ev rec ->YcG s ev rec ->evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->YcU cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->YcG t ev rec/\YiIF s t ev/\ YcU cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X/\account_snapshot s t bs tx.
Proof.
intros BL LT Which M Fr Lo Room St Zero Fit Log Full Run Flow.
apply(YiXF s t ev rec bs pl rows n bo arr tx log buf msg fence first ws kb X BL LT Full(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))) (YiXE s t p r Which M Run)).
intros hp H Lim.
{ destruct Which as[->|[->| ->]].
- exact(YiIs s s t YAM ev rec[]r hp(or_introl eq_refl)M Fr Lo Room St H Lim Zero Fit Log Full ltac:(intros a b I;inversion I)ltac:(intros a b I;inversion I)Run Flow).
- exact(YiIs s s t YuE ev rec[]r hp(or_intror eq_refl)M Fr Lo Room St H Lim Zero Fit Log Full ltac:(intros a b I;inversion I)ltac:(intros a b I;inversion I)Run Flow).
- exact(YiJi s s t ev rec[]r hp M Fr St H Lim Fit Log Full ltac:(intros a b I;inversion I)ltac:(intros a b I;inversion I)Run Flow). }
Qed.
End TrackCache.
End QcWT.
Module QcWU.
Import QcWK QcP Qra.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qml QyT QbZ Qby3 QeK Qas QhD Qb2 QU Qap QaE QQ QvD Qay QcWO QcQU QN Qau Qao QCR QkF QiM Qat.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Theorem YiXH(x y:T)child bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped x ->Ya x(strlit "child")child ->YH child ->YqF x child ->Ybi x child msg ->evaluate(YiJ,x)=(None,y) ->YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->YcU cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X/\account_snapshot x y bs tx.
Proof.
intros BL LT M Ch Fr Ready Links Call Seed.
destruct Ready as[(A&B)|(bound&account&storage&Access&Le)].
{ destruct(Yaz YA YiJ x)as(k&Debit).
destruct(YeX5 x y child k M Ch A B Call Debit)as(_&Mem&Keys).
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&Byte&_).
split;[|exact(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x y Seed D Byte(fun a _=>Mem a))].
exact(YiWv cacheTag x y YiJ None _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LT Call(fun q _=>Keys q)(fun a _=>Mem a)Seed). }
destruct Seed as(Rx&item&address&L& (Placed&C) &Gaps&Loc&High&Rows&Saved).
pose(builder:=BuilderKeyBuffer buf).
pose(owns:=YnU ws item bs pl rows n bo arr tx log builder fence first).
pose proof(YG4 x ws item kb bs pl rows n bo arr tx log builder msg fence first C)as Rt.
pose proof(Yi6 x bs tx msg fence first owns X Rt Rx)as Both.
assert(R:YqF x child)by(right;exists bound,account,storage;auto).
split.
2:{ exact(YiWo x y child bs tx msg fence first bound account storage _ M Ch Fr Access Links Both(or_introl(or_introl(or_introl(or_introl(or_introl(conj eq_refl eq_refl))))))ltac:(left;left;left;right;auto)ltac:(left;left;right;auto)Call). }
destruct(YiIw x y child bs tx msg fence first _ M Ch Fr R Links Both(or_introl(or_introl(or_introl(or_introl(or_introl(conj eq_refl eq_refl))))))ltac:(left;left;left;right;auto)ltac:(left;left;right;auto)Call)as(Post&Keep&_).
destruct(YhHy bs pl rows n bo arr tx log buf address msg fence first(YpT tx cacheTag)kb BL LT x y child bound account storage ws item L M Ch Fr Access Links Call C Rows)as(New&Final).
split;[exact(YeA y bs tx msg fence first X _ Post(fun b len A=>or_intror A))|].
exists item,address,L;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj Final Saved))))).
- apply(Yhg x y ws bs item kb pl rows n bo arr tx log builder msg fence first C Placed).
intros a A B;apply(Keep(n2w 88)(w2n bs+80-88)a).
+left;left;left;left;right;right;right;right;right;split;reflexivity.
+pose proof(proj1 C)as(_&_&_&_&Base&_).
unfold YD;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Base;lia.
- exact(YRo y ws item kb bs pl rows n bo arr tx log builder msg fence first New(proj1(proj2 C))(proj1(proj2(proj2 C))) (YeA y bs tx msg fence first owns _ Post(fun b len A=>or_introl A))).
Qed.
End TrackCache.
End QcWU.
