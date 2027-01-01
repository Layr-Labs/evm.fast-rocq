From Candidate Require Import ProofBatch0086 ProofBatch0085 ProofBatch0000 ProofBatch0067 ProofBatch0073 ProofBatch0072 ProofBatch0053 ProofBatch0064 ProofBatch0012 ProofBatch0025 ProofBatch0007 ProofBatch0062 ProofBatch0013 ProofBatch0059 ProofBatch0003 ProofBatch0034 ProofBatch0023 ProofBatch0039 ProofBatch0047 ProofBatch0084 ProofBatch0021 ProofBatch0024 ProofBatch0041 ProofBatch0036 ProofBatch0028 ProofBatch0077 ProofBatch0046 ProofBatch0040 ProofBatch0002 ProofBatch0035 ProofBatch0029 ProofBatch0011 ProofBatch0038 ProofBatch0032 ProofBatch0060 ProofBatch0052 ProofBatch0061 ProofBatch0022 ProofBatch0004 ProofBatch0054 ProofBatch0006 ProofBatch0018 ProofBatch0014 ProofBatch0055 ProofBatch0056 ProofBatch0057 ProofBatch0037 ProofBatch0008 ProofBatch0010 ProofBatch0045 ProofBatch0058 ProofBatch0005 ProofBatch0068 ProofBatch0042 ProofBatch0009 ProofBatch0020 ProofBatch0001 ProofBatch0026 ProofBatch0049 ProofBatch0030 ProofBatch0043 ProofBatch0069 ProofBatch0051 ProofBatch0070 ProofBatch0044 ProofBatch0050 ProofBatch0031 ProofBatch0033 ProofBatch0066 ProofBatch0065 ProofBatch0076 ProofBatch0071 ProofBatch0074 ProofBatch0075 ProofBatch0063 ProofBatch0078 ProofBatch0079 ProofBatch0082 ProofBatch0083 ProofBatch0081.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.
Module QbIx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QbIr QbFk QbIc QT QeY QRA QbIw QgJ QmA QQ Qk2 Qaf Qaq QJ QD5 QY QN SiteTracker QG QFs Qar Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Ast.
Import Parameters.
Import SourceSemantics.
Lemma YfhR input ctxt s0 k sys s t bs args b ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys YLM s ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->forall site x,lreach YLM s site x ->QJ.entry_call x(strlit "trie_lookup")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->Ywx x t scratchStart.
Proof.
intros D start main M Sys Path G Limit site x L En Run.
pose proof(reached_trans _ _ _ _ _ _ Path(Y8 _ _ _ _ L))as Site.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Sys Site))as C.
destruct(Ycvk input ctxt s0 k sys site x D Sys Site)as(bs' &nib&B&N&Bound).
destruct(YJz input ctxt s0 k sys D Sys)as(base&Bg&All).
rewrite G in Bg;injection Bg as<-.
destruct(All _ _ Site)as(Bx&_);rewrite B in Bx;injection Bx as<-.
assert(Fn:FLOOKUP Yi(strlit "trie_lookup")=Some([(strlit "root",One);(strlit "key_hash32",One)],(Yh guestFn_trie_lookup,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
destruct(YfhQ(set_locals ls(dec_clock x))t v nib C N ltac:(lia)Run)as(_&Keep).
intros a A;change scratchStart with(w2n Yy)in A;exact(Keep a ltac:(lia)).
Qed.
Definition YfhS {F}(x:state 64 F) (floor:N):= (forall site y args,lreach YLM x site y ->YJ site(strlit "rlp_decode_fully")args ->YZ y) /\ forall site y f args b ls rt z v,lreach YLM x site y ->YJ site f args -> (f=strlit "ws_storage_root_of" \/f=strlit "ws_storage_trie" \/f=strlit "keccak256") ->QJ.entry_call y f args b ls rt ->evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->Ywx y z floor.
Definition YfhT {F}(h:state 64 F)(rec:word 64):=forall x z v sp,reached(Yh guestFn_op_sload)h YLM x ->Ym8 sp(globals x) ->w2n sp<=w2n rec ->evaluate(YLM,x)=(Some(panSem.Return v),z) ->YfhS x(w2n rec).
Theorem YfhU input ctxt s0 k sys h rec bs pl rows n bo arr tx log builder msg fence first ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->YfhT h rec ->YQT h rec bs pl rows n bo arr tx log builder msg fence first ev.
Proof.
intros D start main M Sys Path G Limit Sites p s args b ls rt t v L Here En Run(Ms&_)Bank.
destruct(proj1(proj2(proj1 Bank)))as(base&cap&top&_&_&Ptr&Bound&_).
assert(Fn:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Ygf,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 Ms)En Fn)as ->.
pose proof(reached_child _ _ _ _ _ _(Y8 _ _ _ _ L)(Qk2.call_child _ _ _ _ _ _ _ Here En))as Enter.
refine(YfgR(set_locals ls(dec_clock s))top(w2n rec)Ms Ptr Bound _).
intros x z val Route Sp End.
pose proof(reached_trans _ _ _ _ _ _ Enter Route)as Visit.
destruct(Sites x z val top Visit Sp Bound End)as(Arena&Rest).
split;[exact Arena|].
intros q y f inputs body local sh u rv At Call Leaf Entry Body.
destruct Leaf as[Root|[Trie|[Hash| ->]]].
- exact(Rest q y f inputs body local sh u rv At Call(or_introl Root)Entry Body).
- exact(Rest q y f inputs body local sh u rv At Call(or_intror(or_introl Trie))Entry Body).
- exact(Rest q y f inputs body local sh u rv At Call(or_intror(or_intror Hash))Entry Body).
- intros a A;exact(YfhR input ctxt s0 k sys x u bs inputs body local sh rv D M Sys(reached_trans _ _ _ _ _ _ Path Visit)G Limit q y At Entry Body a(N.le_trans _ _ _(YcS s ev rec(proj1 Bank))A)).
Qed.
End QbIx.
Module QbIy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QiZ QbIc QbIx QT Qav QCJ QQ Qai Qcc Qf7 Qaq QJ QaU QD5 QY QN SiteTracker QG QFs.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import Ast.
Import Parameters.
Import SourceSemantics.
Definition YdPL:=YNX(strlit "rlp_decode_fully").
Example rlp_excluded:forallb(YaD YdPL Ynx)(functions guestAst)=true/\ forallb(YaD YdPL Ykd)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YfhV {F}(x:state 64 F)(floor:N):=forall site y f args b ls rt z v,lreach YLM x site y ->YJ site f args -> (f=strlit "ws_storage_root_of" \/f=strlit "ws_storage_trie" \/f=strlit "keccak256") ->QJ.entry_call y f args b ls rt ->evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->Ywx y z floor.
Theorem YfhW {F}(start h:state 64 F)rec lower:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_op_sload)h ->lower<=clock(snd(evaluate(Yh guestFn_op_sload,h))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall x z v sp,reached(Yh guestFn_op_sload)h YLM x ->Ym8 sp(globals x) ->w2n sp<=w2n rec ->evaluate(YLM,x)=(Some(panSem.Return v),z) ->lower<=clock z ->YfhV x(w2n rec)) ->YfhT h rec.
Proof.
intros M Base H Time U P Writers x z v sp At Ptr Low Run.
pose proof(YaP _ _ _ _ At)as T;rewrite Run in T;cbn[snd]in T.
split;[|exact(Writers x z v sp At Ptr Low Run ltac:(lia))].
intros site y args L Here.
pose proof(Y8 _ _ _ _ L)as LocalSite.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ H At)LocalSite)as Root.
pose proof(YaP _ _ _ _ LocalSite)as End;rewrite Run in End;cbn[snd]in End.
destruct(evaluate(site,y))as[o u]eqn:E;cbn[snd]in End.
pose proof(evaluate_clock _ _ _ _ E)as Tick.
assert(Check:YdPL site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
refine(Yld YdPL start y site lower(proj1 rlp_excluded)(proj2 rlp_excluded)eq_refl eq_refl _ _ _ M Base U P Check Root ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QbIy.
Module QbIz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbIy QbIc QT QbFH QbI QCQ QsR QbEy Qaf Qaq QJ QY QN SiteTracker QRz QG QFs QcI.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Local Opaque guestAst.
Theorem YfhX input ctxt s0 k en p s args b ls rt t v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YLM en ->lreach YLM en p s ->YJ p(strlit "keccak256")args ->QJ.entry_call s(strlit "keccak256")args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->Ywx s t scratchStart.
Proof.
intros D start Origin Lex Here Enter Run addr High.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code en=Yi)by exact(YN _ _ C0 _ _ Origin).
pose proof(reached_trans _ _ _ _ _ _ Origin(Y8 _ _ _ _ Lex))as At.
pose proof(Ydb _ _ _ _ C Lex)as Cs.
pose proof Enter as(vs&Av&_).
destruct(QbEy.entry3 s _ _ _ _ _ args vs b ls rt Cs k_decls Av Enter)as(src&nw&out& -> & -> &_).
assert(W:YfJ(Yh guestFn_keccak256)(set_locals ls(dec_clock s))addr).
{ refine(YfWN input ctxt s0 k p s args _ ls rt addr D At Enter _ nw out Av eq_refl eq_refl _ _ High).
- exact(YdhP YLM en s p args 32 eq_refl ltac:(vm_compute;reflexivity)Lex Here _ nw Av eq_refl).
- refine(YdOJ(strlit "keccak256")2 YLM en C _ p s args eq_refl Lex Here _ out Av eq_refl).
intros y sh xs tl u Alloc.
destruct(YdbO input ctxt s0 k y sh xs tl u D(reached_trans _ _ _ _ _ _ Origin(Y8 _ _ _ _ Alloc)))as(hp&Ptr&Lo&Hi&Al).
exists hp;auto. }
exact(Yh0 _(set_locals ls(dec_clock s))addr Cs W(Yh guestFn_keccak256,set_locals ls(dec_clock s))(reached_root _ _)ltac:(vm_compute;reflexivity)_ t Run).
Qed.
Definition YfhY {F}(x:state 64 F)(floor:N):=forall site y f args b ls rt z v,lreach YLM x site y ->YJ site f args -> (f=strlit "ws_storage_root_of" \/f=strlit "ws_storage_trie") ->QJ.entry_call y f args b ls rt ->evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->Ywx y z floor.
Theorem YfhZ input ctxt s0 k x floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YLM x ->scratchStart<=floor ->YfhY x floor ->YfhV x floor.
Proof.
intros D start At Low Reads site y f args b ls rt z v L Here[R|[T| ->]]En Run.
- exact(Reads site y f args b ls rt z v L Here(or_introl R)En Run).
- exact(Reads site y f args b ls rt z v L Here(or_intror T)En Run).
- intros a A;exact(YfhX input ctxt s0 k x site y args b ls rt z v D At L Here En Run a(N.le_trans _ _ _ Low A)).
Qed.
End QbIz.
Module QbJ0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf QmR QZz QcS Qdg Qav Qlc QiZ.
Open Scope N_scope.
Import QZC Q2H Qc7 QaEz Qgk Qaj.
Example witness_outside_arena_writers:forallb(YaD YWC Ynx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Y7s {F}(en st:state 64 F)cap:code en=Yi ->YeK cap(globals en) ->reached Ya4 en after_block_read st ->YeK cap(globals st).
Proof.
intros Code Init To.
assert(Prior:Ybr3 en cap 0).
{ intros u sh tail At _;exact(YbrA en u cap _ Code Init At eq_refl). }
assert(Walk:forall p s,reached Ya4 en p s -> (YrL p/\YeK cap(globals s)) \/excludes_site YWC Ynx p=true).
{ intros p s Path;induction Path.
- left;exact(conj depth_locally_safe Init).
- pose proof(YN _ _ Code _ _ Path)as C.
destruct IHPath as[(Safe&Range)|Closed].
+destruct(YbM0 _ _ _ _ H C Safe)as[Child|Writer].
*left;split;[exact Child|exact(Ybr8 en cap 0 Code Prior _ _ _ _ Path Safe Range H(N.le_0_l _))].
*right;destruct Writer as(f&args&ls&sh&In&_&Enter&_).
exact(YeI YWC Ynx witness_outside_arena_writers _ _ _ _ _ _ C Enter(YbM2 f In)).
+right;exact(Yy5 YWC Ynx witness_outside_arena_writers _ _ _ _ C H Closed). }
destruct(Walk _ _ To)as[(_&Good)|Bad];[exact Good|].
pose proof(YaR _ _ witness_outside_arena_writers _ st _ st(YN _ _ Code _ _ To)Bad(reached_root _ _))as E.
change(true=false)in E;discriminate.
Qed.
Theorem Yfha {F}(start after depth st:state 64 F)frame:code start=Yi ->reached QG.entry_call start Ya4 depth ->Yx depth=Yx after ->opened_child_layout after frame ->reached Ya4 depth after_block_read st ->exists sp,FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n frame+168.
Proof.
intros C At Eq(_&_&r&Cr&Gap)To.
destruct(YHk start depth C At)as(_&rec&Name&Order).
rewrite(f_equal snd Eq:globals depth=globals after),Cr in Name;injection Name as<-.
destruct(Y7s depth st _(YN _ _ C _ _ At)Order To)as(fp&sp&Fp&Sp&Range).
exists sp;split;[exact Sp|lia].
Qed.
End QbJ0.
Module QbJ1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QcT Qav QDJ Qad QU Qdc.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QdD Qeq.
Import alignment.
Import extra.
Import Qaq QaY QDB Qfe QgF QcB Qan QiB QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QHN Qagv.
Local Abbreviation query:=(Yh guestFn_ws_get_account_optional).
Import QGc Qah7 Qagw.
Theorem Yfhb {F}(s caller:state 64 F)low:code s=Yi ->YkB(YlB low)s ->reached query s YMO caller ->exists dst,Ya caller(strlit "h")dst/\low<=w2n dst/\w2n dst+32<=w2n Yy.
Proof.
apply(YdUZ query s caller low YMO QDJ.hash_tail(strlit "h")32 hash_site YbqB YbqC);first[exact(proj1 hash_sources)|exact(proj2 hash_sources)|exact(proj1 hash_alloc_sources)|vm_compute;reflexivity|reflexivity|vm_compute;discriminate].
Qed.
Lemma witness_hash_site {F}(en s:state 64 F)p args:code en=Yi ->reached query en p s ->YJ p(strlit "keccak256")args ->hash_site p=true.
Proof.
intros C At Here;pose proof(YaR _ _(proj1 only_lookup_hash)query en p s C ltac:(vm_compute;reflexivity)At)as Good.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];lazymatch type of Good with YbqD ?p=false=>change(negb(hash_site p)=false)in Good end;exact(proj1(Bool.negb_false_iff _)Good).
Qed.
Theorem Yfhc {F}(en u t:state 64 F)(low:N)ret:code en=Yi ->YkB(YlB low)en -> (forall v,reached query en YMO v ->Yb5 v YcZ YcY YG) ->reached query en hash_body u ->evaluate(hash_body,u)=(Some(panSem.Return ret),t) ->forall a,w2n YG<=w2n a ->w2n a+8<=low ->memory t a=memory u a.
Proof.
intros C Initial Layout At Run.
destruct sponge_entry_checks as(Decl&Parents&Mark).
destruct(Ygm YdJ3(fun _=>false)YdJ4 Decl Parents query en u hash_body C eq_refl eq_refl At Mark)as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(witness_hash_site en caller site args C Visit Here)as Mat.
apply YdUd in Mat;subst site;cbn[YJ]in Here;destruct Here as[_<-].
destruct(Yfhb en caller _ C Initial Visit)as(dst&Out&Low&End).
destruct(Layout _ Visit)as(St&Pad&As_&Ap&Rs&Rp).
destruct Enter as(vs&A&L&Tick).
change(extra.OPT_MMAP(eval caller)Ybq9=Some vs)in A;cbn[Ybq9 extra.OPT_MMAP eval]in A;unfold Ya in Out;rewrite Out in A.
destruct(FLOOKUP(locals caller)(strlit "addr"))as[val|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YN _ _ C _ _ Visit),Fn in L;destruct(_&&_)%bool in L;[injection L as<- _|discriminate L].
intros a Floor Pos.
lazymatch type of Run with evaluate(_,?entry)=_=>apply(Ybnf entry t YcZ YcY dst 20 ret(YN _ _ C _ _ Visit)St Pad eq_refl eq_refl ltac:(change(20<18446744073709551616);lia)As_ Ap ltac:(pose proof(w2n_lt YG);lia)ltac:(pose proof(w2n_lt YG);lia)ltac:(pose proof(w2n_lt Yy);lia)Run(Yjx a(memory entry a)))end.
- unfold YzR,YiR,Yok;cbn[Yjx cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
End QbJ1.
Module QbJ2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qk2 Qlc QMl.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QaQ Qap.
Import QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae Qad.
Import Qvw PlacedSites.
Import QwH Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe Qax SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qa1 Qdc QG QL5 QLM QLX QhA Qbg Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QaL QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QMU QN4 QNH QOg QOq QjJ Qg2 QMA QaC QaZ QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOK QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import Qca QxR QeQ QOM QiF Qnj Qha QdQ Qkb QiP Qfg Qiy QwS.
Import Qqb LinRel LinDom.
Import QPd QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe.
Import QwS QJ7 QOR QDq QNQ QPl QJf QPo Qk2 Qke QdQ QwX QqT Qr4 QnC.
Import QVX QaJg Qfg QaL QZ QU QgR Qa9 Qae Qyx Qe0 QjJ Qkm QAS QPh SiteTracker Qat.
Import QC5 QTv Q12 QvH Qa34 Qax Qa1 Qiy QtZ Qsg.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem Yfhd {F}(s t:state 64 F)tab keys nodes order pos size stride cap free next heap ret:YeUN s tab keys nodes order pos size stride cap free next heap ->evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->exists idx keys' nodes' order' cap',ret=ValWord idx/\Yy9 t tab idx size stride keys' nodes' order' pos cap' /\cap<=cap' /\ ((keys',nodes',order',cap')=(keys,nodes,order,cap) \/(w2n heap<=w2n keys' /\w2n heap<=w2n nodes' /\w2n heap<=w2n order')).
Proof.
intros(C&T&Lay&Head&Hp&Lo&Hi&Cap&Fit&Large&Sz&Nx&Gr&Pool)Run.
pose proof Lay as((NL&NR&OR) &KL&KR&PB&SW&S0&S8&S32&S40&S24&S48).
pose proof(w2n_lt tab)as Ht.
assert(Tf:w2n tab+88<=dimword 64)by(pose proof(w2n_lt Yy);lia).
destruct(classic(free=n2w 0))as[F0|Fz].
- subst free;destruct(N.le_gt_cases(w2n next)cap)as[Le|Gt].
+assert(Hd:forall off w,(off,w)=(72,n2w 0) \/(off,w)=(64,next) \/(off,w)=(80,n2w cap) ->memaddrs s(tab+n2w off)%w/\Yl s tab off=panSem.Word w).
{ intros off w Cs;apply Head;tauto. }
assert(Bn:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Le).
destruct(YaZ2 s t tab next(n2w cap)ret T Hd Bn Run)as(-> &_&Fr).
exists next,keys,nodes,order,cap;split;[reflexivity|split;[|split;[lia|left;reflexivity]]].
apply(YeUM s t _ _ _ _ _ _ _ _ _(YeUL s _ _ _ _ _ _ _ _ next Lay Le Sz)).
*exact(proj1(evaluate_invariants _ _ _ _ Run)).
*intros off Off;apply Fr;apply off_ne;[lia|lia|lia|exact Tf].
+destruct(Gr Gt)as(Ub&Pb).
destruct(YacC s t tab heap next cap stride ret C T Head Hp Lo Hi Cap Fit Large Run)as(-> &_).
assert(Sl:YacY s tab size pos).
{ split;[exact S0|split;[exact S24|]];intros f[->|[->| ->]];[exact(proj1 S32)|exact(proj1 S40)|exact(proj1 S48)]. }
destruct(Yaca s t tab heap next size stride pos cap(ValWord next)C T Head Hp Lo Hi Cap Fit Large Sl(conj Gt Ub)Pb SW Sz Run)as(nodes' &order' &L').
exists next,heap,nodes',order',(2*cap);split;[reflexivity|split;[exact L'|split;[lia|right]]].
pose proof L' as((NL' &NR' &OR') &_&_&KL' &KR' &_);lia.
- destruct(Pool Fz)as(frontier&live&rest&Pl&Sep&Fr0&Acc).
destruct(YcUQ s t tab nodes frontier live free rest cap ret Pl Sep Fr0 S40 Acc C T Run)as(-> &_&_&_&_&Fr).
pose proof Pl as(_&_&All&_);inversion All as[|? ? [In0 _]_];subst.
exists free,keys,nodes,order,cap;split;[reflexivity|split;[|split;[lia|left;reflexivity]]].
apply(YeUM s t _ _ _ _ _ _ _ _ _(YeUL s _ _ _ _ _ _ _ _ free Lay ltac:(lia)Sz)).
+exact(proj1(evaluate_invariants _ _ _ _ Run)).
+intros off Off;apply Fr;apply off_ne;[lia|lia|lia|exact Tf].
Qed.
Lemma Yfhe {F}(e:state 64 F)tab keys nodes order pos size stride cap free next heap vs bd ls rt:YeUN e tab keys nodes order pos size stride cap free next heap ->extra.OPT_MMAP(eval e)[Var Local(strlit "t")]=Some vs ->lookup_code(code e)(strlit "htab_new_node")vs=Some(bd,(ls,rt)) ->bd=Yh guestFn_htab_new_node/\YeUN(set_locals ls(dec_clock e))tab keys nodes order pos size stride cap free next heap.
Proof.
intros(C&T&Lay&Head&Hp&Lo&Hi&Cap&Fit&Large&Sz&Nx&Gr&Pool)Args Lk.
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in T;rewrite T in Args;cbn in Args;injection Args as<-.
unfold lookup_code in Lk;rewrite C,YeUU in Lk;destruct(_&&_)%bool in Lk;[injection Lk as<- <- <-|discriminate Lk].
split;[reflexivity|].
split;[exact C|split;[unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|]].
split;[exact Lay|split;[exact Head|split;[exact Hp|]]].
split;[exact Lo|split;[exact Hi|split;[exact Cap|split;[exact Fit|split;[exact Large|split;[exact Sz|split;[exact Nx|split;[exact Gr|]]]]]]]].
intros Fz;destruct(Pool Fz)as(fr&live&rest& (H72&Nd&All&Links) &Sep&Fr&Acc).
exists fr,live,rest;split;[|exact(conj Sep(conj Fr Acc))].
split;[exact H72|split;[exact Nd|split;[exact All|]]].
exact(YcUP e(set_locals(FEMPTY|++ [(strlit "t",ValWord tab)])(dec_clock e))nodes _ Links(fun _ _=>eq_refl)).
Qed.
Lemma Yfhf {F}(s t:state 64 F)de dv q v:evaluate(Seq(panLang.Store de dv)q,s)=(Some(panSem.Return v),t) ->exists u,evaluate(panLang.Store de dv,s)=(None,u) /\evaluate(q,u)=(Some(panSem.Return v),t).
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(panLang.Store de dv,s))as[[r|]u]eqn:Es;[|exists u;split;[reflexivity|exact E]].
exfalso;injection E as ->_;rewrite evaluate_eqn in Es;cbn[evaluate_body]in Es.
destruct(eval s de)as[[[w]| |]|];try discriminate Es;destruct(eval s dv);try discriminate Es;destruct(mem_stores _ _ _ _);discriminate Es.
Qed.
Lemma ret_var {F}(s t:state 64 F)k v:evaluate(panLang.Return(Var Local k),s)=(Some(panSem.Return v),t) ->FLOOKUP(locals s)k=Some v/\memory t=memory s.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(FLOOKUP(locals s)k)as[v0|];[|discriminate E];destruct(_<=?_);[|discriminate E].
injection E as<- <-;split;reflexivity.
Qed.
Lemma Yfhg {F}(s:state 64 F)nk ik nodes i c:FLOOKUP(locals s)nk=Some(ValWord nodes) ->FLOOKUP(locals s)ik=Some(ValWord i) ->eval s(Op asm.Add[Var Local nk;Panop Mul[Var Local ik;panLang.Const(n2w 32)];panLang.Const c])=Some(ValWord(Yb6 nodes i c)).
Proof. intros Hn Hi;cbn[eval extra.OPT_MMAP];rewrite Hn,Hi;cbn;unfold Yb6;rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma Yfhh {F}(s u:state 64 F)nk ik dv tab nodes order cap i c(y:word 64):evaluate(panLang.Store(Op asm.Add[Var Local nk;Panop Mul[Var Local ik;panLang.Const(n2w 32)];panLang.Const(n2w c)])dv,s)=(None,u) ->FLOOKUP(locals s)nk=Some(ValWord nodes) ->FLOOKUP(locals s)ik=Some(ValWord i) ->(exists x,eval s dv=Some(ValWord x)) ->Ynf tab nodes order cap ->w2n i<=cap ->c<32 ->y=(tab+n2w 40)%w ->memory u y=memory s y/\locals u=locals s.
Proof.
intros E Hn Hi V Ar I C ->;split;[|exact(proj1(YeVJ _ _ _ _ E))].
apply(YeVK s u _ _ _ E);[|exact V].
exists(Yb6 nodes i(n2w c));split;[exact(Yfhg s nk ik nodes i _ Hn Hi)|exact(YeVQ tab nodes order cap 40 i c Ar ltac:(lia)I C)].
Qed.
Theorem Yfhi {F}(c z:state 64 F)tab keys nodes order pos size stride cap free next heap bw v:YeUN c tab keys nodes order pos size stride cap free next heap ->FLOOKUP(locals c)(strlit "bit")=Some(ValWord bw) ->evaluate(Yh guestFn_htab_new_internal,c)=(Some(panSem.Return v),z) ->exists idx nodes' cap',v=ValWord idx/\w2n idx<=cap' /\cap<=cap' /\memory z(tab+n2w 40)%w=Word nodes' /\ w2n nodes'+(cap'+1)*32<=w2n Yy/\((nodes',cap')=(nodes,cap) \/w2n heap<=w2n nodes').
Proof.
intros Rd Bt E;pose proof Rd as(C&T&_);unfold Ya in T.
cbn[Yh guestFn_htab_new_internal body]in E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&bd&ls&rt&val&z1&u&A&Lk&Run&Tail& ->).
destruct(Yfhe c _ _ _ _ _ _ _ _ _ _ _ vs bd ls rt Rd A Lk)as(-> &Rd').
destruct(Yfhd _ z1 _ _ _ _ _ _ _ _ _ _ _ _ Rd' Run)as(idx&keys' &nodes' &order' &cap' & -> &Lay' &Le&Arr).
pose proof Lay' as(Ar' &Ix&_&_&_&_&_&_&_&S40&_&_).
set(s1:=set_var(strlit "n")(ValWord idx)(set_locals(locals c)z1))in Tail.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(vn&u2&Evn&Run2&Zu).
assert(Ts1:FLOOKUP(locals s1)(strlit "t")=Some(ValWord tab))by(unfold s1;lk;exact T).
pose proof(tab_ld s1 tab _ vn Ts1 Evn)as Vn;change(memory s1)with(memory z1)in Vn;unfold Yan,Yl in S40;rewrite(proj2 S40)in Vn;subst vn.
set(s2:=set_var(strlit "nodes")(Val(Word nodes'))s1)in Run2.
assert(Ln:FLOOKUP(locals s2)(strlit "nodes")=Some(ValWord nodes'))by(unfold s2;lk;reflexivity).
assert(Li:FLOOKUP(locals s2)(strlit "n")=Some(ValWord idx))by(unfold s2,s1;lk;reflexivity).
assert(Lb:FLOOKUP(locals s2)(strlit "bit")=Some(ValWord bw))by(unfold s2,s1;lk;exact Bt).
pose proof Ar' as(_&NR&OrderFit).
destruct(Yfhf _ _ _ _ _ _ Run2)as(s3&E3&Run3).
destruct(Yfhh _ _ _ _ _ _ _ _ _ _ _ _ E3 Ln Li ltac:(eexists;reflexivity)Ar' Ix ltac:(lia)eq_refl)as(M3&L3).
destruct(Yfhf _ _ _ _ _ _ Run3)as(s4&E4&Run4).
rewrite<-L3 in Ln,Li,Lb.
destruct(Yfhh _ _ _ _ _ _ _ _ _ _ _ _ E4 Ln Li ltac:(eexists;reflexivity)Ar' Ix ltac:(lia)eq_refl)as(M4&L4).
destruct(Yfhf _ _ _ _ _ _ Run4)as(s5&E5&Run5).
rewrite<-L4 in Ln,Li,Lb.
destruct(Yfhh _ _ _ _ _ _ _ _ _ _ _ _ E5 Ln Li ltac:(eexists;reflexivity)Ar' Ix ltac:(lia)eq_refl)as(M5&L5).
destruct(Yfhf _ _ _ _ _ _ Run5)as(s6&E6&Run6).
rewrite<-L5 in Ln,Li,Lb.
destruct(Yfhh _ _ _ _ _ _ _ _ _ _ _ _ E6 Ln Li ltac:(exists bw;cbn[eval];exact Lb)Ar' Ix ltac:(lia)eq_refl)as(M6&L6).
rewrite<-L6 in Ln,Li,Lb.
destruct(ret_var _ _ _ _ Run6)as(Rv&Mu);rewrite Li in Rv;injection Rv as<-.
exists idx,nodes',cap';split;[reflexivity|split;[exact Ix|split;[exact Le|split]]].
- unfold YcX;cbn[set_locals memory];rewrite Zu;cbn[set_locals memory];rewrite Mu,M6,M5,M4,M3;exact(proj2 S40).
- split;[lia|].
destruct Arr as[Eq|(_&Hn&_)];[left;injection Eq as _ ->_ ->;reflexivity|right;exact Hn].
Qed.
Lemma guardA {F}(s t:state 64 F)k A:evaluate(If(Cmp asm.Equal(Var Local k)(panLang.Const(n2w 0)))A panLang.Skip,s)=(None,t) ->ends_path A=true ->t=s/\forall w,FLOOKUP(locals s)k=Some(ValWord w) ->w<>n2w 0.
Proof.
intros E Ep;split;[exact(YeV5 s t _ A Ep E)|].
intros w Lw Z;subst w;rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP]in E;rewrite Lw in E;cbn in E.
exact(Y7w A Ep s t E).
Qed.
Lemma Yfhj:FLOOKUP Yi(strlit "htab_first_diff")=Some([(strlit "a",One);(strlit "b",One);(strlit "key_len",One)],(Yh guestFn_htab_first_diff,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yfhk {F}(y:state 64 F)k ex m b ls rt:code y=Yi ->QJ.entry_call y(strlit "htab_first_diff")[Var Local k;ex;Var Local m]b ls rt ->b=Yh guestFn_htab_first_diff/\FLOOKUP(locals(set_locals ls(dec_clock y)))(strlit "key_len")=FLOOKUP(locals y)m.
Proof.
intros C(vs&Args&Lk&_);unfold lookup_code in Lk;rewrite C,Yfhj in Lk.
cbn[extra.OPT_MMAP]in Args.
destruct(eval y(Var Local k))as[v0|];[|discriminate Args];destruct(eval y ex)as[v1|];[|discriminate Args];destruct(eval y(Var Local m))as[v2|]eqn:E2;[|discriminate Args];cbn in Args;injection Args as<-.
destruct(_&&_)%bool in Lk;[injection Lk as<- <- _|discriminate Lk].
split;[reflexivity|cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite !FLOOKUP_FUPDATE_LIST;cbn[eval]in E2;rewrite E2;reflexivity].
Qed.
Lemma Yfhl:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Yfhm {F}(y:state 64 F)b ls rt:code y=Yi ->QJ.entry_call y(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]b ls rt ->b=Yh guestFn_htab_new_internal/\FLOOKUP(locals(set_locals ls(dec_clock y)))(strlit "bit")=FLOOKUP(locals y)(strlit "d") /\ FLOOKUP(locals(set_locals ls(dec_clock y)))(strlit "t")=FLOOKUP(locals y)(strlit "t").
Proof.
intros C(vs&Args&Lk&_);unfold lookup_code in Lk;rewrite C,Yfhl in Lk.
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals y)(strlit "t"))as[v0|];[|discriminate Args];destruct(FLOOKUP(locals y)(strlit "d"))as[v1|];[|discriminate Args];cbn in Args;injection Args as<-.
destruct(_&&_)%bool in Lk;[injection Lk as<- <- _|discriminate Lk].
split;[reflexivity|cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite !FLOOKUP_FUPDATE_LIST;split;reflexivity].
Qed.
Lemma assign_eval {F}(s t:state 64 F)k ex:evaluate(Assign Local k ex,s)=(None,t) ->exists v,eval s ex=Some v/\t=set_var k v s.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s ex)as[v|];[|discriminate E];destruct(is_valid_value _ _ _ _);[|discriminate E].
injection E as<-;exists v;split;reflexivity.
Qed.
Definition not_store(q:prog 64):bool:=match q with panLang.Store _ _=>false|_=>true end.
Lemma Yfhn {F} t(s:state 64 F)de dv y:forallb not_store(subs t)=true ->lreach t s(panLang.Store de dv)y ->False.
Proof. intros A L;pose proof(proj1(forallb_forall _ _)A _(lreach_sub _ _ _ _ L))as K;discriminate K. Qed.
Lemma Yfho {F}(s:state 64 F)jk nodes0 nodes' j c cap0 cap'(a dst hp:word 64):FLOOKUP(locals s)(strlit "nodes")=Some(ValWord nodes') ->FLOOKUP(locals s)jk=Some(ValWord j) ->w2n j<=cap' ->eval s(Op asm.Add[Var Local(strlit "nodes");Panop Mul[Var Local jk;panLang.Const(n2w 32)];panLang.Const(n2w c)])=Some(ValWord dst) ->c<=24 ->w2n nodes'+(cap'+1)*32<=w2n Yy ->(w2n a+8<=w2n hp \/w2n Yy<=w2n a) -> ((nodes',cap')=(nodes0,cap0) /\(w2n a+8<=w2n nodes0 \/w2n nodes0+(cap0+1)*32<=w2n a) \/w2n hp<=w2n nodes') ->a<>dst.
Proof.
intros Hn Hj J D C Fit Ah Cs;rewrite(YeVE s _ _ nodes' j _ dst Hn Hj D).
assert(Cw:w2n(n2w c:word 64)<=24)by(rewrite w2n_n2w,N.mod_small;[exact C|change(dimword 64)with 18446744073709551616;lia]).
pose proof(w2n_lt Yy)as Limit;destruct Ah as[Ah|Above].
2:{ intro Eq;apply(f_equal w2n)in Eq;rewrite YsI with(cap:=cap')in Eq by lia;lia. }
destruct(YeUW a nodes0 nodes' j(n2w c)cap0 cap'(w2n hp)ltac:(lia)J Cw Ah Cs)as[Lo|Hi];intro Q;subst a;lia.
Qed.
Lemma Yfhp {F}(s:state 64 F)tab ns i dst:FLOOKUP(locals s)(strlit "t")=Some(ValWord tab) ->FLOOKUP(locals s)(strlit "leaf")=Some(ValWord i) ->memaddrs s(tab+n2w 40)%w ->memory s(tab+n2w 40)%w=Word ns ->eval s(Op asm.Add[panLang.Load One(Op asm.Add[Var Local(strlit "t");panLang.Const(n2w 40)]);Panop Mul[Var Local(strlit "leaf");panLang.Const(n2w 32)];panLang.Const(n2w 8)])=Some(ValWord dst) ->dst=Yb6 ns i(n2w 8).
Proof.
intros Lt Li Dm Mm E;cbn[eval extra.OPT_MMAP]in E;rewrite Lt,Li in E;cbn in E.
rewrite(proj1 WORD_ADD_0)in E;unfold mem_load,mem_load_f in E;cbn in E.
destruct(classical_dec _)as[_|N];[|contradiction].
rewrite Mm in E;cbn in E;injection E as<-;unfold Yb6;rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma Yfhq {F}(s t:state 64 F)nodes bits live tag:memory t=memory s ->memaddrs t=memaddrs s ->YpQ s nodes bits live tag ->YpQ t nodes bits live tag.
Proof. intros M D;unfold YpQ,YkV,YfZ;rewrite M,D;exact id. Qed.
Lemma Yfhr {F}(s t:state 64 F)k:evaluate(YsN,s)=(None,t) ->walk_preserves k YsN=true ->FLOOKUP(locals t)k=FLOOKUP(locals s)k/\Yj t=Yj s.
Proof.
intros E W;destruct(Y4M k YsN W s t None E)as(Obs&_);specialize(Obs I).
unfold Yacf in Obs;split;[exact(f_equal snd Obs)|exact(f_equal fst Obs)].
Qed.
Ltac nfin L Ln Lj J D Fit Ah Cs:=destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->);exact(Yfho _ _ _ _ _ _ _ _ _ _ _ Ln Lj J D ltac:(lia)Fit Ah Cs).
Theorem set_sites {F}(e x:state 64 F)hp r(a:word 64)de dv dst:YGP e hp r ->sok(params(strlit "htab_set"))e ->(w2n a+8<=w2n hp \/w2n Yy<=w2n a) ->YeV9 a(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(Yde(table_arrays_at r)) ->lreach(Yh guestFn_htab_set)e(panLang.Store de dv)x ->hdr_de de=false ->eval x de=Some(ValWord dst) ->a<>dst.
Proof.
intros Sr So Ah Ap L Hd D.
pose proof Sr as(M&T&Hpe&_&_&Kw&_&Ct);unfold Ya in T.
destruct(YeUz e hp r Sr)as(pos&next&live0&slots&Rd&Pool&Bal&Nx&C2&Sbb&Al&S8).
destruct(So(strlit "value")One ltac:(vm_compute;reflexivity))as(vv&Lv&Sv);destruct(YeTY _ Sv)as(value& ->).
assert(Ce:code e=Yi)by exact(proj1 M).
set(tab:=Yo r)in*;set(ar:=table_arrays_at r)in*.
unfold Y0I in Ct;cbv zeta in Ct.
destruct Ct as(_&_&_&_&_&cur&next1&live&slots1&_&_&_&_&_&_&Cases).
set(ns:=array_nodes ar)in*;set(ord:=array_order ar)in*;set(cap:=Yde ar)in*.
set(size:=Yaw r)in*.
cbn[Yh guestFn_htab_set body]in L.
apply Ymr in L;destruct L as[[E0 _]|(v1&Ev1&_&L)];[discriminate E0|].
apply Ymr in L;destruct L as[[E0 _]|(v2&_&_&L)];[discriminate E0|].
set(e2:=set_var(strlit "stride")v2(set_var(strlit "klen")v1 e))in L.
apply Yfy in L;destruct L as[[E0 _]|(bd1&ls1&rt1&val1&z1&En1&Run1&_&_&L)];[discriminate E0|].
destruct(YeUv e2(strlit "htab_find_leaf")_ _ _ _ _ _ ltac:(vm_compute;reflexivity)Ce En1 Run1)as(M1&G1&D1&C1).
destruct(YeVI e2 _ _ _ _ Ce En1)as(-> &Tl).
set(c1:=set_locals ls1(dec_clock e2))in*.
assert(Tc1:Ya c1(strlit "t")tab)by(unfold Ya;rewrite Tl;unfold e2;lk;exact T).
set(x1:=set_var(strlit "leaf")val1(set_locals(locals e2)z1))in L.
apply Ymr in L;destruct L as[[E0 _]|(v3&_&_&L)];[discriminate E0|].
set(x2:=set_var(strlit "keys")v3 x1)in L.
apply YdW in L;destruct L as[[E0 _]|[L|(x3&E3&L)]];[discriminate E0| |].
{ apply YEw in L;destruct L as[[E0 _]|(w&_&L)];[discriminate E0|];destruct(negb(bool_decide(w=n2w 0)));[|nostore L].
apply Yfy in L;destruct L as[[E0 _]|(bdx&lsx&rtx&vx&zx&_&_&_&_&L)];[discriminate E0|].
apply YdW in L;destruct L as[[E0 _]|[L|(x9&_&L)]];[discriminate E0|hdr_bad L Hd|nostore L]. }
destruct(guardA _ _ _ _ E3 ltac:(vm_compute;reflexivity))as(-> &NZ).
destruct Cases as[(_&Rk&_)|(Pos&root&tag&RI)].
{ pose proof(YcBa c1 z1 tab val1 Tc1 Rk Run1)as V1.
exfalso;refine(NZ(n2w 0)_ eq_refl);unfold x2,x1;lk;rewrite V1;reflexivity. }
destruct RI as(IR&_&_);destruct IR as(Ar&Cc&S0&S24&S40&S48&S56&Tree&Index).
pose proof Tree as(O&Vr&B&Lf).
destruct(YbY2 c1 z1 tab _ ns root live tag val1 Tc1 S0 S40 S56 O Vr Run1)as(i& -> &Li&Zi).
assert(Ni:i<>n2w 0)by(apply NZ;unfold x2,x1;lk;reflexivity).
destruct Zi as[Zi|Tg];[contradiction|].
assert(Ib:w2n i<=cap)by exact(B i Li).
assert(Lt2:FLOOKUP(locals x2)(strlit "t")=Some(ValWord tab))by(unfold x2,x1,e2;lk;exact T).
assert(Li2:FLOOKUP(locals x2)(strlit "leaf")=Some(ValWord i))by(unfold x2,x1;lk;reflexivity).
apply Yfy in L;destruct L as[[E0 _]|(bd4&ls4&rt4&val4&z4&En4&Run4&_&_&L)];[discriminate E0|].
assert(C2x:code x2=Yi)by exact(eq_trans C1 Ce).
destruct(YeUv x2(strlit "memeq")_ _ _ _ _ _ ltac:(vm_compute;reflexivity)C2x En4 Run4)as(M4&G4&D4&C4).
set(x4:=set_var(strlit "eq")val4(set_locals(locals x2)z4))in L.
assert(Mx4:memory x4=memory e)by exact(eq_trans M4 M1).
assert(Dx4:memaddrs x4=memaddrs e)by exact(eq_trans D4 D1).
assert(Lt4:FLOOKUP(locals x4)(strlit "t")=Some(ValWord tab))by(unfold x4;lk;exact Lt2).
assert(Li4:FLOOKUP(locals x4)(strlit "leaf")=Some(ValWord i))by(unfold x4;lk;exact Li2).
apply YdW in L;destruct L as[[E0 _]|[L|(x5&E5&L)]];[discriminate E0| |].
{ apply YEw in L;destruct L as[[E0 _]|(w&_&L)];[discriminate E0|];destruct(negb(bool_decide(w=n2w 0)));[|nostore L].
apply YdW in L;destruct L as[[E0 _]|[L|(x9&_&L)]];[discriminate E0| |nostore L].
destruct(store_leaf _ _ _ _ _ _ L)as(-> & -> & ->).
unfold Yan,Yl in S40.
assert(Dm:memaddrs x4(tab+n2w 40)%w)by(rewrite Dx4;exact(proj1 S40)).
assert(Mm:memory x4(tab+n2w 40)%w=Word ns)by(rewrite Mx4;exact(proj2 S40)).
rewrite(Yfhp x4 tab ns i dst Lt4 Li4 Dm Mm D).
apply(YeVN tab ns ord cap a _ Ar Ap);left;exists i,8;split;[exact Ib|split;[lia|reflexivity]]. }
assert(X5:x5=x4).
{ refine(YeV5 x4 x5 _(Seq(panLang.Store(Op asm.Add[panLang.Load One(Op asm.Add[Var Local(strlit "t");panLang.Const(n2w 40)]);Panop Mul[Var Local(strlit "leaf");panLang.Const(n2w 32)];panLang.Const(n2w 8)])(Var Local(strlit "value")))(panLang.Return(panLang.Const(n2w 0))))eq_refl E5). }
subst x5.
assert(V1:v1=ValWord(n2w size)).
{ pose proof(tab_ld e tab _ v1 T Ev1)as V;unfold Yan,Yl in S0;rewrite(proj2 S0)in V;exact V. }
subst v1.
assert(Sz:size<=60)by(destruct Kw as[[H|[H|[H|H]]]|H];rewrite H;lia).
apply Yfy in L;destruct L as[[E0 _]|(bd6&ls6&rt6&val6&z6&En6&Run6&_&_&L)];[discriminate E0|].
assert(C4x:code x4=Yi)by exact(eq_trans C4 C2x).
destruct(YeUv x4(strlit "htab_first_diff")_ _ _ _ _ _ ltac:(vm_compute;reflexivity)C4x En6 Run6)as(M6&G6&D6&C6).
destruct(Yfhk x4 _ _ _ _ _ _ C4x En6)as(-> &Kl).
assert(Kl4:FLOOKUP(locals x4)(strlit "klen")=Some(ValWord(n2w size)))by(unfold x4,x2,x1,e2;lk;reflexivity).
destruct(YabO _ z6 size val6(eq_trans Kl Kl4)ltac:(change(dimword 64)with 18446744073709551616;lia)Run6)as(dw& -> &Dw).
set(x6:=set_var(strlit "d")(ValWord dw)(set_locals(locals x4)z6))in L.
assert(Mx6:memory x6=memory e)by exact(eq_trans M6 Mx4).
assert(Dx6:memaddrs x6=memaddrs e)by exact(eq_trans D6 Dx4).
assert(Lt6:FLOOKUP(locals x6)(strlit "t")=Some(ValWord tab))by(unfold x6;lk;exact Lt4).
apply Ymr in L;destruct L as[[E0 _]|(v7&Ev7&_&L)];[discriminate E0|].
pose proof(tab_ld x6 tab _ v7 Lt6 Ev7)as V7;rewrite Mx6 in V7;unfold Yan,Yl in S40;rewrite(proj2 S40)in V7;subst v7.
apply Ymr in L;destruct L as[[E0 _]|(v8&Ev8&_&L)];[discriminate E0|].
cbn in Ev8;injection Ev8 as<-.
apply Ymr in L;destruct L as[[E0 _]|(v9&Ev9&_&L)];[discriminate E0|].
assert(Lt8:FLOOKUP(locals(set_var(strlit "p")(Val(Word(n2w 0)))(set_var(strlit "nodes")(Val(Word ns))x6)))(strlit "t")=Some(ValWord tab))by(lk;exact Lt6).
pose proof(tab_ld _ tab _ v9 Lt8 Ev9)as V9;change(memory(set_var(strlit "p")(Val(Word(n2w 0)))(set_var(strlit "nodes")(Val(Word ns))x6)))with(memory x6)in V9.
rewrite Mx6 in V9;unfold Yan,Yl in S56;rewrite(proj2 S56)in V9;subst v9.
set(xl:=set_var(strlit "n")(Val(Word root))(set_var(strlit "p")(Val(Word(n2w 0)))(set_var(strlit "nodes")(Val(Word ns))x6)))in L.
apply YdW in L;destruct L as[[E0 _]|[L|(xw&Ew&L)]];[discriminate E0| |].
{ exfalso;refine(Yfhn _ _ _ _ _ _ L);vm_compute;reflexivity. }
assert(Ew':evaluate(YsN,xl)=(None,xw))by(rewrite<-Ew;f_equal;f_equal;vm_compute;reflexivity).
assert(Mxl:memory xl=memory e)by exact Mx6.
assert(Dxl:memaddrs xl=memaddrs e)by exact Dx6.
pose proof(Yfhq e xl ns _ live tag Mxl Dxl O)as Oxl.
assert(Bits:w2n dw<=w2n(n2w size*n2w 8:word 64)).
{ rewrite word_mul_n2w,w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia]. }
assert(Lnl:Ya xl(strlit "nodes")ns)by(unfold Ya,xl;lk;reflexivity).
assert(Ldl:Ya xl(strlit "d")dw)by(unfold Ya,xl,x6;lk;reflexivity).
assert(W0:YbZ4 xl live).
{ exists root,(n2w 0);unfold Ya,xl;lk;split;[reflexivity|split;[exact Vr|split;[reflexivity|left;reflexivity]]]. }
destruct(YbZ5 xl xw ns _ live tag dw Oxl Lnl Ldl Bits W0 Ew')as(nw&pw&Lnw&Lvn&Lpw&Lvp).
destruct(Yfhr xl xw(strlit "t")Ew' ltac:(vm_compute;reflexivity))as(Ktw&Fr).
assert(Mw:memory xw=memory e)by(rewrite<-Mxl;exact(f_equal(@memory 64 F)Fr)).
assert(Dw':memaddrs xw=memaddrs e)by(rewrite<-Dxl;exact(f_equal(@memaddrs 64 F)Fr)).
assert(Cxw:code xw=Yi)by exact(eq_trans(f_equal(@code 64 F)Fr)(eq_trans C6 C4x)).
assert(Gw:FLOOKUP(globals xw)(strlit "heap_ptr")=FLOOKUP(globals e)(strlit "heap_ptr")).
{ assert(Gq:globals xw=globals xl)by exact(f_equal(@globals 64 F)Fr);rewrite Gq;change(FLOOKUP(globals z6)(strlit "heap_ptr")=FLOOKUP(globals e)(strlit "heap_ptr"));rewrite G6.
change(FLOOKUP(globals z4)(strlit "heap_ptr")=FLOOKUP(globals e)(strlit "heap_ptr"));rewrite G4;exact G1. }
assert(Ttw:FLOOKUP(locals xw)(strlit "t")=Some(ValWord tab))by(rewrite Ktw;unfold xl,x6;lk;exact Lt4).
assert(Vxw:FLOOKUP(locals xw)(strlit "value")=Some(Val value)).
{ rewrite(proj1(Yfhr xl xw(strlit "value")Ew' ltac:(vm_compute;reflexivity)));unfold xl,x6,x4,x2,x1,e2;lk;exact Lv. }
assert(Dxw:FLOOKUP(locals xw)(strlit "d")=Some(ValWord dw)).
{ rewrite(proj1(Yfhr xl xw(strlit "d")Ew' ltac:(vm_compute;reflexivity)));unfold xl,x6;lk;reflexivity. }
apply Yfy in L;destruct L as[[E0 _]|(bdl&lsl&rtl&vall&zl&Enl&Runl&_&_&L)];[discriminate E0|].
destruct(YeV8 xw bdl lsl rtl Cxw Enl)as(-> &Vl&Tlx).
set(cl:=set_locals lsl(dec_clock xw))in*.
assert(Tcl:Ya cl(strlit "t")tab)by(unfold Ya;rewrite Tlx;exact Ttw).
pose proof(YeUw e cl _ _ _ _ _ _ _ _ _ _ _ Rd(eq_trans Cxw(eq_sym Ce))Mw Dw' Gw Tcl)as Rdcl.
assert(Mcl:mapped cl)by(split;[exact Cxw|change(memaddrs xw=ordinaryDomain);rewrite Dw';exact(proj2 M)]).
assert(Vcl:FLOOKUP(locals cl)(strlit "value")=Some(Val value))by(rewrite Vl;exact Vxw).
pose proof(YeV1 e cl _ _ _ _ _ Pool Mw Dw')as Poolcl.
set(xnl:=set_var(strlit "nl")vall(set_locals(locals xw)zl))in L.
apply Yfy in L;destruct L as[[E0 _]|(bdn&lsn&rtn&valn&zn&Enn&Runn&_&_&L)];[discriminate E0|].
assert(Cz:code zl=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Runl);exact Cxw).
destruct(Yfhm xnl bdn lsn rtn Cz Enn)as(-> &Bit&Tn).
set(c3:=set_locals lsn(dec_clock xnl))in*.
assert(Tc3:Ya c3(strlit "t")tab)by(unfold Ya;rewrite Tn;unfold xnl;lk;exact Ttw).
destruct(YeV2 cl zl r hp pos next live0 slots value vall Rdcl Mcl Vcl Poolcl Bal Nx C2 Sbb Al S8 Runl c3 Cz eq_refl eq_refl eq_refl Tc3)as((nlw& -> &Nlb) &pos' &free' &next' &Rd3).
assert(Bit':FLOOKUP(locals c3)(strlit "bit")=Some(ValWord dw))by(rewrite Bit;unfold xnl;lk;exact Dxw).
destruct(Yfhi c3 zn tab _ _ _ _ _ _ _ _ _ hp dw valn Rd3 Bit' Runn)as(idx&nodes' &cap' & -> &Ixb&Le&M40&Fit' &Cs0).
change(Yde(table_arrays_at r))with cap in Le,Nlb,Cs0.
set(xni:=set_var(strlit "ni")(ValWord idx)(set_locals(locals xnl)zn))in L.
apply YdW in L;destruct L as[[E0 _]|[L|(xa&Ea&L)]];[discriminate E0|nostore L|].
destruct(assign_eval _ _ _ _ Ea)as(va&Eva& ->).
assert(Ltni:FLOOKUP(locals xni)(strlit "t")=Some(ValWord tab))by(unfold xni,xnl;lk;exact Ttw).
pose proof(tab_ld xni tab _ va Ltni Eva)as Va;change(memory xni)with(memory zn)in Va;rewrite M40 in Va;subst va.
set(xa:=set_var(strlit "nodes")(Val(Word nodes'))xni)in L.
assert(Ln:FLOOKUP(locals xa)(strlit "nodes")=Some(ValWord nodes'))by(unfold xa;lk;reflexivity).
assert(Lni:FLOOKUP(locals xa)(strlit "ni")=Some(ValWord idx))by(unfold xa,xni;lk;reflexivity).
assert(Lnlf:FLOOKUP(locals xa)(strlit "nl")=Some(ValWord nlw))by(unfold xa,xni,xnl;lk;reflexivity).
assert(Lnn:FLOOKUP(locals xa)(strlit "n")=Some(ValWord nw))by(unfold xa,xni,xnl;lk;exact Lnw).
assert(Lpp:FLOOKUP(locals xa)(strlit "p")=Some(ValWord pw))by(unfold xa,xni,xnl;lk;exact Lpw).
assert(Jn:w2n nw<=cap')by(pose proof(B nw Lvn);lia).
assert(Jp:w2n pw<=cap')by(destruct Lvp as[->|Lv'];[rewrite w2n_n2w;cbn;lia|pose proof(B pw Lv');lia]).
assert(Jl:w2n nlw<=cap')by lia.
assert(Cs:(nodes',cap')=(ns,cap) /\(w2n a+8<=w2n ns \/w2n ns+(cap+1)*32<=w2n a) \/w2n hp<=w2n nodes').
{ destruct Cs0 as[Eq|H];[left;split;[exact Eq|exact(proj1 Ap)]|right;exact H]. }
clear -L Hd D Ln Lni Lnlf Lnn Lpp Ixb Jn Jp Jl Fit' Ah Cs.
apply YdW in L;destruct L as[[E0 _]|[L|(y1&E1&L)]];[discriminate E0|nfin L Ln Lni Ixb D Fit' Ah Cs|].
destruct(YeVJ _ _ _ _ E1)as(Q&_&_);rewrite<-Q in Ln,Lni,Lnlf,Lnn,Lpp;clear Q.
apply YdW in L;destruct L as[[E0 _]|[L|(y2&E2&L)]];[discriminate E0|nfin L Ln Lnlf Jl D Fit' Ah Cs|].
destruct(YeVJ _ _ _ _ E2)as(Q&_&_);rewrite<-Q in Ln,Lni,Lnlf,Lnn,Lpp;clear Q.
apply YdW in L;destruct L as[[E0 _]|[L|(y3&E3&L)]];[discriminate E0|nfin L Ln Lnn Jn D Fit' Ah Cs|].
destruct(YeVJ _ _ _ _ E3)as(Q&_&_);rewrite<-Q in Ln,Lni,Lnlf,Lnn,Lpp;clear Q.
apply YdW in L;destruct L as[[E0 _]|[L|(y4&E4&L)]];[discriminate E0| |].
{ apply YEw in L;destruct L as[[E0 _]|(w&_&L)];[discriminate E0|];destruct(negb(bool_decide(w=n2w 0))); (apply YdW in L;destruct L as[[E0 _]|[L|(y5&E5&L)]];[discriminate E0|nfin L Ln Lni Ixb D Fit' Ah Cs|];destruct(YeVJ _ _ _ _ E5)as(Q&_&_);rewrite<-Q in Ln,Lni;nfin L Ln Lni Ixb D Fit' Ah Cs). }
rewrite<-(kl _ _(strlit "nodes")_ E4 ltac:(vm_compute;reflexivity))in Ln.
rewrite<-(kl _ _(strlit "ni")_ E4 ltac:(vm_compute;reflexivity))in Lni.
rewrite<-(kl _ _(strlit "p")_ E4 ltac:(vm_compute;reflexivity))in Lpp.
apply YdW in L;destruct L as[[E0 _]|[L|(y6&E6&L)]];[discriminate E0| |nostore L].
apply YEw in L;destruct L as[[E0 _]|(w&_&L)];[discriminate E0|];destruct(negb(bool_decide(w=n2w 0)));[hdr_bad L Hd|].
apply YEw in L;destruct L as[[E0 _]|(w' &_&L)];[discriminate E0|];destruct(negb(bool_decide(w'=n2w 0)));nfin L Ln Lpp Jp D Fit' Ah Cs.
Qed.
  Example set_shape:shkp(fun d=>negb(hdr_de d))(params(strlit "htab_set"))(Yh guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfhs:FLOOKUP Yi(strlit "htab_set")=Some(params(strlit "htab_set"),(Yh guestFn_htab_set,One)).
Proof. vm_compute;reflexivity. Qed.
End QbJ2.
Module QbJ3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRz Qlc Qmo Qf7 Qaw Qah Qav QG QQ QT QJ QbIi Qcq Qa9 QgR Qat Qmv QnC QbJ2 Qr8 QU Qac Qeg.
Open Scope N_scope.
Local Opaque evaluate.
Definition Yfht(p:prog 64):=match p with|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_new")|_=>false end.
Example constructor_heap_checks:forallb(YaD Yfht Qlc.writer_family)(functions guestAst)=true/\ forallb(YaD Yfht Ykd)(functions guestAst)=true/\ excludes_site Yfht Ykd YgO=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yfhu input ctxt s0 k name q s body ls rt rv fin:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(DecCall name One(strlit "htab_new")Yfgw q)s ->QJ.entry_call s(strlit "htab_new")Yfgw body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return rv),fin) ->exists tab stop,rv=ValWord tab/\sourceBase<=w2n tab/\Yzs fin tab stop 20 24.
Proof.
intros D start At Enter Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct constructor_heap_checks as(W&I&B).
destruct(YdbN start s Yfht(DecCall name One(strlit "htab_new")Yfgw q)M(Yaa _ _ _ D)W I eq_refl eq_refl B eq_refl At)as(tab&Ptr&Base&High&Align).
destruct(Yfgx _ _ _ _(proj1 Ms)Enter)as(-> &K&Cap).
destruct(Y6v(set_locals ls(dec_clock s))fin tab 20 24 4 rv Ms Ptr Base High Align ltac:(vm_compute;reflexivity)K Cap Run)as(Id&stop&New).
exists tab,stop;auto.
Qed.
Lemma Yfhv {F}(s:state 64 F)name key value tab lo b ls rt:mapped s ->sourceBase<=w2n tab ->Ya s name tab ->YQ9 s lo tab 20 24 ->QJ.entry_call s(strlit "htab_set")[Var Local name;key;value]b ls rt ->exists hp r,YGP(set_locals ls(dec_clock s))hp r.
Proof.
intros M Base Tab New Enter.
destruct(YdG s _ _ b ls rt _ _ _ 0%nat(strlit "t")(Var Local name) (proj1 M)Enter Yfhs eq_refl eq_refl)as(t&_&Arg&T).
change(FLOOKUP(locals s)name=Some(ValWord t))in Arg;rewrite Tab in Arg;injection Arg as<-.
destruct New as(hp&a&Ptr&_&Lim&Contents&_).
exists hp,({|Yo:=tab;Yaw:=20;table_lanes:=3;table_arrays_at:=a|}).
split;[exact M|split;[exact T|split;[exact Ptr|split;[exact Lim|]]]].
split;[exact Base|split;[left;left;reflexivity|split;[change(8<=24);lia|]]].
apply(YL9(set_locals ls(dec_clock s))hp tab 20 24 a).
exact(Ygu s _ hp hp tab 20 24 3 a Contents(N.le_refl _) (Ybc9 _(or_introl eq_refl))eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.
Lemma Yfhw {F}(s:state 64 F)name key value tab stop b ls rt:mapped s ->sourceBase<=w2n tab ->Ya s name tab ->Yzs s tab stop 20 24 ->QJ.entry_call s(strlit "htab_set")[Var Local name;key;value]b ls rt ->exists hp r,YGP(set_locals ls(dec_clock s))hp r.
Proof.
intros M Base Tab New Enter.
apply(Yfhv s name key value tab(n2w 0)b ls rt M Base Tab);[|exact Enter].
apply(created_state s(n2w 0)tab stop 20 24 New).
change(24<=w2n tab);change(2701131776<=w2n tab)in Base;lia.
Qed.
End QbJ3.
Module Q4I.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qae Qa0 Qdq QaT Qbm QZ QQ QJ Qab QU QT QN QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC Qaws Qawu QVv QUI Qcq Qab.
Import Parameters SourceSemantics.
Import QaQ Qawx QfO QtS Qht.
Import QbIi Ql4 Qbb Qbk QbIj QyN QbX QlD.
Import asm.
Import panLang.
Local Opaque evaluate Yi.
Definition Yfhx:prog 64:=match YcL with Dec _ _ _(Dec _ _ _(Dec _ _ _(DecCall _ _ _ _ q)))=>q|_=>Skip end.
Definition Yfhy:exp 64:=panLang.Load One(Op Add[Var Global(strlit "ev");Const(n2w 112)]).
Definition Yfhz off:exp 64:=panLang.Load One(Op Add[Var Local(strlit "msg");Const(n2w off)]).
Example written_prefix_shape:YcL=Dec(strlit "msg")One Yfhy(Dec(strlit "te")One(Yfhz 8) (Dec(strlit "benv")One(Yfhz 0)(DecCall(strlit "written")One(strlit "htab_new")Yfgw Yfhx))).
Proof. reflexivity. Qed.
Local Opaque Yfhx.
Lemma Yfi0 {F} root(start s t:state 64 F)key e q raised ret:reached root start(Dec key One e q)s ->evaluate(Dec key One e q,s)=(YdZ raised ret,t) ->exists w u,eval s e=Some(ValWord w) /\reached root start q(set_var key(ValWord w)s) /\ evaluate(q,set_var key(ValWord w)s)=(YdZ raised ret,u) /\Yj t=Yj u.
Proof.
intros At E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[x|]eqn:X in E;[|destruct raised;discriminate].
destruct(bool_decide _)eqn:Sh in E;[apply bool_decide_spec in Sh|destruct raised;discriminate].
destruct(YfI x(eq_sym Sh))as(w& ->).
destruct(evaluate(q,_))as[a u]eqn:B in E;injection E as -> <-.
exists w,u;split;[exact X|split;[eapply reached_child;[exact At|apply dec_run;assumption]|auto]].
Qed.
Theorem Yfi1 {F} root(start s t:state 64 F)raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbA u msg in mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s Yfhy=Some(ValWord msg) ->reached root start YcL s ->evaluate(YcL,s)=(YdZ raised ret,t) ->exists hp stop next last te ben,Yn s hp/\Ya next(strlit "written")hp/\ Yzs next hp stop 20 24/\scan next/\reached root start Yfhx next/\ evaluate(Yfhx,next)=(YdZ raised ret,last) /\Yj t=Yj last/\ Yfgz s next/\memaddrs next=memaddrs s/\be next=be s/\Yl s msg 8=Word te/\Yl s msg 0=Word ben/\ Ya next(strlit "msg")msg/\Ya next(strlit "te")te/\Ya next(strlit "benv")ben/\ forall a,w2n a+8<=w2n hp \/w2n hp+88<=w2n a ->memory next a=memory s a.
Proof.
intros scan M Gr Own Msg At Run;rewrite written_prefix_shape in At,Run.
destruct(Yfi0 _ _ _ _ _ _ _ _ _ At Run)as(m&u&V&At1&R1&F1).
rewrite Msg in V;injection V as<-.
destruct(Yfi0 _ _ _ _ _ _ _ _ _ At1 R1)as(te&v&ReadTe&At2&R2&F2).
destruct(Yfi0 _ _ _ _ _ _ _ _ _ At2 R2)as(ben&w&ReadBen&At3&R3&F3).
destruct(YKx _ _ _ _ ReadTe)as(m&Local&Te).
unfold Ya in Local;cbn[set_var set_locals locals]in Local;rewrite FLOOKUP_UPDATE in Local;injection Local as<-.
destruct(YKx _ _ _ _ ReadBen)as(m&Local&Ben).
unfold Ya in Local;cbn[set_var set_locals locals]in Local;rewrite !FLOOKUP_UPDATE in Local;injection Local as<-.
match type of R3 with evaluate(_,?x)=_=>set(caller:=x)in*end.
assert(Gc:scan caller)by(exact(Yz2 s caller _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns M eq_refl eq_refl eq_refl eq_refl Own Gr)).
destruct(Yfh0 root start caller w _ Yfhx raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gc Own At3 R3)as(hp&stop&next&last&Ptr&Written&New&G&Vis&End&F4&Names&Loc&Keep).
exists hp,stop,next,last,te,ben;split;[exact Ptr|split;[exact Written|split;[exact New|split;[exact G|split;[exact Vis|split;[exact End|]]]]]].
split;[now rewrite F1,F2,F3,F4|split;[exact Names|]].
pose proof(YbH _ _ _ _ Vis)as Dom;pose proof(YbH _ _ _ _ At)as D0.
pose proof(reached_byte_order _ _ _ _ Vis)as Byte;pose proof(reached_byte_order _ _ _ _ At)as B0.
split;[congruence|split;[congruence|split;[exact Te|split;[exact Ben|]]]].
repeat split;try exact Keep;unfold Ya;rewrite Loc by discriminate;unfold caller;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Q4I.
Module QbJ4.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qae Qa0 Qdq QaT Qbm QZ QQ QJ Qab QU Qad QT QN QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC Qaws Qawu QVv QUI Qcq Qab.
Import Parameters SourceSemantics.
Import QaQ Qawx QfO QtS Qht.
Import QbIi QBF Qmx Ql4 QbIj QyN QbX.
Import asm.
Import panLang.
Import Qa5 Q4I QbIh Qap QhU QgU QaB.
Local Opaque evaluate Yi.
Definition sender_read:exp 64:=panLang.Load One(Op Add[Var Local(strlit "te");Const(n2w 0)]).
Definition Yfi2:prog 64:=match Yfhx with Seq _ q=>q|_=>Skip end.
Example written_first_site:Yfhx=Seq(Yfgt sender_read)Yfi2.
Proof. reflexivity. Qed.
Local Opaque Yfi2.
Local Example setter_safe:evm_safe_callee 12(strlit "htab_set")=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfi3 {F}(s t:state 64 F)e q raised ret:code s=Yi ->evaluate(Seq(Yfgt e)q,s)=(YdZ raised ret,t) ->exists u,evaluate(Yfgt e,s)=(None,u) /\evaluate(q,u)=(YdZ raised ret,t).
Proof.
intros C E;destruct raised;[|exact(YaG(Yfgt e)q s t ret eq_refl E)].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Yfgt e,s))as[[r|]u]eqn:B;[|exists u;auto].
injection E as ->_;exfalso;exact(YbOK _ _ _(Yn9 12 _ setter_safe)s u ret C B).
Qed.
Theorem Yfi4 {F} root(start s t:state 64 F)raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbA u msg in mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s Yfhy=Some(ValWord msg) ->reached root start YcL s ->evaluate(YcL,s)=(YdZ raised ret,t) ->exists tab stop next last te ben,Yn s tab/\Yn next stop/\aligned 3 stop/\w2n tab+88<=w2n stop<=w2n Yy/\ Ya next(strlit "written")tab/\YJk next stop tab 20 24(Yxb YBT tab 24) /\scan next/\ reached root start Yfi2 next/\evaluate(Yfi2,next)=(YdZ raised ret,last) /\Yj t=Yj last/\ Yfgz s next/\Yl s msg 8=Word te/\Yl s msg 0=Word ben/\ Ya next(strlit "msg")msg/\Ya next(strlit "te")te/\Ya next(strlit "benv")ben/\ forall a,w2n a+8<=w2n tab \/w2n stop<=w2n a ->memory next a=memory s a.
Proof.
intros scan M Gr Own Rd Root Run.
destruct(Yfi1 root start s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Root Run)as(tab&stop&gate&last&te&ben&H&Written&New&G&Vis&Tail&Frame&Names&D&B&Tv&Bv&Lm&Lt&Lb&Keep).
assert(Mg:mapped gate).
{ split;[|rewrite D;exact(proj2 M)].
pose proof(YlT _ _ _ _ Vis)as V;pose proof(YlT _ _ _ _ Root)as R;pose proof(proj1 M);congruence. }
rewrite written_first_site in Vis,Tail.
destruct(Yfi3 _ _ _ _ _ _(proj1 Mg)Tail)as(next&Insert&End).
destruct(Yfgu _ _ _ _ _ Mg Written New Insert)as(Gl&Loc&Ptr&Ready&Kept).
pose proof New as(Hp&Al&Size&_).
destruct(evaluate_invariants _ _ _ _ Insert)as(D1&_&B1&_).
assert(Old:forall a,w2n a+8<=w2n tab \/w2n stop<=w2n a ->memory next a=memory s a).
{ intros a Out;rewrite Kept by exact Out;apply Keep;lia. }
assert(Scan:scan next).
{ refine(Yene s next _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns tab stop 48 ltac:(lia)ltac:(lia)ltac:(lia)M(proj1 Gr)(proj2 Gr)Own H Ptr Al ltac:(lia)_(eq_trans D1 D) (eq_trans B1 B)_).
- intros k InK;rewrite Gl;exact(Names k InK).
- intros;apply Old;tauto. }
exists tab,stop,next,last,te,ben;split;[exact H|split;[exact Ptr|split;[exact Al|split;[exact Size|]]]].
assert(Vn:reached root start Yfi2 next)by(eapply reached_child;[exact Vis|apply seq_right_run;exact Insert]).
assert(NamesEnd:Yfgz s next)by(intros key I;rewrite Gl;exact(Names key I)).
unfold Ya in*;rewrite Loc;exact(conj Written(conj Ready(conj Scan(conj Vn(conj End(conj Frame(conj NamesEnd(conj Tv(conj Bv(conj Lm(conj Lt(conj Lb Old)))))))))))).
Qed.
End QbJ4.
Module QbJ5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbJ3 QbIi Q4I QbJ4 QyN Qcq QnC QG QY QJ Qaq SiteTracker QbF8 Qe0 QU Qav Qca QF4 QFr Qb1Z QQ QN QT Qac Qah.
Open Scope N_scope.
Local Opaque evaluate.
Definition Yfi5(p:prog 64):=match p with|panLang.Call(Some(None,None))f[Var Local k;panLang.Load One(Op asm.Add[Var Local t;Const off]);Const v]=>bool_decide(f=strlit "htab_set") &&bool_decide(k=strlit "written") &&bool_decide(t=strlit "te") && (w2n off=?0) &&(w2n v=?1) |_=>false end.
Definition YSi:=Eval vm_compute in fwd_iter 30(callees YcL).
Definition Yfi6 f:=existsb(fun g=>bool_decide(f=g))YSi.
Example sender_scope:forallb(YaD Yfi5 Yfi6)(functions guestAst)=true/\ forallb Yfi6(callees YcL)=true/\ excludes_site Yfi5 Yfi6 Yfi2=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yfi7 {F} mark(en s:state 64 F)site:forallb(YaD mark Yfi6)(functions guestAst)=true ->code en=Yi ->reached YcL en site s ->mark site=true ->lreach YcL en site s.
Proof.
intros Closed C Visit Mark;destruct(YfVk _ _ _ _ Visit)as[R|(p&u&f&args&bd&ls&sh&L&Call&E&Path)];[exact R|].
pose proof((proj1(forallb_forall _ _))(proj1(proj2 sender_scope))_(YK4 _ _ _ _(lreach_sub _ _ _ _ L)Call))as Member.
pose proof(Ydb _ _ _ _ C L)as Cu.
pose proof(YaR mark Yfi6 Closed bd(set_locals ls(dec_clock u))_ _ Cu(YeI mark Yfi6 Closed _ _ _ _ _ _ Cu E Member)Path)as Off;congruence.
Qed.
Lemma Yfi8 input ctxt s0 k en site s xs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YcL en ->lreach YcL en site s ->YJ site(strlit "htab_set")xs ->exists gate tab stop,sourceBase<=w2n tab/\Ya gate(strlit "written")tab/\Yzs gate tab stop 20 24/\ lreach YcL en Yfhx gate/\lreach Yfhx gate site s.
Proof.
intros D start Root R Here.
pose proof(lr0 YcL en)as P.
rewrite written_prefix_shape in R.
change(lreach YcL en(Dec(strlit "msg")One Yfhy(Dec(strlit "te")One(Yfhz 8)(Dec(strlit "benv")One(Yfhz 0) (DecCall(strlit "written")One(strlit "htab_new")Yfgw Yfhx))))en)in P.
do 3(adv P R Here).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P R)as[(-> &_)|(cb&cl&cr&created_value&fin&NewEntry&Run&_&P1&R1)];[notsite Here|].
destruct(Yfhu input ctxt s0 k _ _ _ _ _ _ _ _ D(reached_trans _ _ _ _ _ _ Root(Y8 _ _ _ _ P))NewEntry Run)as(tab&stop& -> &Base&New).
lazymatch type of R1 with lreach _ ?gate _ _=>exists gate,tab,stop end;split;[exact Base|split;[apply Yrf|split;[exact New|exact(conj P1 R1)]]].
Qed.
Theorem Yfi9 input ctxt s0 k en site s xs b ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YcL en ->reached YcL en site s ->Yfi5 site=true ->YJ site(strlit "htab_set")xs ->QJ.entry_call s(strlit "htab_set")xs b ls rt ->exists hp r,YGP(set_locals ls(dec_clock s))hp r.
Proof.
intros D start Root Visit Mark Here Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct sender_scope as(Closed&Children&Tail).
destruct(Yfi8 input ctxt s0 k en site s xs D Root(Yfi7 Yfi5 en s site Closed(proj1 Me)Visit Mark)Here)as(gate&tab&stop&Base&Written&New&P1&R1).
rewrite written_first_site in P1,R1.
destruct(tseq _ _ _ _ _ _ _ P1 R1)as[(-> &_)|[At|(z&Run1&P2&R2)]];[discriminate Mark| |].
2:{ pose proof(YaR Yfi5 Yfi6 Closed _ _ _ _(Ydb _ _ _ _(proj1 Me)P2)Tail(Y8 _ _ _ _ R2));congruence. }
destruct(lreach_first _ _ _ _ At)as[(-> & ->)|(p&u&L&_)];[|inversion L].
destruct Here as[_<-].
eapply Yfhw;[exact Ms|exact Base|exact Written|exact New|exact Enter].
Qed.
End QbJ5.
Module QbJ6.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qau Qae Qa0 Qdq QaT Qbm QQ QJ Qab QU Qad QT QN QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC Qaws Qawu QVv QUI Qcq Qab.
Import Parameters SourceSemantics.
Import QaQ Qawx.
Import QbIi QBF Qmx Ql4 QbIj QyN QbX.
Import asm.
Import panLang.
Import Q4I QbIh Qap.
Import extra.
Import QQs QbJ4 Qmv Qeg.
Local Opaque evaluate Yi.
Definition YfiA:=Yfhz 32.
Definition recipient_guard:exp 64:=Cmp asm.Equal(Var Local(strlit "vz"))(Const(n2w 0)).
Definition YfiB:=If recipient_guard(Yfgt YfiA)Skip.
Definition YfiC:=match Yfi2 with DecCall _ _ _ _(Seq _ q)=>q|_=>Skip end.
Definition value_args:=match Yfi2 with DecCall _ _ _ args _=>args|_=>[]end.
Example recipient_prefix_shape:Yfi2=DecCall(strlit "vz")One(strlit "u256_is_zero")value_args(Seq YfiB YfiC).
Proof. reflexivity. Qed.
Local Opaque YfiC value_args.
Definition YU7 {F}(s t:state 64 F) (tab:word 64):=Yfgz s t/\memaddrs t=memaddrs s/\be t=be s/\ (exists hp top,Yn s hp/\Yn t top/\w2n hp<=w2n top) /\ forall a,w2n a+8<=w2n tab \/w2n Yy<=w2n a ->memory t a=memory s a.
Lemma YfiD {F}(s t:state 64 F)tab:Yfh1 s tab ->sourceBase<=w2n tab ->memaddrs t=memaddrs s ->be t=be s -> (forall h,Yn s h ->exists top,Yn t top/\aligned 3 top/\w2n h<=w2n top<=w2n Yy/\ forall a,w2n a+8<=w2n h ->memory t a=memory s a) ->Yfh1 t tab.
Proof.
intros(h&ar&H&A&Max&Ct&Sep)Base D B Move;destruct(Move h H)as(top&Ptr&Al&Size&Keep).
exists top,ar;split;[exact Ptr|split;[exact Al|split;[exact(proj2 Size)|split;[|exact Sep]]]].
refine(Ygu s t h top tab 20 24 3 ar Ct(proj1 Size) (Ybc9 _(or_introl eq_refl))eq_refl D B _).
intros b n a Seg In;apply Keep;pose proof(Yh1 s h tab 20 24 ar Ct Base ltac:(lia)b n Seg)as(_&_&Bound).
unfold YD in In;lia.
Qed.
Lemma YfiE {F} root(start s t:state 64 F)raised ret tab ptr:mapped s ->Yfh1 s tab ->Ya s(strlit "written")tab ->(forall v,eval s YfiA=Some v ->v=ValWord ptr) ->sourceBase<=w2n ptr ->w2n ptr+27<=w2n tab ->reached root start(Seq YfiB YfiC)s ->evaluate(Seq YfiB YfiC,s)=(YdZ raised ret,t) ->exists v,reached root start YfiC v/\evaluate(YfiC,v)=(YdZ raised ret,t) /\ locals v=locals s/\Yfh1 v tab/\YU7 s v tab.
Proof.
intros M State W Read Base Fit At E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YfiB,s))as[[r|]v]eqn:Opt.
{ injection E as ->_;destruct raised.
- exfalso;unfold YfiB in Opt;rewrite evaluate_eqn in Opt;cbn[evaluate_body]in Opt.
destruct(eval s recipient_guard)as[[[b]| |]|];try discriminate Opt;destruct(negb _);[|rewrite evaluate_eqn in Opt;discriminate Opt].
exact(YbOK(strlit "htab_set") [Var Local(strlit "written");YfiA;Const(n2w 1)]None(Yn9 12(strlit "htab_set")ltac:(vm_compute;reflexivity))s v ret(proj1 M)Opt).
- exfalso;unfold YfiB in Opt;rewrite evaluate_eqn in Opt;cbn[evaluate_body]in Opt.
destruct(eval s recipient_guard)as[[[b]| |]|];try discriminate;destruct(negb _);[exact(YnG(Yfgt YfiA)eq_refl s v ret Opt)|rewrite evaluate_eqn in Opt;discriminate]. }
exists v;split;[eapply reached_child;[exact At|apply seq_right_run;exact Opt]|split;[exact E|]].
unfold YfiB in Opt;rewrite evaluate_eqn in Opt;cbn[evaluate_body]in Opt;destruct(eval s recipient_guard)as[[[b]| |]|];try discriminate;destruct(negb _).
- assert(Key:eval s YfiA=Some(ValWord ptr)).
{ destruct(QaA.YbP _ _ _ _ _ Opt Logic.I)as(vs&p&ls&rt&rv&mid&Args&_).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "written");YfiA;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "written")))with(FLOOKUP(locals s)(strlit "written"))in Args;rewrite W in Args.
destruct(eval s YfiA)as[a|]eqn:R in Args;[rewrite(Read a R)in R;exact R|discriminate Args]. }
destruct(Yfh3 s v tab ptr _ M W Key Base Fit State Opt)as(Sv&G&L&Grow&Keep).
destruct(evaluate_invariants _ _ _ _ Opt)as(D&_&B&_);exact(conj L(conj Sv(conj G(conj D(conj B(conj Grow Keep)))))).
- rewrite evaluate_eqn in Opt;injection Opt as<-;split;[reflexivity|split;[exact State|]].
destruct State as(h&ar&H&_);split;[intros k In;reflexivity|split;[reflexivity|split;[reflexivity|split;[exists h,h;auto using N.le_refl|intros;reflexivity]]]].
Qed.
End QbJ6.
Module QbJ7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbJ3 QbJ4 QbIh QyN QbJ5 QbJ6 QQs Qbf Qae QnC QG QJ Qaq SiteTracker Qe0 QU Qav QF4 QFr Qb1Z QQ QT Qac Qah.
Open Scope N_scope.
Local Opaque evaluate.
Definition YfiF(p:prog 64):=match p with|panLang.Call(Some(None,None))f[Var Local k;panLang.Load One(Op asm.Add[Var Local t;Const off]);Const v]=>bool_decide(f=strlit "htab_set") &&bool_decide(k=strlit "written") &&bool_decide(t=strlit "msg") && (w2n off=?32) &&(w2n v=?1) |_=>false end.
Example recipient_scope:forallb(YaD YfiF Yfi6)(functions guestAst)=true/\ excludes_site YfiF Yfi6 YfiC=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfiG input ctxt s0 k en site s xs b ls rt:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YcL en ->reached YcL en site s ->YfiF site=true ->YJ site(strlit "htab_set")xs ->QJ.entry_call s(strlit "htab_set")xs b ls rt ->exists hp r,YGP(set_locals ls(dec_clock s))hp r.
Proof.
intros D start Root Visit Mark Here Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct recipient_scope as(Closed&Tail).
destruct(Yfi8 input ctxt s0 k en site s xs D Root(Yfi7 YfiF en s site Closed(proj1 Me)Visit Mark)Here)as(gate&tab&stop&Base&Written&New&P&R).
pose proof(path_mapped _ _ _ _ Me(Y8 _ _ _ _ P))as Mg.
rewrite written_first_site in P,R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[At|(z&Run1&P2&R2)]];[discriminate Mark| |].
{ destruct(lreach_first _ _ _ _ At)as[(-> &_)|(? & ? &L&_)];[discriminate Mark|inversion L]. }
destruct(Yfgu _ _ _ _ _ Mg Written New Run1)as(_&Loc&Ptr&Owned&_).
pose proof New as(_&Al&Size&_).
pose proof(Yfh2 z tab stop Ptr Al(proj2 Size)Base Owned)as State.
pose proof(YI _ _ _ _ Run1 Mg)as Mz.
rewrite recipient_prefix_shape in P2,R2.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P2 R2)as[(-> &_)|(rd&rl&rr&rv&mid&Call&Read&_&P3&R3)];[discriminate Mark|].
set(cond:=set_var(strlit "vz")rv(set_locals(locals z)mid))in*.
destruct Call as(vs&Args&Look&_);rewrite(proj1 Mz)in Look.
pose proof(Yb3 2(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs rd rl rr Look(set_locals rl(dec_clock z))mid _(proj1 Mz)Read)as Data.
destruct(evaluate_invariants _ _ _ _ Read)as(Dom&_&Byte&_).
assert(Mem:memory cond=memory z)by exact(f_equal fst Data).
assert(Gl:globals cond=globals z)by exact(f_equal snd Data).
assert(Pc:Yn cond stop)by(unfold Yn;rewrite Gl;exact Ptr).
assert(Sc:Yfh1 cond tab).
{ apply(YfiD z cond tab State Base Dom Byte).
intros h H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
exists stop;split;[exact Pc|split;[exact Al|split;[lia|intros;now rewrite Mem]]]. }
assert(Wc:Ya cond(strlit "written")tab).
{ unfold cond,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;exact Written. }
destruct(tseq _ _ _ _ _ _ _ P3 R3)as[(-> &_)|[At|(u&_&P4&R4)]];[discriminate Mark| |].
2:{ pose proof(YaR YfiF Yfi6 Closed _ _ _ _(Ydb _ _ _ _(proj1 Me)P4)Tail(Y8 _ _ _ _ R4));congruence. }
unfold YfiB in At.
destruct(tif _ _ _ _ _ _ _ _(lr0 _ _)At)as[(-> &_)|(w&_&_&In)];[discriminate Mark|].
destruct(negb(bool_decide(w=n2w 0)))in In;destruct(lreach_first _ _ _ _ In)as[(-> & ->)|(? & ? &L&_)];try solve[inversion L|discriminate Mark].
destruct Here as[_<-];eapply Yfhv;[exact Ms|exact Base|exact Wc|exact Sc|exact Enter].
Qed.
End QbJ7.
Module QbJ8.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qae Qaa Qa0 Qdq QaT Qbm QZ QQ QJ Qab QU Qad QT QN QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC Qaws Qawu QVv QUI Qcq Qab.
Import Parameters SourceSemantics.
Import QaQ Qawx QfO QtS Qht.
Import QbIi Qmx Ql4 QbIj QyN QbX.
Import asm.
Import panLang.
Import Qa5 Q4I QbIh Qap.
Import extra.
Import QQs QbJ4 Qmv Qbb Qbk QbJ6 QEs Qbf.
Local Opaque evaluate Yi.
Local Example zero_reader:arithmetic_reader 2(strlit "u256_is_zero")=true.
Proof. vm_compute;reflexivity. Qed.
Local Example zero_safe:evm_safe_callee 2(strlit "u256_is_zero")=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfiH {F} root(start s t:state 64 F)raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbA u msg in mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s Yfhy=Some(ValWord msg) ->Ytl s msg bs ->reached root start YcL s ->evaluate(YcL,s)=(YdZ raised ret,t) ->exists tab gate last te ben,Yn s tab/\Yfh1 gate tab/\scan gate/\YU7 s gate tab/\ reached root start YfiC gate/\evaluate(YfiC,gate)=(YdZ raised ret,last) /\Yj t=Yj last/\ Yl s msg 8=Word te/\Yl s msg 0=Word ben/\ Ya gate(strlit "written")tab/\Ya gate(strlit "msg")msg/\Ya gate(strlit "te")te/\Ya gate(strlit "benv")ben.
Proof.
intros scan M Gr Own Rd(ptr&Lower&Upper&_&Recipient)Root Run.
destruct(Yfi4 root start s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Root Run)as(tab&stop&gate&outer&te&ben&H&Hp&Al&Size&W&Ready&Sg&Visit&Tail&Frame&Names&Tv&Bv&Lm&Lt&Lb&Keep).
pose proof(proj1(proj1 Gr))as(base&os&fs&ws0&Ptr&A&Max&BL&TL&MF&Fst&Limit&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
assert(C:code gate=Yi)by(rewrite(YlT _ _ _ _ Visit),<-(YlT _ _ _ _ Root);exact(proj1 M)).
assert(D:memaddrs gate=memaddrs s)by(rewrite(YbH _ _ _ _ Visit),(YbH _ _ _ _ Root);reflexivity).
assert(B:be gate=be s)by(rewrite(reached_byte_order _ _ _ _ Visit),(reached_byte_order _ _ _ _ Root);reflexivity).
pose proof(Yfh2 gate tab stop Hp Al(proj2 Size)ltac:(lia)Ready)as State.
rewrite recipient_prefix_shape in Visit,Tail.
destruct(Yd6k raised root start gate outer(strlit "vz")One _ _ _ ret C(Yn9 2 _ zero_safe)Visit Tail)as(vs&p&ls&rt&val&mid&last&Args&Look&Call&E&Next&RunIf&Finish).
set(v:=set_var(strlit "vz")val(set_locals(locals gate)mid))in*.
rewrite C in Look.
pose proof(Yb3 2 _ zero_reader vs p ls rt Look(set_locals ls(dec_clock gate))mid _ C E)as Data.
assert(Mem:memory v=memory gate)by(exact(f_equal fst Data)).
assert(Gl:globals v=globals gate)by(exact(f_equal snd Data)).
destruct(evaluate_invariants _ _ _ _ E)as(Dv&_&Bv' &_).
assert(Mv:mapped v)by(split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ E)C)|change(memaddrs mid=ordinaryDomain);rewrite Dv;change(memaddrs gate=ordinaryDomain);rewrite D;exact(proj2 M)]).
assert(Hv:Yn v stop)by(unfold Yn;rewrite Gl;exact Hp).
assert(Sv:Yfh1 v tab).
{ apply(YfiD gate v tab State ltac:(lia)Dv Bv').
intros h Hh;unfold Yn in Hp,Hh;rewrite Hp in Hh;injection Hh as<-.
exists stop;split;[exact Hv|split;[exact Al|split;[lia|intros;now rewrite Mem]]]. }
assert(Loc:forall k,k<>strlit "vz" ->FLOOKUP(locals v)k=FLOOKUP(locals gate)k).
{ intros k Ne;unfold v;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Msg:Ya v(strlit "msg")msg)by(unfold Ya;rewrite Loc by discriminate;exact Lm).
assert(Wv:Ya v(strlit "written")tab)by(unfold Ya;rewrite Loc by discriminate;exact W).
assert(Rv:forall z,eval v YfiA=Some z ->z=ValWord ptr).
{ change(forall z,eval v(panLang.Load One(increment(strlit "msg")(n2w 32)))=Some z ->z=ValWord ptr).
intros z E0;change(match eval v(increment(strlit "msg")(n2w 32))with|Some(Val(Word a))=>mem_load One a(memaddrs v)(memory v)(structs v)|_=>None end=Some z)in E0.
rewrite(Ybj _ _ _ _ Msg)in E0;cbn[mem_load mem_load_f]in E0.
cbn[ValWord]in E0;destruct(classical_dec _)in E0;try discriminate E0.
unfold Yl in Recipient;rewrite Mem,Keep in E0 by(left;rewrite Yq by(pose proof(w2n_lt tab);lia);lia).
rewrite Recipient in E0;injection E0 as<-;reflexivity. }
destruct(YfiE root start v last raised ret tab ptr Mv Sv Wv Rv Lower ltac:(lia)Next RunIf)as(z&At&End&Lz&Sz&Gz&Dz&Bz& (hv&hz&Pv&Pz&Growth) &Kept).
unfold Yn in Hv,Pv;rewrite Hv in Pv;injection Pv as<-.
pose proof Sz as(h&ar&Ph&Az&Hz&_);unfold Yn in Ph,Pz;rewrite Pz in Ph;injection Ph as<-.
assert(Old:forall a,w2n a+8<=w2n tab \/w2n Yy<=w2n a ->memory z a=memory s a).
{ intros a Out;rewrite Kept by exact Out;rewrite Mem;apply Keep;lia. }
assert(G:Yfgz s z)by(intros k I;rewrite(Gz k I),Gl;exact(Names k I)).
assert(Dend:memaddrs z=memaddrs s)by(exact(eq_trans Dz(eq_trans Dv D))).
assert(Bend:be z=be s)by(exact(eq_trans Bz(eq_trans Bv' B))).
assert(Scan:scan z).
{ refine(Yene s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns tab hz 48 ltac:(lia)ltac:(lia)ltac:(lia)M(proj1 Gr)(proj2 Gr)Own H Pz Az ltac:(lia)G Dend Bend _);intros;apply Old;tauto. }
exists tab,z,last,te,ben;split;[exact H|split;[exact Sz|split;[exact Scan|split]]].
- split;[exact G|split;[exact Dend|split;[exact Bend|split;[exists tab,hz;split;[exact H|split;[exact Pz|lia]]|exact Old]]]].
- split;[exact At|split;[exact End|split;[exact(eq_trans Frame Finish)|split;[exact Tv|split;[exact Bv|]]]]].
unfold Ya in*;rewrite Lz;repeat split;rewrite Loc by discriminate;assumption.
Qed.
End QbJ8.
Module QbJ9.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qae Qa0 Qdq QaT Qbm QZ QQ QJ Qab QU QT QN QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC Qaws Qawu QVv QUI Qcq Qab.
Import Parameters SourceSemantics.
Import QaQ Qawx QfO Qht.
Import QbIi Ql4 QbIj QyN QbX.
Import asm.
Import panLang.
Import Qa5 Q4I QbIh Qap.
Import extra.
Import QQs QbJ4 Qmv Qeg Qbb Qbk QbJ6 QEs QbJ8.
Local Opaque evaluate Yi.
Definition YkE:=match YfiC with DecCall _ _ _ _ q=>q|_=>Skip end.
Example second_binding_shape:YfiC=DecCall(strlit "set_for")One(strlit "htab_new")Yfgw YkE.
Proof. reflexivity. Qed.
Local Opaque YkE.
Theorem YfiI {F} root(start s t:state 64 F)raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbA u msg in mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s Yfhy=Some(ValWord msg) ->Ytl s msg bs ->reached root start YcL s ->evaluate(YcL,s)=(YdZ raised ret,t) ->exists written second stop gate last te ben,Yn s written/\sourceBase<=w2n written/\w2n written+88<=w2n second/\ YCT gate YnM written 20 24 second/\Yzs gate second stop 20 24/\scan gate/\YU7 s gate written/\ reached root start YkE gate/\evaluate(YkE,gate)=(YdZ raised ret,last) /\Yj t=Yj last/\ Yl s msg 8=Word te/\Yl s msg 0=Word ben/\ Ya gate(strlit "written")written/\Ya gate(strlit "set_for")second/\ Ya gate(strlit "msg")msg/\Ya gate(strlit "te")te/\Ya gate(strlit "benv")ben.
Proof.
intros scan M Gr Own Rd Rec Root Run.
destruct(YfiH root start s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Rec Root Run)as(tab&gate&outer&te&ben&H&State&Sg& (Names&D&B&Grow&Keep) &At&Tail&Frame&Tv&Bv&W&Lm&Lt&Lb).
assert(Mg:mapped gate).
{ split;[rewrite(YlT _ _ _ _ At),<-(YlT _ _ _ _ Root);exact(proj1 M)|rewrite D;exact(proj2 M)]. }
pose proof(proj1(proj1 Gr))as(base&os&fs&ws0&Ptr&A&Max&BL&TL&MF&Fst&Limit&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct Rec as(ptr&Lower&Upper&_).
assert(Base:sourceBase<=w2n tab)by lia.
rewrite second_binding_shape in At,Tail.
destruct(Yfh0 root start gate outer(strlit "set_for")YkE raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns Mg Sg Own At Tail)as(second&stop&z&last&Hp&Sf&New&Sz&Atz&End&Fz&Nz&Loc&Kept).
pose proof New as(Pz&Az&Size&_).
pose proof(YejR gate YnM tab 20 24 second State Base ltac:(lia)Hp)as Within.
assert(Dz:memaddrs z=memaddrs gate)by(rewrite(YbH _ _ _ _ Atz),(YbH _ _ _ _ At);reflexivity).
assert(Bz:be z=be gate)by(rewrite(reached_byte_order _ _ _ _ Atz),(reached_byte_order _ _ _ _ At);reflexivity).
assert(Ret:YCT z YnM tab 20 24 second).
{ refine(YejS gate z _ _ _ _ 3 second Within Base ltac:(lia) (Ybc9 _(or_introl eq_refl))eq_refl Dz Bz _ _).
- intros h Hh;unfold Yn in Hp,Hh;rewrite Hp in Hh;injection Hh as<-;exists stop;split;[exact Pz|split;[exact Az|lia]].
- intros c _ Fit;apply Kept;now left. }
assert(Order:w2n tab+88<=w2n second).
{ destruct Within as(h&ar&_&_&_&Ct&_&Bound).
exact(Bound tab 88(or_introl(conj eq_refl eq_refl))). }
exists tab,second,stop,z,last,te,ben;split;[exact H|split;[exact Base|split;[exact Order|split;[exact Ret|split;[exact New|split;[exact Sz|split]]]]]].
- split;[intros k I;rewrite(Nz k I);exact(Names k I)|split;[exact(eq_trans Dz D)|split;[exact(eq_trans Bz B)|split]]].
+exists tab,stop;split;[exact H|split;[exact Pz|lia]].
+intros a Out;rewrite Kept;[now apply Keep|destruct Out;[left|right];lia].
- split;[exact Atz|split;[exact End|split;[exact(eq_trans Frame Fz)|split;[exact Tv|split;[exact Bv|]]]]].
unfold Ya in*;repeat split;try exact Sf;rewrite Loc by discriminate;assumption.
Qed.
End QbJ9.
Module QbJA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRz Qlc Qaw Qah QG QQ QT QJ QbIi Qcq Qa9 Qat Qmv QnC QbJ2 QU Qac Qeg.
Open Scope N_scope.
Local Opaque evaluate.
Import QbJ3 QKD QQs QbJ6 QbJ9 QaEj Qab Qae.
Theorem YfiJ input ctxt s0 k s b ls rt rv fin written:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YfiC s ->Yfh1 s written ->sourceBase<=w2n written ->Ya s(strlit "written")written ->QJ.entry_call s(strlit "htab_new")Yfgw b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),fin) ->let gate:=set_var(strlit "set_for")rv(set_locals(locals s)fin)in exists second,rv=ValWord second/\w2n written+88<=w2n second/\Yjf gate written second/\ Ya gate(strlit "written")written/\Ya gate(strlit "set_for")second.
Proof.
intros D start At State Base Named Enter Run gate.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
rewrite second_binding_shape in At;destruct constructor_heap_checks as(W&I&B).
destruct(YdbN start s Yfht(DecCall(strlit "set_for")One(strlit "htab_new")Yfgw YkE)M(Yaa _ _ _ D)W I eq_refl eq_refl B eq_refl At)as(second&Ptr&Base2&High&Align).
destruct(Yfgx s b ls rt(proj1 Ms)Enter)as(-> &K&Cap).
destruct(Y6v(set_locals ls(dec_clock s))fin second 20 24 4 rv Ms Ptr Base2 High Align ltac:(vm_compute;reflexivity)K Cap Run)as(-> &stop&New).
pose proof New as(End&Al&Size&_).
pose proof(YejR s YnM written 20 24 second State Base ltac:(lia)Ptr)as Within.
assert(Order:w2n written+88<=w2n second).
{ destruct Within as(h&ar&_&_&_&_&_&Bound);exact(Bound written 88(or_introl(conj eq_refl eq_refl))). }
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Old:YCT gate YnM written 20 24 second).
{ refine(YejS s gate _ _ _ _ 3 second Within Base ltac:(lia) (Ybc9 _(or_introl eq_refl))eq_refl Dom Byte _ _).
- intros h H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;exists stop;split;[exact End|split;[exact Al|lia]].
- intros cell _ Low;exact(Ybo2(set_locals ls(dec_clock s))fin second _ Ms Ptr High Run cell Low). }
exists second;split;[reflexivity|split;[exact Order|split;[exact(Yfh4 gate written second stop Base Order Old New)|]]].
unfold gate,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact Named|reflexivity].
Qed.
End QbJA.
Module QbJB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbJ4 QbIh QyN QbJ5 QbJ6 QQs Qbf Qae QnC QG QY QJ Qaq SiteTracker Qe0 QU QF4 QFr Qb1Z QQ QT Qac Qah.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QaA QbJ7 QbJA QKD QbJ9.
Definition YfiK {F}(en:state 64 F):=forall u tab value,lreach YcL en(Seq YfiB YfiC)u ->Ya u(strlit "written")tab ->eval u YfiA=Some value ->exists ptr,value=ValWord ptr/\sourceBase<=w2n ptr/\w2n ptr+27<=w2n tab.
Lemma YfiL {F}(s t:state 64 F)tab:mapped s ->Yfh1 s tab ->Ya s(strlit "written")tab -> (forall v,eval s YfiA=Some v ->exists ptr,v=ValWord ptr/\sourceBase<=w2n ptr/\w2n ptr+27<=w2n tab) ->evaluate(YfiB,s)=(None,t) ->Ya t(strlit "written")tab/\Yfh1 t tab.
Proof.
intros M State W Keys Opt;unfold YfiB in Opt;rewrite evaluate_eqn in Opt;cbn[evaluate_body]in Opt.
destruct(eval s recipient_guard)as[[[b]| |]|];try discriminate;destruct(negb _).
- destruct(QaA.YbP _ _ _ _ _ Opt Logic.I)as(vs&p&ls&rt&rv&mid&Args&_).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "written");YfiA;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local(strlit "written")))with(FLOOKUP(locals s)(strlit "written"))in Args;rewrite W in Args.
destruct(eval s YfiA)as[v|]eqn:R in Args;[|discriminate Args].
destruct(Keys v R)as(ptr& -> &Lo&Hi).
destruct(Yfh3 s t tab ptr _ M W R Lo Hi State Opt)as(Sv&_&Names&_).
split;[unfold Ya;rewrite Names;exact W|exact Sv].
- rewrite evaluate_eqn in Opt;injection Opt as<-;auto.
Qed.
Theorem YfiM input ctxt s0 k en site s xs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YcL en ->lreach YcL en site s ->YJ site(strlit "htab_set")xs ->Yfi5 site=false ->YfiF site=false ->YfiK en ->exists gate written second,lreach YcL en YkE gate/\lreach YkE gate site s/\ w2n written+88<=w2n second/\Yjf gate written second/\ Ya gate(strlit "written")written/\Ya gate(strlit "set_for")second.
Proof.
intros D start Root Lex Here Sender Recipient Keys.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
destruct(Yfi8 input ctxt s0 k en site s xs D Root Lex Here)as(gate&tab&stop&Base&Written&New&P&R).
pose proof(path_mapped _ _ _ _ Me(Y8 _ _ _ _ P))as Mg.
rewrite written_first_site in P,R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[At|(z&Run1&P2&R2)]];[notsite Here| |].
{ destruct(lreach_first _ _ _ _ At)as[(-> &_)|(? & ? &L&_)];[discriminate Sender|inversion L]. }
destruct(Yfgu _ _ _ _ _ Mg Written New Run1)as(_&Loc&Ptr&Owned&_).
pose proof New as(_&Al&Size&_).
pose proof(Yfh2 z tab stop Ptr Al(proj2 Size)Base Owned)as State.
pose proof(YI _ _ _ _ Run1 Mg)as Mz.
rewrite recipient_prefix_shape in P2,R2.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P2 R2)as[(-> &_)|(rd&rl&rr&rv&mid&Call&Read&_&P3&R3)];[notsite Here|].
set(cond:=set_var(strlit "vz")rv(set_locals(locals z)mid))in*.
destruct Call as(vs&Args&Look&_);rewrite(proj1 Mz)in Look.
pose proof(Yb3 2(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs rd rl rr Look(set_locals rl(dec_clock z))mid _(proj1 Mz)Read)as Data.
destruct(evaluate_invariants _ _ _ _ Read)as(Dom&_&Byte&_).
assert(Mem:memory cond=memory z)by exact(f_equal fst Data).
assert(Gl:globals cond=globals z)by exact(f_equal snd Data).
assert(Pc:Yn cond stop)by(unfold Yn;rewrite Gl;exact Ptr).
assert(Sc:Yfh1 cond tab).
{ apply(YfiD z cond tab State Base Dom Byte).
intros h H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
exists stop;split;[exact Pc|split;[exact Al|split;[lia|intros;now rewrite Mem]]]. }
assert(Wc:Ya cond(strlit "written")tab).
{ unfold cond,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;exact Written. }
destruct(tseq _ _ _ _ _ _ _ P3 R3)as[(-> &_)|[At|(u&Opt&P4&R4)]];[notsite Here| |].
{ unfold YfiB in At;destruct(tif _ _ _ _ _ _ _ _(lr0 _ _)At)as[(-> &_)|(w&_&_&In)];[notsite Here|].
destruct(negb(bool_decide(w=n2w 0)))in In;destruct(lreach_first _ _ _ _ In)as[(-> & ->)|(? & ? &L&_)];try solve[inversion L|discriminate Recipient|notsite Here]. }
pose proof(path_mapped _ _ _ _ Me(Y8 _ _ _ _ P3))as Mc.
destruct(YfiL cond u tab Mc Sc Wc(fun v E=>Keys cond tab v P3 Wc E)Opt)as(Wu&Su).
pose proof(reached_trans _ _ _ _ _ _ Root(Y8 _ _ _ _ P4))as Site.
rewrite second_binding_shape in P4,R4.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P4 R4)as[(-> &_)|(body&ls&rt&bound_value&fin&Enter&Run&_&P5&R5)];[notsite Here|].
destruct(YfiJ input ctxt s0 k u body ls rt bound_value fin tab D Site Su Base Wu Enter Run)as(second&Id&Order&Pair&First&Second).
eexists;exists tab,second;exact(conj P5(conj R5(conj Order(conj Pair(conj First Second))))).
Qed.
End QbJB.
Module QbJC.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qix Qae Qad QU QT QN QJ Qax.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbEz QcI QcK.
Local Opaque guestAst Yi.
Import lemmas.
Import SiteTracker Qkm QjJ QDq.
Import QbFD Q17 QyN.
Import QbFE.
Import QbFI QFt.
Import QiN QaZo QC5 QaE.
Local Opaque evaluate Yi guestAst.
Import QbFJ Ql3 Qaxt Qbg Qeu QaM QbX.
Definition YfiN del:=Dec(strlit "klen")One Yd38(YczB(YfWT del)).
Lemma YfiO {F}(en u:state 64 F)del hp log count tab x y addr de dv dst v:code en=Yi ->Yn en hp ->w2n hp<=w2n Yy ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord count) ->w2n count<YbQ ->w2n log+YP<=w2n addr ->Ya en(strlit "t")tab ->FLOOKUP(locals en)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]) ->lreach(YfiN del)en(Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->misses_words addr dst(flatten v).
Proof.
intros C Hp Hi J N Room Fit T Old L Dest Value.
apply Ymr in L;destruct L as[[Eq _]|(vv&Read&Sh&L)];[discriminate Eq|].
destruct(YeQn vv(eq_sym Sh))as[bytes ->].
set(e:=set_var(strlit "klen")(ValWord bytes)en)in*.
apply Yfy in L;destruct L as[[Eq _]|(pc&ls&rt&val&z&Entry&Alloc&Sh1&Got&L)];[discriminate Eq|].
destruct Entry as(vs&Av&Look&Tick).
assert(Klen:Ya e(strlit "klen")bytes)by apply YaS.
cbn[extra.OPT_MMAP eval]in Av;rewrite Klen in Av;injection Av as<-.
change(code e=Yi)in C;unfold lookup_code in Look;rewrite C,Yey in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(Yd8 st z bytes val C eq_refl Alloc)as(base&Ptr&Bound&Limit& -> &Mem&G)end.
change(Yn en base)in Ptr;unfold Yn in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as<-;specialize(Bound Hi).
set(a:=set_var(strlit "kc")(ValWord hp)(set_locals(locals e)z))in*.
apply YdW in L;destruct L as[[Eq _]|[L|(after&Copy&L)]];[discriminate Eq|sfree L|].
assert(K:Ya a(strlit "kc")hp)by apply YaS.
assert(B:Ya a(strlit "klen")bytes)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Klen).
assert(Ca:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)).
destruct(Qix.copy_call_range a after(Var Local(strlit "kc")) (Var Local(strlit "key")) (Var Local(strlit "klen"))hp(w2n bytes)Ca K ltac:(rewrite n2w_w2n;exact B)ltac:(change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt(Yac hp bytes));lia)Copy)as(Loc&_).
assert(Gl:globals after=globals a)by exact(globals_check_sound _ YC2 YczA eq_refl a after _ Ca Copy).
change(globals a=globals en|+(strlit "heap_ptr",ValWord(Yac hp bytes)))in G.
apply(YfWU after u del log count tab hp x y addr de dv dst v);try assumption.
- rewrite Gl,G,FLOOKUP_UPDATE;exact J.
- rewrite Gl,G,FLOOKUP_UPDATE;exact N.
- unfold Ya;rewrite Loc;unfold a,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T.
- unfold Ya;rewrite Loc;exact K.
- rewrite Loc;unfold a,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Old.
Qed.
End QbJC.
Module Qsi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QeA QT Qag Qav QaW Qlc QaE Qbd QQ Qf7 Qaf QJ QN QRz QG Qmo Qae Qad.
Open Scope N_scope.
Local Definition Y1B(p:prog 64):bool:=match p with|DecCall k _ f _ _=>bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get") |_=>false end.
Local Definition YfiP allowed:=filter(fun d=>cut_entry Yeg Y1B(fun f=>existsb(fun e=>bool_decide(f=fst e))allowed)d)allowed.
Local Fixpoint before_journal_functions fuel allowed:=match fuel with O=>allowed|S n=>before_journal_functions n(YfiP allowed)end.
Local Definition YfiQ:=Eval vm_compute in List.map fst(before_journal_functions 12(filter(fun d=>YP4(fst d))(functions guestAst))).
Local Definition YfiR f:=existsb(fun n=>bool_decide(f=n))YfiQ.
Local Example journal_entry_checks:forallb(YaD Y1B Qlc.writer_family)(functions guestAst)=true/\ forallb(YaD Y1B Ykd)(functions guestAst)=true/\ excludes_site Y1B Ykd YgO=true/\ forallb(cut_entry Yeg Y1B YfiR)(functions guestAst)=true/\ YfA Yeg Y1B YfiR QG.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example journal_bodies_marked:Y1B(Yh guestFn_jset)=true/\ Y1B(Yh guestFn_jdel)=true/\ YfA Yeg Y1B YfiR(Yh guestFn_jset)=false/\ YfA Yeg Y1B YfiR(Yh guestFn_jdel)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi guestAst.
Theorem YfiS {F}(start s:state 64 F)body:mapped start ->base_addr start=n2w sourceBase -> (body=Yh guestFn_jset \/body=Yh guestFn_jdel) ->reached QG.entry_call start body s ->exists hp log,Yn s hp/\w2n hp<=w2n Yy/\ w2n log+YP<=w2n Yy/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)).
Proof.
intros Map Base Kind At.
destruct journal_bodies_marked as(SetMarked&DeleteMarked&SetCut&DeleteCut).
destruct journal_entry_checks as(Writers&Init&First&Closed&Good).
assert(Mark:Y1B body=true)by(destruct Kind as[->| ->];assumption).
assert(Bad:YfA Yeg Y1B YfiR body=false)by(destruct Kind as[->| ->];assumption).
destruct(YdbN start s Y1B body Map Base Writers Init eq_refl eq_refl First Mark At)as(hp&Heap&_&Hi&_).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 Map)Good Bad At)as(q&st&Q&Prefix&Suffix).
pose proof(Yc7 Yeg _ _ _ _(proj1 Map)Prefix Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(Yyj start st Map Base Prefix)as(buf&log&stop& (_&J&Cap&_) &_&Bounds).
pose proof(YN _ _(proj1 Map)_ _ Prefix)as Code.
assert(Keep:forall key,Y90 key ->FLOOKUP(globals s)key=FLOOKUP(globals st)key).
{ intros key[Stable All];exact(proj2(Yaf _ _ All _ _ _ _ Code Stable Suffix)). }
destruct journal_globals_fixed as[J0 C0].
exists hp,log;rewrite(Keep _ J0),(Keep _ C0);repeat(first[assumption|split]);lia.
Qed.
End Qsi.
Module QbJD.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qae Qad QU QT QN QJ Qaf QG.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbEz QcI Qah QcK.
Local Opaque guestAst Yi.
Import lemmas.
Import SiteTracker Qkm QjJ QDq.
Import QbFD Q17 Qaw QyN QQ.
Import QbFE.
Import QbFI QFt.
Import Qx2 QiN QC5 QaE.
Local Opaque evaluate Yi guestAst.
Import Qaxt QaM Qbf QbX Qaxw.
Import QbJC Qsi.
Definition YN0(del:bool):=Yh(if del then guestFn_jdel else guestFn_jset).
Definition YfiT(del:bool):=if del then YeKL else journal_guard.
Definition YfiU del:=Seq(YfiT del)(YfiN del).
Definition YfiV(del:bool):=if del then Seq Y7q(YfiU true)else YfiU false.
Lemma YfiW {F}(en u:state 64 F)del hp log tab x y addr de dv dst v:code en=Yi ->Yn en hp ->w2n hp<=w2n Yy ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->w2n log+YP<=w2n addr ->Ya en(strlit "t")tab ->FLOOKUP(locals en)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]) ->lreach(YfiU del)en(Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->misses_words addr dst(flatten v).
Proof.
intros C Hp Hi J Cap Fit T Old L Dest Value.
apply YdW in L;destruct L as[[Eq _]|[L|(after&Guard&L)]];[discriminate Eq|destruct del;sfree L|].
assert(Gr:after=en/\exists n,FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord n) /\w2n n<YbQ).
{ destruct del;[exact(YeKM _ _ _ C Cap Guard)|exact(Yd34 _ _ _ C Cap Guard)]. }
destruct Gr as(-> &n&N&Room).
exact(YfiO en u del hp log n tab x y addr de dv dst v C Hp Hi J N Room Fit T Old L Dest Value).
Qed.
Lemma YfiX {F}(s t:state 64 F):evaluate(Y7q,s)=(None,t) ->t=s.
Proof.
intros G;rewrite evaluate_eqn in G;cbn[Y7q evaluate_body]in G;destruct(eval s YeKN)as[[[test]| |]|]in G;try discriminate G;destruct(negb _)in G; [rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G;discriminate G|rewrite evaluate_eqn in G;now injection G].
Qed.
Theorem YfiY input ctxt s0 k del en u tab addr de dv dst v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(YN0 del)en ->Ya en(strlit "t")tab ->scratchStart<=w2n addr ->lreach(YN0 del)en(Store de dv)u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->misses_words addr dst(flatten v).
Proof.
intros D start Origin T High L Dest Value.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(YN _ _(proj1 M)_ _ Origin)as C.
destruct(YfiS start en(YN0 del)M(Yaa _ _ _ D)ltac:(destruct del;[right|left];reflexivity)Origin)as(hp&log&Hp&Hi&Log&J&Cap).
assert(Form:YN0 del=DecCall(strlit "old")(Comb[One;One])(strlit "htab_get") [Var Local(strlit "t");Var Local(strlit "key")](YfiV del))by(destruct del;reflexivity).
rewrite Form in L;apply Yfy in L;destruct L as[[Eq _]|(pc&ls&rt&val&z&Entry&Get&Sh&Got&L)];[discriminate Eq|].
destruct(YIa val Sh)as(x&y& ->).
destruct Entry as(vs&Av&Look&Tick);rewrite C in Look.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(Yb3 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls rt Look st z _ C Get)as Data end.
injection Data as Mem Gl;change(globals z=globals en)in Gl.
set(a:=set_var(strlit "old")(panSem.RStruct[ValWord x;ValWord y])(set_locals(locals en)z))in*.
assert(Lex:lreach(YfiU del)a(Store de dv)u).
{ destruct del;[|exact L]. unfold YfiV in L;apply YdW in L.
destruct L as[[Eq _]|[L|(st&Skip&L)]];[discriminate Eq|sfree L|rewrite(YfiX _ _ Skip)in L;exact L]. }
apply(YfiW a u del hp log tab x y addr de dv dst v);try assumption.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Get)C).
- unfold Yn;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord hp));rewrite Gl;exact Hp.
- change(FLOOKUP(globals z)(strlit "journal")=Some(ValWord log));rewrite Gl;exact J.
- change(FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbQ)));rewrite Gl;exact Cap.
- change(w2n log+YP<=scratchStart)in Log;lia.
- unfold a;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QbJD.
Module QbJE.
Import alist.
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
Import Qaa QT QN Qbg QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qab QaM QaX Qvz QaE QaQ Qaa.
Import QEi QbFJ QLK Qx2 QiN SiteTracker QjJ QeS Qe0 Qaq.
  Lemma YfiZ {F}(s u:state 64 F)fields tail slot site f args: (forall off e,List.In(off,e)fields ->off+8<=32) ->w2n slot+32<=dimword 64 ->Ya s(strlit "r")slot -> (forall(v:state 64 F)off e,locals v=locals s ->List.In(off,e)fields ->exists w,eval v e=Some(Val w)) ->lreach(Yd2y fields tail)s site u ->YJ site f args ->exists z,lreach tail z site u/\locals z=locals s/\globals z=globals s/\ memaddrs z=memaddrs s/\be z=be s/\Ywz(Yd30 slot)(memory s)(memory z).
Proof.
revert s;induction fields as[|[off e]fs IH];intros s Sizes Bound R Types Path Here.
- exists s;repeat split;try assumption;try reflexivity.
- cbn[Yd2y fold_right]in Path.
apply YdW in Path;destruct Path as[[->_]|[L|(v&Write&Tail)]];[contradiction| |].
{ pose proof(Ygi _ _ _ _ _ _ L Here)as Bad;contradiction. }
destruct(Types s off e eq_refl(or_introl eq_refl))as(w&Scalar).
pose proof(Yd31 s slot off R)as Addr.
pose proof(Ybmi _ _ _ _ _ _ Addr Scalar Write)as(_&_&Away).
assert(Same:locals v=locals s/\globals v=globals s).
{ rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write;rewrite Addr,Scalar in Write;cbn[ValWord flatten mem_stores]in Write;unfold mem_store in Write;destruct(classical_dec _)in Write;[injection Write as<-;auto|discriminate Write]. }
destruct Same as(L&G);destruct(evaluate_invariants _ _ _ _ Write)as(D&_&B&_).
destruct(IH v(fun k x H=>Sizes k x(or_intror H))Bound ltac:(unfold Ya;rewrite L;exact R) (fun z k x Lv H=>Types z k x(eq_trans Lv L)(or_intror H))Tail Here)as(z&At&Lz&Gz&Dz&Bz&Wz).
exists z;split;[exact At|split;[congruence|split;[congruence|split;[congruence|split;[congruence|]]]]].
intros a Out;rewrite(Wz a Out);apply Away;intros ->;apply Out;unfold Yd30;specialize(Sizes off e(or_introl eq_refl));rewrite Yq by lia;lia.
Qed.
Import Qx4.
Definition publication(del:bool):=if del then YOb else YH1.
Definition Yfia(del:bool):=if del then strlit "htab_del" else strlit "htab_set".
Definition Yfib(del:bool):list(exp 64):= [Var Local(strlit "t");Var Local(strlit "key")]++(if del then[]else[Var Local(strlit "value")]).
Lemma Yfic {F}(s u:state 64 F)del site f args:lreach(publication del)s site u ->YJ site f args ->f=Yfia del/\args=Yfib del/\memory u=memory s/\locals u=locals s/\ FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr").
Proof.
intros Path Here.
change(lreach(Seq(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])) (Seq(Call(Some(None,None))(Yfia del)(Yfib del))(panLang.Return(Const(n2w 0)))))s site u)in Path|| (destruct del;cbn[publication YOb YH1]in Path).
all:apply YdW in Path;destruct Path as[[->_]|[L|(v&Step&Path)]];try contradiction;try solve[pose proof(Ygi _ _ _ _ _ _ L Here)as Bad;contradiction].
all:destruct(YcMU _ _ _ _ Step)as(val&_& ->);apply YdW in Path;destruct Path as[[->_]|[L|(v&_&L)]];try contradiction;try solve[pose proof(Ygi _ _ _ _ _ _ L Here)as Bad;contradiction].
all:destruct(lreach_first _ _ _ _ L)as[(-> & ->)|(? & ? &Edge&_)];[|inversion Edge];destruct Here as[<- <-];cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;repeat split;reflexivity.
Qed.
Lemma Yfid {F}(s u:state 64 F)del log n tab key x y site f args:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbQ ->w2n log+YP<=dimword 64 ->Ya s(strlit "t")tab ->Ya s(strlit "kc")key ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]) ->lreach(YfWT del)s site u ->YJ site f args ->f=Yfia del/\args=Yfib del/\Ya u(strlit "t")tab/\ FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") /\ Ywz(fun a=>w2n log<=w2n a<w2n log+YP)(memory s)(memory u).
Proof.
intros J N Room Fit T K O Path Here.
destruct(YzS log n Room Fit)as(Pos&End).
set(slot:=YhU log n)in*.
set(fields:=if del then Ye2w else Yd2z).
assert(Form:YfWT del=Dec(strlit "r")One Yd33(Yd2y fields(publication del)))by(destruct del;reflexivity).
rewrite Form in Path;apply Ymr in Path;destruct Path as[[->_]|(v&Read&_&Path)];[contradiction|].
rewrite(Yd35 s log n J N)in Read;injection Read as<-.
set(en:=set_var(strlit "r")(ValWord slot)s)in*.
assert(Sizes:forall off e,List.In(off,e)fields ->off+8<=32)by(unfold fields;destruct del;intros off e[Q|[Q|[Q|[Q|[]]]]];injection Q as<- <-;lia).
assert(Types:forall(z:state 64 F)off e,locals z=locals en ->List.In(off,e)fields ->exists w,eval z e=Some(Val w)).
{ unfold fields;destruct del;intros z i e L[[= <- <-]|[[= <- <-]|[[= <- <-]|[[= <- <-]|[]]]]];cbn[eval];rewrite ?L;unfold en;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;first[eexists;exact T|eexists;exact K|rewrite O;eexists;reflexivity|eexists;reflexivity]. }
destruct(YfiZ en u fields(publication del)slot site f args Sizes ltac:(lia)ltac:(apply YaS)Types Path Here)as(z&At&L&G&_&_&W).
destruct(Yfic z u del site f args At Here)as(-> & -> &Mem&Loc&Hp).
split;[reflexivity|split;[reflexivity|split;[|split]]].
- unfold Ya;rewrite Loc,L;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
- rewrite Hp,G;reflexivity.
- intros a Out;rewrite Mem;apply(W a);unfold Yd30;lia.
Qed.
End QbJE.
Module QbJF.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qix Qae Qad QU QT QN QJ Qaq Qax.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbEz QcK.
Local Opaque guestAst Yi.
Import lemmas.
Import QbF8 SiteTracker Qca Qkm QjJ QDq.
Import QbFD Q17 QyN.
Import QbFE.
Import QbFI QeS QFt.
Import Qx2 QiN QaZo QC5 QaE.
Local Opaque evaluate Yi guestAst.
Import Ql3 Qaxt Qbg Qeu QaM Qbf QbX Qaxw QbJE QbJC QbJD QeS Qe0.
Definition Yfie {F}(en u:state 64 F)hp log tab del f args:=f=Yfia del/\args=Yfib del/\Ya u(strlit "t")tab/\ exists next,Yn u next/\w2n hp<=w2n next<=w2n Yy/\YUo en u hp next log.
Lemma Yfif {F}(en u:state 64 F)del hp log count tab x y site f args:code en=Yi ->Yn en hp ->w2n hp<=w2n Yy ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_n")=Some(ValWord count) ->w2n count<YbQ ->w2n log+YP<=dimword 64 ->Ya en(strlit "t")tab ->FLOOKUP(locals en)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]) ->lreach(YfiN del)en site u ->YJ site f args ->(f=strlit "htab_set" \/f=strlit "htab_del") ->Yfie en u hp log tab del f args.
Proof.
intros C Hp Hi J N Room Fit T Old L Here Kind.
apply Ymr in L;destruct L as[[->_]|(vv&Read&Sh&L)];[contradiction|].
destruct(YeQn vv(eq_sym Sh))as[bytes ->].
set(e:=set_var(strlit "klen")(ValWord bytes)en)in*.
apply Yfy in L;destruct L as[[->_]|(pc&ls&rt&val&z&Entry&Alloc&Sh1&Got&L)];[destruct Here as[<- _];destruct Kind as[Bad|Bad];discriminate Bad|].
destruct Entry as(vs&Av&Look&Tick).
assert(Klen:Ya e(strlit "klen")bytes)by apply YaS.
cbn[extra.OPT_MMAP eval]in Av;rewrite Klen in Av;injection Av as<-.
change(code e=Yi)in C;unfold lookup_code in Look;rewrite C,Yey in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(Yd8 st z bytes val C eq_refl Alloc)as(base&Ptr&Bound&Limit& -> &Mem&G)end.
change(Yn en base)in Ptr;unfold Yn in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as<-;specialize(Bound Hi).
set(a:=set_var(strlit "kc")(ValWord hp)(set_locals(locals e)z))in*.
apply YdW in L;destruct L as[[->_]|[L|(after&Copy&L)]];[contradiction| |].
{ pose proof(Ygi _ _ _ _ _ _ L Here)as Inv;destruct Kind as[->| ->];cbv in Inv;contradiction. }
assert(K:Ya a(strlit "kc")hp)by apply YaS.
assert(B:Ya a(strlit "klen")bytes)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Klen).
assert(Ca:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)).
destruct(Qix.copy_call_range a after(Var Local(strlit "kc")) (Var Local(strlit "key")) (Var Local(strlit "klen"))hp(w2n bytes)Ca K ltac:(rewrite n2w_w2n;exact B)ltac:(change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt(Yac hp bytes));lia)Copy)as(Loc&CopyFrame).
assert(Gl:globals after=globals a)by exact(globals_check_sound _ YC2 YczA eq_refl a after _ Ca Copy).
change(globals a=globals en|+(strlit "heap_ptr",ValWord(Yac hp bytes)))in G.
assert(Ja:FLOOKUP(globals after)(strlit "journal")=Some(ValWord log))by(rewrite Gl,G,FLOOKUP_UPDATE;exact J).
assert(Na:FLOOKUP(globals after)(strlit "journal_n")=Some(ValWord count))by(rewrite Gl,G,FLOOKUP_UPDATE;exact N).
assert(Ta:Ya after(strlit "t")tab)by(unfold Ya;rewrite Loc;unfold a,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ka:Ya after(strlit "kc")hp)by(unfold Ya;rewrite Loc;exact K).
assert(Oa:FLOOKUP(locals after)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(rewrite Loc;unfold a,e;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Old).
destruct(Yfid after u del log count tab hp x y site f args Ja Na Room Fit Ta Ka Oa L Here)as(-> & -> &Tu&Hu&W).
split;[reflexivity|split;[reflexivity|split;[exact Tu|]]].
exists(Yac hp bytes);split;[unfold Yn;rewrite Hu,Gl,G,FLOOKUP_UPDATE;reflexivity|split;[lia|]].
intros addr Outside Away;rewrite(W addr Away);rewrite(CopyFrame addr)by(destruct Outside;[left|right];lia).
change(memory z addr=memory en addr);now rewrite Mem.
Qed.
Import Qb1Z Qav.
Definition Yfig(p:prog 64):=match p with|Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_set" \/f=strlit "htab_del")|_=>false end.
Definition Yfih:=Eval vm_compute in fwd_iter 24(callees(YN0 false)++callees(YN0 true)).
Definition Yfii f:=existsb(fun k=>bool_decide(f=k))Yfih.
Example journal_child_checks:forallb(YaD Yfig Yfii)(functions guestAst)=true/\ forall del,forallb Yfii(callees(YN0 del))=true.
Proof. split;[vm_compute;reflexivity|destruct del;vm_compute;reflexivity]. Qed.
Theorem Yfij {F}(en u:state 64 F)del hp log tab site f args:code en=Yi ->Yn en hp ->w2n hp<=w2n Yy ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->w2n log+YP<=dimword 64 ->Ya en(strlit "t")tab ->reached(YN0 del)en site u ->YJ site f args ->(f=strlit "htab_set" \/f=strlit "htab_del") ->Yfie en u hp log tab del f args.
Proof.
intros C Hp Hi J Cap Fit T Visit Here Kind.
destruct(YfVk _ _ _ _ Visit)as[L|(p&st&g&xs&body&ls&rt&Lex&Call&Entry&Path)].
2:{ destruct journal_child_checks as(Closed&Children).
pose proof((proj1(forallb_forall _ _))(Children del)_(YK4 _ _ _ _(lreach_sub _ _ _ _ Lex)Call))as Child.
pose proof(Ydb _ _ _ _ C Lex)as Cs.
pose proof(YaR Yfig Yfii Closed body(set_locals ls(dec_clock st))_ _ Cs(YeI Yfig Yfii Closed _ _ _ _ _ _ Cs Entry Child)Path)as Off.
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];change(bool_decide(f=strlit "htab_set" \/f=strlit "htab_del")=false)in Off;assert(On:bool_decide(f=strlit "htab_set" \/f=strlit "htab_del")=true)by(apply bool_decide_spec;exact Kind);congruence. }
assert(Form:YN0 del=DecCall(strlit "old")(Comb[One;One])(strlit "htab_get") [Var Local(strlit "t");Var Local(strlit "key")](YfiV del))by(destruct del;reflexivity).
rewrite Form in L;apply Yfy in L;destruct L as[[->_]|(pc&ls&rt&val&z&Entry&Get&Sh&Got&L)]; [destruct Here as[<- _];destruct Kind as[Bad|Bad];discriminate Bad|].
destruct(YIa val Sh)as(x&y& ->).
destruct Entry as(vs&Av&Look&Tick);rewrite C in Look.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(Yb3 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls rt Look st z _ C Get)as Data end.
injection Data as Mem Gl;change(globals z=globals en)in Gl.
set(a:=set_var(strlit "old")(panSem.RStruct[ValWord x;ValWord y])(set_locals(locals en)z))in*.
assert(Guard:lreach(YfiU del)a site u).
{ destruct del;[|exact L]. unfold YfiV in L;apply YdW in L.
destruct L as[[->_]|[L|(st&Skip&L)]];[contradiction| |rewrite(YfiX _ _ Skip)in L;exact L].
pose proof(Ygi _ _ _ _ _ _ L Here)as Bad;destruct Kind as[->| ->];cbv in Bad;contradiction. }
apply YdW in Guard;destruct Guard as[[->_]|[Cut|(st&Check&Cut)]];[contradiction| |].
{ pose proof(Ygi _ _ _ _ _ _ Cut Here)as Bad;destruct Kind as[->| ->];destruct del;cbv in Bad;contradiction. }
assert(Ca:code a=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Get)C).
assert(CapA:FLOOKUP(globals a)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(unfold a;cbn[set_var set_locals globals];rewrite Gl;exact Cap).
assert(Gr:st=a/\exists n,FLOOKUP(globals a)(strlit "journal_n")=Some(ValWord n) /\w2n n<YbQ).
{ destruct del;[exact(YeKM _ _ _ Ca CapA Check)|exact(Yd34 _ _ _ Ca CapA Check)]. }
destruct Gr as(-> &n&N&Room).
assert(Ha:Yn a hp)by(unfold Yn;unfold a;cbn[set_var set_locals globals];rewrite Gl;exact Hp).
assert(Ja:FLOOKUP(globals a)(strlit "journal")=Some(ValWord log))by(unfold a;cbn[set_var set_locals globals];rewrite Gl;exact J).
assert(Ta:Ya a(strlit "t")tab)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
destruct(Yfif a u del hp log n tab x y site f args Ca Ha Hi Ja N Room Fit Ta ltac:(unfold a;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity)Cut Here Kind)as(-> & -> &Tu&next&Ptr&Bound&Frame).
split;[reflexivity|split;[reflexivity|split;[exact Tu|]]];exists next;split;[exact Ptr|split;[exact Bound|]].
intros addr Outside Away;rewrite(Frame addr Outside Away);change(memory z addr=memory en addr);now rewrite Mem.
Qed.
End QbJF.
Module QbJG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ QG Qlc Qad Qak QcI.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import SiteTracker.
Import extra.
Local Opaque guestAst.
Import alist.
Import Qca QcI QbFE.
Import QPh QC5 QAS QnC Qk2 Qzu Qa9 Qat Q1q QbFD QbF8 QaCr.
Example delete_calls_read:forall p,forallb(fun f=>checked_writer_sites(fun _=>false)(fun _ _=>true)12 p f) (callees(Yh guestFn_htab_del))=true.
Proof. intro p;vm_compute;reflexivity. Qed.
Theorem Yfik {F}(s:state 64 F)args b ls rt addr r:code s=Yi ->QJ.entry_call s(strlit "htab_del")args b ls rt ->YeVS(set_locals ls(dec_clock s))r ->scratchStart<=w2n addr ->YfJ b(set_locals ls(dec_clock s))addr.
Proof.
intros C Enter Ready High.
pose proof Enter as(vs&Av&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _ C YeVU Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
pose proof Ready as(_&T&h&_&_&_&Contents).
destruct Contents as(_&_&_&_&_&pos&next&live&slots&Lay&_).
destruct Lay as((Head&Nodes&Ord) &_).
pose proof(Qzu.entry_sok s _ args _ ls rt C Enter)as Shapes.
apply Ybf5;intros q u Visit.
destruct(YfVk _ _ _ _ Visit)as[L|(p&st&f&xs&body&loc&sh&Lex&Here&Entry&Path)].
- destruct q;try exact Logic.I.
+intros dst v Dest Value.
match type of L with lreach _ _(Store ?de ?dv)_=>destruct(hdr_de de)eqn:Hdr end.
*refine(YeUD s u(strlit "htab_del")args _ ls rt(Yo r)addr _ _ dst v ltac:(right;left;reflexivity)C Enter T _ _ L Hdr Dest Value).
-- right;change(w2n Yy)with scratchStart in Ord;lia.
-- pose proof(w2n_lt Yy);lia.
*destruct(YeVT en u r _ _ dst Ready L Hdr Dest)as(Ar&Range).
apply YeUB;[exact(YeUP(fun d=>negb(hdr_de d))_ _ _ _ _ u v del_shape Shapes L ltac:(cbv beta;rewrite Hdr;reflexivity)Value)|].
apply(YeVN(Yo r)_ _ _ addr dst Ar);[unfold YeV9;change(w2n Yy)with scratchStart in Ord;split;right;lia|exact Range].
+assert(No:forallb(fun p=>match p with StoreByte _ _=>false|_=>true end)(subs(Yh guestFn_htab_del))=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))No _(lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
- pose proof((proj1(forallb_forall _ _))(delete_calls_read p)f(YK4 _ _ _ _(lreach_sub _ _ _ _ Lex)Here))as Read.
pose proof(YfW6(fun _=>false)(fun _ _=>true) (Yh guestFn_htab_del)en addr C ltac:(intros;discriminate)12 p st f xs body loc sh(Y8 _ _ _ _ Lex)Here Read Entry)as S.
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
End QbJG.
Module QbJH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ QG Qlc Qad Qaq Qak QcI.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import SiteTracker.
Import extra.
Local Opaque guestAst.
Import alist.
Import Qca QcI QbFE.
Import QPh QC5 QAS QnC Qk2 Qzu Qa9 Qat Q1q QbFD QbF8 QaCr QbJ2.
Definition Yfil f:=bool_decide(f=strlit "htab_new_leaf" \/f=strlit "htab_new_internal").
Definition Yfim {F}(en:state 64 F)addr:=forall p st f xs b loc sh,lreach(Yh guestFn_htab_set)en p st ->YJ p f xs ->Yfil f=true ->QJ.entry_call st f xs b loc sh ->YfJ b(set_locals loc(dec_clock st))addr.
Example insert_calls_read:forall p,forallb(fun f=>Yfil f||checked_writer_sites(fun _=>false)(fun _ _=>true)12 p f) (callees(Yh guestFn_htab_set))=true.
Proof. intro p;vm_compute;reflexivity. Qed.
Theorem Yfin {F}(s:state 64 F)args b ls rt addr hp r:code s=Yi ->QJ.entry_call s(strlit "htab_set")args b ls rt ->YGP(set_locals ls(dec_clock s))hp r ->scratchStart<=w2n addr ->Yfim(set_locals ls(dec_clock s))addr ->YfJ b(set_locals ls(dec_clock s))addr.
Proof.
intros C Enter Ready High Alloc.
pose proof Enter as(vs&Av&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _ C Yfhs Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
pose proof Ready as(_&T&_&_&_&_&_&Contents).
destruct Contents as(_&_&_&_&_&pos&next&live&slots&Lay&_).
destruct Lay as((Head&Nodes&Ord) &_).
pose proof(Qzu.entry_sok s _ args _ ls rt C Enter)as Shapes.
apply Ybf5;intros q u Visit.
destruct(YfVk _ _ _ _ Visit)as[L|(p&st&f&xs&body&loc&sh&Lex&Here&Entry&Path)].
- destruct q;try exact Logic.I.
+intros dst v Dest Value.
match type of L with lreach _ _(Store ?de ?dv)_=>destruct(hdr_de de)eqn:Hdr end.
*refine(YeUD s u(strlit "htab_set")args _ ls rt(Yo r)addr _ _ dst v ltac:(left;reflexivity)C Enter T _ _ L Hdr Dest Value).
-- right;change(w2n Yy)with scratchStart in Ord;lia.
-- pose proof(w2n_lt Yy);lia.
*apply YeUB;[exact(YeUP(fun d=>negb(hdr_de d))_ _ _ _ _ u v set_shape Shapes L ltac:(cbv beta;rewrite Hdr;reflexivity)Value)|].
refine(set_sites en u hp r addr _ _ dst Ready Shapes(or_intror High)_ L Hdr Dest).
unfold YeV9;change(w2n Yy)with scratchStart in Ord;split;right;lia.
+assert(No:forallb(fun p=>match p with StoreByte _ _=>false|_=>true end)(subs(Yh guestFn_htab_set))=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))No _(lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
- pose proof((proj1(forallb_forall _ _))(insert_calls_read p)f(YK4 _ _ _ _(lreach_sub _ _ _ _ Lex)Here))as Read.
apply Bool.orb_true_iff in Read;destruct Read as[Writer|Read].
{ pose proof(Alloc _ _ _ _ _ _ _ Lex Here Writer Entry)as S.
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)]. }
pose proof(YfW6(fun _=>false)(fun _ _=>true) (Yh guestFn_htab_set)en addr C ltac:(intros;discriminate)12 p st f xs body loc sh(Y8 _ _ _ _ Lex)Here Read Entry)as S.
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
End QbJH.
Module QbJI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRz QN QT QJ Qaf Qaq QY Qad QcI QG QAS QbF8 QaCr SiteTracker Qak QbFF Q1q QbFG Qae Qca QU QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yfio(q:prog 64):bool:=match q with|Store de _=>hdr_de de|StoreByte _ _=>false|_=>true end.
Lemma Yfip {F}(s:state 64 F)f args b ls rt tab addr:In f hfams ->code s=Yi ->QJ.entry_call s f args b ls rt ->Ya(set_locals ls(dec_clock s))(strlit "t")tab ->w2n tab+88<=scratchStart ->scratchStart<=w2n addr ->forallb Yfio(subs b)=true -> (forall p st g xs body loc sh,lreach b(set_locals ls(dec_clock s))p st ->YJ p g xs ->QJ.entry_call st g xs body loc sh ->YfJ body(set_locals loc(dec_clock st))addr) ->YfJ b(set_locals ls(dec_clock s))addr.
Proof.
intros Family C Enter T Fit High Check Calls.
apply Ybf5;intros q u Visit.
destruct(YfVk _ _ _ _ Visit)as[L|(p&st&g&xs&body&loc&sh&Lex&Here&Entry&Path)].
- pose proof((proj1(forallb_forall _ _))Check _(lreach_sub _ _ _ _ L))as Site.
destruct q;try exact Logic.I;[|discriminate Site].
intros dst v Dest Value;refine(YeUD s u f args b ls rt tab addr _ _ dst v Family C Enter T _ _ L Site Dest Value).
+right;lia.
+change scratchStart with(w2n Yy)in Fit;pose proof(w2n_lt Yy);lia.
- pose proof(Calls _ _ _ _ _ _ _ Lex Here Entry)as S.
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
Local Abbreviation YbV2:=(Yh guestFn_htab_grow).
Example grow_writer_checks:forallb Yfio(subs YbV2)=true/\ forall p,forallb(fun f=>bool_decide(f=strlit "memcpy") ||checked_writer_sites(fun _=>false)(fun _ _=>true)10 p f) (callees YbV2)=true.
Proof. split;[reflexivity|intro p;vm_compute;reflexivity]. Qed.
Theorem Yfiq input ctxt s0 k s args b ls rt(tab keys nodes order:word 64)cap stride addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in QJ.entry_call s(strlit "htab_grow")args b ls rt ->let en:=set_locals ls(dec_clock s)in reached QG.entry_call start b en ->Ya en(strlit "t")tab ->Yl en tab 80=panSem.Word(n2w cap) ->Yl en tab 8=panSem.Word(n2w stride) ->Ynf tab nodes order cap ->w2n keys+(cap+1)*stride<=w2n nodes ->scratchStart<=w2n addr ->YfJ b en addr.
Proof.
intros D start Enter en At T Cap Stride(Head&Nodes&Ord)Keys High.
assert(C:code s=Yi)by exact(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ en At).
assert(Fn:FLOOKUP Yi(strlit "htab_grow")=Some([(strlit "t",One)],(YbV2,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Av&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
change(w2n Yy)with scratchStart in Ord.
apply(Yfip s(strlit "htab_grow")args _ ls rt tab addr ltac:(cbn;tauto)C Enter T ltac:(lia)High(proj1 grow_writer_checks)).
intros p st g xs body loc sh Lex Here Entry.
pose proof((proj1(forallb_forall _ _))(proj2 grow_writer_checks p)g(YK4 _ _ _ _(lreach_sub _ _ _ _ Lex)Here))as Mark.
apply Bool.orb_true_iff in Mark;destruct Mark as[Copy|Read].
- apply bool_decide_spec in Copy;subst g.
apply(YfWE st xs body loc sh addr(Ydb _ en _ st C Lex)Entry);[|exact High].
refine(YfWM en st p xs tab cap stride C T Cap Stride _ _ Lex Here).
+intros w[->|[->| ->]];lia.
+intros nm shape a tail u Alloc.
destruct(YdbO input ctxt s0 k nm shape a tail u D(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _ Alloc)))as(hp&Ptr&_&Bound&_).
exists hp;auto.
- exact(YfW6(fun _=>false)(fun _ _=>true)YbV2 en addr C ltac:(intros;discriminate)10 p st g xs body loc sh(Y8 _ _ _ _ Lex)Here Read Entry).
Qed.
End QbJI.
Module QbJJ.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QeS QT QU Qtu QsI Qaq QJ Qe0 SiteTracker QN.
Import Parameters.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation node_body:=(Yh guestFn_htab_new_node).
Local Abbreviation YbV2:=(Yh guestFn_htab_grow).
Lemma Yfir {F}(en caller:state 64 F)tab:Ya en(strlit "t")tab ->lreach node_body en Yub caller ->Ya caller(strlit "t")tab/\memory caller=memory en.
Proof.
intros T At;rewrite YabY in At.
pose proof(YjI(strlit "t")node_body en Yub caller eq_refl ltac:(now rewrite YabY))as Same.
split;[unfold Ya;now rewrite Same|].
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(Bad&_)|(v&_&Route)];[discriminate Bad|].
destruct(lreach_seq _ _ _ _ _ Route)as[(Bad&_)|[Left|(m&Test&Next)]];[discriminate Bad| |].
{ pose proof(Ygi _ _ _ _ _ _ Left(conj eq_refl eq_refl:YJ Yub(strlit "htab_grow")_))as I.
vm_compute in I;exact(False_ind _ I). }
destruct(YdOK _ _ _ _ Test)as(w&_& [(_&Free)|(_& ->)]);[exfalso;eapply Yabb;exact Free|].
unfold YabX in Next;destruct(lreach_dec _ _ _ _ _ _ _ Next)as[(Bad&_)|(u&_&Route2)];[discriminate Bad|].
destruct(lreach_seq _ _ _ _ _ Route2)as[(Bad&_)|[Left|(z&_&Rest)]];[discriminate Bad| |].
2:{ pose proof(Ygi _ _ _ _ _ _ Rest(conj eq_refl eq_refl:YJ Yub(strlit "htab_grow")_))as I.
vm_compute in I;exact(False_ind _ I). }
destruct(YdNE _ _ _ _ _ _ Left)as[(Bad&_)|(flag&_&Branch)];[discriminate Bad|].
destruct(negb _)in Branch.
- apply YGb in Branch;destruct Branch as(_& ->);reflexivity.
- pose proof(Ygi _ _ _ _ _ _ Branch(conj eq_refl eq_refl:YJ Yub(strlit "htab_grow")_))as I.
vm_compute in I;exact(False_ind _ I).
Qed.
End QbJJ.
Module QbJK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QN QT QJ Qaq QY Qad QcI QAS SiteTracker Qak Qca QU QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbJI QC9 QbJJ Qtu QPh Qe0.
Local Abbreviation node_body:=(Yh guestFn_htab_new_node).
Definition Yfis(p:prog 64):=match p with Call _ _ _|DecCall _ _ _ _ _=>true|_=>false end.
Lemma Yfit p f xs:In p(subs node_body) ->YJ p f xs ->p=Yub/\f=strlit "htab_grow" /\xs=[Var Local(strlit "t")].
Proof.
intros Site Here;assert(H:Yfis p=true)by(destruct p;cbn[YJ]in Here;try contradiction;reflexivity).
assert(I:In p(filter Yfis(subs node_body)))by(apply filter_In;auto).
change(In p[Yub])in I;destruct I as[<-|[]];cbn[YJ]in Here;destruct Here as[<- <-];auto.
Qed.
Theorem Yfiu input ctxt s0 k s args b ls rt tab keys nodes order pos size stride cap free next heap addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in QJ.entry_call s(strlit "htab_new_node")args b ls rt ->let en:=set_locals ls(dec_clock s)in reached QG.entry_call start b en ->YeUN en tab keys nodes order pos size stride cap free next heap ->scratchStart<=w2n addr ->YfJ b en addr.
Proof.
intros D start Enter en At Ready High.
pose proof Ready as(C&T& ((Head&NR&Ord) &_&Keys&_) &Header&_).
pose proof Enter as(vs&Av&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _ C YeUU Look)as ->.
change(w2n Yy)with scratchStart in Ord.
apply(Yfip s(strlit "htab_new_node")args _ ls rt tab addr ltac:(cbn;tauto)C Enter T ltac:(lia)High eq_refl).
intros p st g xs body loc sh Lex Here Entry.
destruct(Yfit p g xs(lreach_sub _ _ _ _ Lex)Here)as(-> & -> & ->).
destruct(Yfir en st tab T Lex)as(Tst&Same).
pose proof(Ydb _ en _ st C Lex)as Cst.
pose proof(YeUH st(strlit "htab_grow")(strlit "t")[]body loc sh ltac:(cbn;tauto)Cst Entry)as Arg.
assert(Inside:reached QG.entry_call start body(set_locals loc(dec_clock st)))by exact(YVo _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _ Lex))Here Entry _ _(reached_root _ _)).
apply(Yfiq input ctxt s0 k st _ body loc sh tab keys nodes order cap stride addr D Entry Inside).
- unfold Ya in*;now rewrite Arg.
- change(Yl st tab 80=panSem.Word(n2w cap));unfold Yl;rewrite Same;exact(proj2(Header 80 _(or_intror(or_intror(or_introl eq_refl))))).
- change(Yl st tab 8=panSem.Word(n2w stride));unfold Yl;rewrite Same;exact(proj2(Header 8 _(or_intror(or_intror(or_intror eq_refl))))).
- exact(conj Head(conj NR Ord)).
- exact Keys.
- exact High.
Qed.
End QbJK.
Module QbJL.
Import QF4.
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
Import QT QU QN Qjj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QiF Qaa Qad QN QT Qa7 Qap Qbe QgI QdH QtZ Qix Qt2 Qbg.
Import Parameters.
Import Qaq QJ SiteTracker QbEu Q4r Qe0 QeS QpM Qjy.
  Theorem Yfiv {F}(s u:state 64 F)q f args tab size stride pos:Ya s(strlit "t")tab -> (forall b ls rt id z,QJ.entry_call s(strlit "htab_new_node")[Var Local(strlit "t")]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return id),z) ->exists actual ks ns ord capacity,id=ValWord actual/\ Yy9 z tab actual size stride ks ns ord pos capacity) ->lreach(Yh guestFn_htab_new_leaf)s q u ->YJ q f args ->bulk_f f=true ->YfUp u f args.
Proof.
intros T Post R Here Bf.
destruct(YfVR f Bf)as[->| ->];[exfalso;pose proof(Ygi _ _ _ _ _ _ R Here)as I;vm_compute in I;exact I|].
unfold Yh in R;cbn[guestFn_htab_new_leaf body]in R.
  destruct(YmD _ _ _ _ _ _ _ _ R)as[(-> &_)|(b&ls&rt&id&z&En&Node&Sh&R1)];[notsite Here|].
destruct(Post b ls rt id z En Node)as(actual&ks&ns&ord&capacity& -> &Layout).
set(pre:=set_var(strlit "n")(ValWord actual)(set_locals(locals s)z))in R1.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Ip:Ya pre(strlit "n")actual)by exact(YaS _ _ _).
destruct Layout as(Ranges&Ix&Bound&KLow&Room&Small&Len&Str&Key&Nodes&Count&Ord).
  destruct(QF4.tdecl _ _ _ _ _ _ _ _ _(SiteTracker.lr0 _ pre)R1)as[(-> &_)|(v1&E1&_&R2)];[notsite Here|].
change(eval pre(Ye9 0)=Some v1)in E1;rewrite(YdB _ _ _ _ Tp(proj1 Len)(proj2 Len))in E1;injection E1 as<-.
set(one:=set_var(strlit "klen")(ValWord(n2w size))pre)in R2.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact Tp]).
destruct(QF4.tdecl _ _ _ _ _ _ _ _ _(SiteTracker.lr0 _ one)R2)as[(-> &_)|(v2&E2&_&R3)];[notsite Here|].
change(eval one(Ye9 8)=Some v2)in E2;rewrite(YdB _ _ _ _ T1(proj1 Str)(proj2 Str))in E2;injection E2 as<-.
set(two:=set_var(strlit "stride")(ValWord(n2w stride))one)in R3.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
assert(I2:Ya two(strlit "n")(n2w(w2n actual)))by(rewrite n2w_w2n;repeat(apply Yat;[discriminate|]);exact Ip).
assert(S2:Ya two(strlit "stride")(n2w stride))by exact(YaS _ _ _).
assert(K2:Ya two(strlit "klen")(n2w size))by(apply Yat;[discriminate|exact(YaS _ _ _)]).
  destruct(lreach_seq _ _ _ _ _ R3)as[(-> &_)|[Rl|(w&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Ygi _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
apply YGb in Rl;destruct Rl as(-> & ->).
cbn[YJ]in Here;destruct Here as[_<-].
split;[intro Q;discriminate Q|intros _ d src n Av].
destruct(mmap3 _ _ _ _ _ _ _ Av)as(A1&_&A3).
cbn[eval]in A3;rewrite K2 in A3;injection A3 as<-.
assert(D:eval two Y3z=Some(ValWord(ks+n2w(w2n actual*stride))%w)).
{ unfold Y3z;cbn[eval extra.OPT_MMAP];rewrite(YdB _ _ _ _ T2(proj1 Key)(proj2 Key)),I2,S2.
change(Some(ValWord(ks+((n2w(w2n actual)*n2w stride)+n2w 0))%w)=Some(ValWord(ks+n2w(w2n actual*stride))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
change(eval two Y3z=Some(ValWord d))in A1;rewrite D in A1;injection A1 as<-.
destruct Ranges as(NLow&NRoom&ORoom);change(w2n Yy)with 2952790016 in ORoom.
pose proof(w2n_lt ns)as Lns;change(dimword 64)with 18446744073709551616 in*.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
change scratchStart with 2952790016;lia.
Qed.
End QbJL.
Module QbJM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QN QT QJ Qaq QY Qad QcI QAS QbF8 QaCr SiteTracker Qzu Qak QbFF QeS Qca.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QC9 Qe0.
Import QbJK QbJL QbFF Qkm QPh.
Definition alloc_name leaf:=if leaf:bool then strlit "htab_new_leaf" else strlit "htab_new_internal".
Definition YhH leaf:=Yh(if leaf:bool then guestFn_htab_new_leaf else guestFn_htab_new_internal).
Definition Yfiw(q:prog 64):bool:=match q with|Store de _=>hdr_de de||bc_de de|StoreByte _ _=>false|_=>true end.
Lemma Yfix leaf:forallb Yfiw(subs(YhH leaf))=true/\ forall(p:prog 64),forallb(fun f=>bool_decide(f=strlit "htab_new_node") || (leaf&&bool_decide(f=strlit "memcpy"))) (callees(YhH leaf))=true.
Proof. destruct leaf;split;[reflexivity|intro;reflexivity|reflexivity|intro;reflexivity]. Qed.
Lemma Yfiy {F} leaf(en st:state 64 F)p xs:lreach(YhH leaf)en p st ->YJ p(strlit "htab_new_node")xs ->st=en/\xs=[Var Local(strlit "t")].
Proof.
intros Lex Here;destruct leaf;cbn[YhH Yh guestFn_htab_new_leaf guestFn_htab_new_internal body]in Lex;apply Yfy in Lex;destruct Lex as[[-> ->]|(bd&ls&rt&val&z&_&_&_&_&Tail)];try solve[cbn[YJ]in Here;destruct Here as[_<-];split;reflexivity];pose proof(Ygi _ _ _ _ _ _ Tail Here)as Bad;vm_compute in Bad;contradiction.
Qed.
Theorem Yfiz input ctxt s0 k leaf s args b ls rt tab keys nodes order pos size stride cap free next heap addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in QJ.entry_call s(alloc_name leaf)args b ls rt ->let en:=set_locals ls(dec_clock s)in reached QG.entry_call start b en ->YeUN en tab keys nodes order pos size stride cap free next heap ->scratchStart<=w2n addr ->YfJ b en addr.
Proof.
intros D start Enter en At Ready High.
pose proof Ready as(C&T& ((Head&NR&Ord) &_) &_).
assert(Fam:In(alloc_name leaf)hfams)by(destruct leaf;cbn;tauto).
assert(B:b=YhH leaf).
{ destruct(YeUi(alloc_name leaf)ltac:(destruct leaf;[left|right];reflexivity))as(ps&rf&Fn).
pose proof Enter as(vs&Av&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as Eq;rewrite Eq.
destruct leaf;reflexivity. } subst b.
pose proof(YeUT en tab keys nodes order pos size stride cap free next heap addr Ready High)as Layout.
pose proof(Qzu.entry_sok s _ args _ ls rt C Enter)as Shapes.
apply Ybf5;intros q u Visit.
destruct(YfVk _ _ _ _ Visit)as[L|(p&st&f&xs&bd&loc&sh&Lex&Here&Entry&Path)].
- pose proof((proj1(forallb_forall _ _))(proj1(Yfix leaf))_(lreach_sub _ _ _ _ L))as Site.
destruct q;try exact Logic.I;[|discriminate Site].
intros dst v Dest Value;apply Bool.orb_true_iff in Site as[Hdr|BC].
+refine(YeUD s u _ args _ ls rt tab addr _ _ dst v Fam C Enter T _ _ L Hdr Dest Value).
*right;change(w2n Yy)with scratchStart in Ord;lia.
*pose proof(w2n_lt Yy);lia.
+destruct leaf;[exact(YeUh en u addr _ _ dst v Layout Shapes L BC Dest Value)|exact(YeUa en u addr _ _ dst v Layout Shapes L BC Dest Value)].
- pose proof((proj1(forallb_forall _ _))(proj2(Yfix leaf)p)f(YK4 _ _ _ _(lreach_sub _ _ _ _ Lex)Here))as Mark.
assert(S:YfJ bd(set_locals loc(dec_clock st))addr).
{ apply Bool.orb_true_iff in Mark;destruct Mark as[Node|Copy].
- apply bool_decide_spec in Node;subst f;destruct(Yfiy leaf en st p xs Lex Here)as(-> & ->).
destruct(YeUV en _ _ _ _ _ _ _ _ _ _ _ bd loc sh Ready Entry)as(_&Child).
exact(Yfiu input ctxt s0 k en _ bd loc sh tab keys nodes order pos size stride cap free next heap addr D Entry(YVo _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _ Lex))Here Entry _ _(reached_root _ _))Child High).
- apply Bool.andb_true_iff in Copy as[Lf Copy];subst leaf;apply bool_decide_spec in Copy;subst f.
apply(YfWE st xs bd loc sh addr(Ydb _ en _ st C Lex)Entry);[|exact High].
refine(Yfiv en st p _ xs tab size stride pos T _ Lex Here eq_refl).
intros node env rt' id z E Run.
destruct(YeUV en _ _ _ _ _ _ _ _ _ _ _ node env rt' Ready E)as(-> &Child).
destruct(node_post _ z _ _ _ _ _ _ _ _ _ _ _ _ Child Run)as(idx&ks&ns&ord&capacity&Ret&Lay&_).
exists idx,ks,ns,ord,capacity;auto. }
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
End QbJM.
Module QbJN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QN QT QJ QY QcI SiteTracker Qzu Qak.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QC9 Qe0.
Import Qkm QbJH QbJM QnC QbJ2.
Theorem Yfj0 input ctxt s0 k s args b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in QJ.entry_call s(strlit "htab_set")args b ls rt ->let en:=set_locals ls(dec_clock s)in reached QG.entry_call start b en ->scratchStart<=w2n addr -> (exists hp r,YGP en hp r) ->YfJ b en addr.
Proof.
intros D start Enter en At High(hp&r&Ready).
pose proof Ready as(M&T&_).
pose proof(proj1 M)as C.
pose proof Enter as(vs&Av&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _ C Yfhs Look)as ->.
pose proof(Qzu.entry_sok s _ args _ ls rt C Enter)as Shapes.
apply(Yfin s args _ ls rt addr hp r C Enter Ready High).
intros p st f xs body loc sh Lex Here Writer Entry.
destruct(YeUz en hp r Ready)as(pos&next&live&slots&Rd&_).
pose proof Rd as(_&_& ((Head&NR&Ord) &_) &_&_&Floor&_).
apply bool_decide_spec in Writer.
destruct(YeVC en st hp r(n2w 0)p f xs body loc sh Ready Shapes ltac:(change(w2n(n2w 0:word 64))with 0;lia)ltac:(unfold YeV9;change(w2n(n2w 0:word 64))with 0;split;left;lia)Lex Here Writer Entry)as(tab&keys&nodes&order&position&size&stride&capacity&free&n&heap&Child&_).
assert(Origin:reached QG.entry_call start body(set_locals loc(dec_clock st)))by exact(YVo _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _ Lex))Here Entry _ _(reached_root _ _)).
destruct Writer as[->| ->]; [exact(Yfiz input ctxt s0 k true st xs body loc sh tab keys nodes order position size stride capacity free n heap addr D Entry Origin Child High)|exact(Yfiz input ctxt s0 k false st xs body loc sh tab keys nodes order position size stride capacity free n heap addr D Entry Origin Child High)].
Qed.
End QbJN.
Module QbJO.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QJ Qaq Qaf QG.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbEz QcI Qak QcK.
Local Opaque guestAst Yi.
Import lemmas.
Import QbF8 QaCr QY SiteTracker Qca Qkm QjJ QDq.
Import QbFD Q1q Q17 Qcf QyN.
Import QbFE.
Import QbFI QFt.
Import QiN QC5.
Local Opaque evaluate Yi guestAst.
Import Qaxt QaM QbX.
Import QbJD QbFF Qr8 Qca QbEu.
Definition journal_name(del:bool):=if del then strlit "jdel" else strlit "jset".
Definition Yfj1 f:=bool_decide(f=strlit "htab_set" \/f=strlit "htab_del").
Definition Yfj2 {F} root(en:state 64 F)addr:=forall site s f args b ls rt,reached root en site s ->YJ site f args ->Yfj1 f=true ->QJ.entry_call s f args b ls rt ->YfJ b(set_locals ls(dec_clock s))addr.
Definition Yfj3(del:bool):list(varname*shape):= [(strlit "t",One);(strlit "key",One)]++ (if del then[]else[(strlit "value",One)]).
Example jname_declaration:forall del,FLOOKUP Yi(journal_name del)=Some(Yfj3 del,(YN0 del,One)).
Proof. destruct del;vm_compute;reflexivity. Qed.
Example journal_sources:forall del,bodyof(journal_name del)=YN0 del/\List.In(journal_name del)bulkF1.
Proof. destruct del;split;[vm_compute;reflexivity|repeat first[left;reflexivity|right]|vm_compute;reflexivity|repeat first[left;reflexivity|right]]. Qed.
Definition Yfj4 f:=Ydz(map strlit["htab_get";"trap_with";"alloc"])f.
Example journal_read_checks:forall p,checked_writer_sites(fun _=>false)(fun _ _=>true)12 p(strlit "htab_get")=true/\ checked_writer_sites(fun _=>false)(fun _ _=>true)12 p(strlit "trap_with")=true/\ checked_writer_sites(fun _=>false)(fun _ _=>true)12 p(strlit "alloc")=true.
Proof. intro p;vm_compute;repeat split;reflexivity. Qed.
Example journal_lexical_calls:forall del,forallb(fun f=>Yfj4 f||Yfj1 f||bool_decide(f=strlit "memcpy"))(callees(YN0 del))=true.
Proof. destruct del;vm_compute;reflexivity. Qed.
Theorem Yfj5 input ctxt s0 k del p s args b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start p s ->YJ p(journal_name del)args ->QJ.entry_call s(journal_name del)args b ls rt ->scratchStart<=w2n addr ->Yfj2(YN0 del)(set_locals ls(dec_clock s))addr ->YfJ b(set_locals ls(dec_clock s))addr.
Proof.
intros D start At Here Enter High Sites.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C0 _ _ At)as C.
destruct args as[|a args].
{ exfalso;destruct Enter as(vs&Av&L&_);injection Av as<-.
unfold lookup_code in L;rewrite C,jname_declaration in L;destruct(_&&_)%bool eqn:B in L;[|discriminate L].
apply andb_true_iff in B as(_&Shapes);apply bool_decide_spec in Shapes;destruct del;inversion Shapes. }
destruct(YdG s _ _ b ls rt _ _ _ 0%nat(strlit "t")a C Enter(jname_declaration del)eq_refl eq_refl)as(tab& -> &_&T).
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Origin.
set(en:=set_locals ls(dec_clock s))in*.
apply Ybf5;intros q u Visit.
destruct(YfVk _ _ _ _ Visit)as[L|(site&st&f&xs&body&loc&sh&Lex&Call&Entry&Path)].
- destruct q;try exact Logic.I.
+intros dst v;exact(YfiY input ctxt s0 k del en u tab addr _ _ dst v D Origin T High L).
+assert(No:forallb(fun p=>match p with StoreByte _ _=>false|_=>true end)(subs(YN0 del))=true)by(destruct del;reflexivity).
pose proof((proj1(forallb_forall _ _))No _(lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
- pose proof(Y8 _ _ _ _ Lex)as Site.
pose proof(YK4 _ _ _ _(lreach_sub _ _ _ _ Lex)Call)as In.
pose proof((proj1(forallb_forall _ _))(journal_lexical_calls del)f In)as Class.
assert(S:YfJ body(set_locals loc(dec_clock st))addr).
{ apply orb_true_iff in Class as[Class|Eq].
- apply orb_true_iff in Class as[Read|Table];[|exact(Sites _ _ _ _ _ _ _ Site Call Table Entry)].
refine(YfW6(fun _=>false)(fun _ _=>true) (YN0 del)en addr C _ 12 site st f xs body loc sh Site Call _ Entry);[intros;discriminate|].
unfold Yfj4,Ydz in Read;apply existsb_exists in Read as(g&InG&Eq);apply bool_decide_spec in Eq;subst g.
destruct InG as[<-|[<-|[<-|[]]]];apply journal_read_checks.
- apply bool_decide_spec in Eq;subst f;destruct(journal_sources del)as(Bd&G).
exact(YfWF input ctxt s0 k(journal_name del)en site st xs body loc sh addr D G ltac:(now rewrite Bd)ltac:(now rewrite Bd)Call Entry High). }
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
Import QbJG QbJN QnC.
Definition Yfj6 {F} root(en:state 64 F):=forall site s f args b ls rt,reached root en site s ->YJ site f args ->Yfj1 f=true ->QJ.entry_call s f args b ls rt ->if bool_decide(f=strlit "htab_del")then exists r,YeVS(set_locals ls(dec_clock s))r else exists hp r,YGP(set_locals ls(dec_clock s))hp r.
Lemma Yfj7 input ctxt s0 k root en addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start root en ->scratchStart<=w2n addr ->Yfj6 root en ->Yfj2 root en addr.
Proof.
intros D start Origin High Tables site s f args b ls rt Visit Here Kind Enter.
pose proof(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Origin)as C.
specialize(Tables site s f args b ls rt Visit Here Kind Enter).
destruct(bool_decide(f=strlit "htab_del"))eqn:Del in Tables.
2:{ unfold Yfj1 in Kind;apply bool_decide_spec in Kind;destruct Kind as[->|Eq].
- exact(Yfj0 input ctxt s0 k s args b ls rt addr D Enter(Ybz _ _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Origin Visit)Here Enter)High Tables).
- subst f;discriminate Del. }
apply bool_decide_spec in Del;subst f;destruct Tables as(r&Ready).
exact(Yfik s args b ls rt addr r(YN _ _ C _ _ Visit)Enter Ready High).
Qed.
Theorem Yfj8 input ctxt s0 k root en addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start root en ->scratchStart<=w2n addr ->Yfj6 root en ->forall site s f args b ls rt,reached root en site s ->YJ site f args ->YfWA f=true ->QJ.entry_call s f args b ls rt ->YfJ b(set_locals ls(dec_clock s))addr.
Proof.
intros D start Origin High Layouts;pose proof(Yfj7 input ctxt s0 k root en addr D Origin High Layouts)as Tables.
intros site s f args b ls rt Site Here Class Enter.
pose proof(reached_trans _ _ _ _ _ _ Origin Site)as At.
assert(J:forall del,f=journal_name del ->YfJ b(set_locals ls(dec_clock s))addr).
{ intros del ->;apply(Yfj5 input ctxt s0 k del site s args b ls rt addr D At Here Enter High).
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof Enter as(vs&Av&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(YN _ _ C _ _ At)(jname_declaration del)Look)as ->.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Site Here Enter)as Inside.
intros p u g xs body loc sh Visit Call Kind Entry;exact(Tables _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Inside Visit)Call Kind Entry). }
unfold YfWA,Ydz in Class;apply existsb_exists in Class as(g&In&Eq);apply bool_decide_spec in Eq;subst g.
destruct In as[<-|[<-|[<-|[]]]];[exact(Tables _ _ _ _ _ _ _ Site Here eq_refl Enter)|exact(J false eq_refl)|exact(J true eq_refl)].
Qed.
End QbJO.
Module QbJP.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbJF QbJE QbJO QbJD Qsi QaE QiN QG QQ QT Qac Qaw Qah QJ QaJ Qbh Qpl Qat Qau Qae QnC QC5 QbJ2 Qad QU Qr8 Qbk.
Open Scope N_scope.
Local Opaque evaluate.
Definition Yfj9 {F}(en:state 64 F):=exists hp log r,Yn en hp/\FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\ Ya en(strlit "t")(Yo r) /\Ybl en hp r/\ forall base size,YV r base size ->YU log YP base size.
Theorem YfjA input ctxt s0 k del en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(YN0 del)en ->Yfj9 en ->Yfj6(YN0 del)en.
Proof.
intros D start Origin(hp&log&r&Hp&J&T&Row&Apart)site s f args b ls rt Visit Here Kind Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Origin)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(YfiS start en(YN0 del)M(Yaa _ _ _ D)ltac:(destruct del;[right|left];reflexivity)Origin)as(h&log' &H' &Hi&Log&J' &Cap).
unfold Yn in H',Hp;rewrite Hp in H';injection H' as<-;rewrite J in J';injection J' as<-.
unfold Yfj1 in Kind;apply bool_decide_spec in Kind.
destruct(Yfij en s del hp log(Yo r)site f args(proj1 Me)Hp Hi J Cap ltac:(pose proof(w2n_lt Yy);lia)T Visit Here Kind)as(-> & -> &Named&next&Ptr&Bound&Frame).
set(entry:=set_locals ls(dec_clock s)).
assert(HereRow:Ybl entry next r).
{ destruct Row as(Base&Width&Wide&Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(Ymt en entry hp next(Yo r)(Yaw r)(table_stride r)(table_lanes r) (table_arrays_at r)Contents(proj1 Bound)Width eq_refl(eq_trans(proj2 Ms)(eq_sym(proj2 Me))) (reached_byte_order _ _ _ _ Visit)_).
intros base size a Seg Cell;destruct(Apart base size Seg)as[Low|High];pose proof(YcE en hp _ _ _ _ Contents Base Wide base size Seg)as(_&_&End);change(memory s a=memory en a);apply Frame;unfold YD in Cell;[left;lia|lia|left;lia|lia]. }
assert(Name:Ya entry(strlit "t")(Yo r)).
{ destruct del;cbn[Yfia Yfib]in Enter; [destruct(YdG s _ _ b ls rt _ _ _ 0%nat _ _(proj1 Ms)Enter YeVU eq_refl eq_refl)as(w&_&V&N)|destruct(YdG s _ _ b ls rt _ _ _ 0%nat _ _(proj1 Ms)Enter Yfhs eq_refl eq_refl)as(w&_&V&N)];change(FLOOKUP(locals s)(strlit "t")=Some(ValWord w))in V;rewrite Named in V;injection V as<-;exact N. }
destruct del.
- change(exists r,YeVS entry r);exists r;split;[exact(proj1 Ms)|split;[exact Name|exists next;exact HereRow]].
- change(exists hp r,YGP entry hp r);exists next,r;split;[exact Ms|split;[exact Name|split;[exact Ptr|exact(conj(proj2 Bound)HereRow)]]].
Qed.
End QbJP.
Module QbJQ.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbJO QbJ5 QyN QbJD QcK Qq3 SiteEm SiteTracker Qca QJ Qaf QT QN QnC.
Open Scope N_scope.
Local Opaque evaluate.
Definition YfjB(p:prog 64):=match p with|panLang.Call _ f xs|DecCall _ _ f xs _=>bool_decide(f=strlit "htab_del") ||match xs with|Var Local t::_=>bool_decide(f=strlit "htab_set") &&bool_decide(t=strlit "t") |_=>false end|_=>false end.
Example delegation_update_scope:forallb(fun f=>memb f YSi)(callees YcL)=true/\ forallb(fun g=>forallb(fun f=>memb f YSi)(callees(bodyof g)))YSi=true/\ forallb(fun p=>negb(YfjB p))(subs YcL)=true/\ forallb(fun g=>bool_decide(g=journal_name false \/g=journal_name true) ||forallb(fun p=>negb(YfjB p))(subs(bodyof g)))YSi=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfjC {F}(en s:state 64 F)site:code en=Yi ->reached YcL en site s ->YfjB site=true ->exists del u,reached YcL en(YN0 del)u/\ lreach(YN0 del)u site s.
Proof.
intros C Visit Mark;destruct delegation_update_scope as(A&B&No&Class).
pose(YfjD:=fun f I=>YsY f YSi(proj1(forallb_forall _ _)A f I)).
pose(child_member:=fun g f Ig I=>YsY f YSi(proj1(forallb_forall _ _) (proj1(forallb_forall _ _)B g Ig)f I)).
destruct(YOu _ _ _ _ Visit)as[L|(p&u&g&xs&b&ls&sh&Prior&Here&Enter&L)].
- pose proof(proj1(forallb_forall _ _)No _(lreach_sub _ _ _ _ L))as Bad;change(negb(YfjB site)=true)in Bad;rewrite Mark in Bad;discriminate.
- assert(Ig:In g YSi).
{ destruct(YdiV YcL en YSi C YfjD child_member _ _ Prior)as[P|(f&If&Ip)].
- exact(YfjD g(YK4 _ _ _ _(lreach_sub _ _ _ _ P)Here)).
- exact(child_member f g If(YK4 _ _ _ _ Ip Here)). }
pose proof(Ybz _ _ _ _ _ _ _ _ _ Prior Here Enter)as Inside.
pose proof(entry_body _ _ _ _ _ _(YN _ _ C _ _ Prior)Enter)as Body.
pose proof(proj1(forallb_forall _ _)Class _ Ig)as K;apply orb_true_iff in K as[K|K].
+apply bool_decide_spec in K;destruct K as[->| ->];[exists false|exists true];exists(set_locals ls(dec_clock u));subst b;exact(conj Inside L).
+subst b;pose proof(proj1(forallb_forall _ _)K _(lreach_sub _ _ _ _ L))as Bad;change(negb(YfjB site)=true)in Bad;rewrite Mark in Bad;discriminate.
Qed.
End QbJQ.
Module QbJR.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbJQ QbJP QbJO QbJ5 QbJ7 QyN QbJD QY QJ Qaq Qaf QG QC5 QnC SiteTracker QT QbFE.
Open Scope N_scope.
Local Opaque evaluate.
Definition YfjE {F}(en:state 64 F):= (forall del u,reached YcL en(YN0 del)u ->Yfj9 u) /\ forall site s args b ls rt,reached YcL en site s ->YJ site(strlit "htab_set")args ->YfjB site=false ->Yfi5 site=false ->YfiF site=false ->QJ.entry_call s(strlit "htab_set")args b ls rt ->exists hp r,YGP(set_locals ls(dec_clock s))hp r.
Theorem YfjF input ctxt s0 k en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YcL en ->YfjE en ->Yfj6 YcL en.
Proof.
intros D start Root(Journal&Other)site s f args b ls rt Visit Here Kind Enter.
pose proof(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Root)as C.
destruct(YfjB site)eqn:Forward.
- destruct(YfjC en s site C Visit Forward)as(del&u&At&L).
exact(YfjA input ctxt s0 k del u D(reached_trans _ _ _ _ _ _ Root At)(Journal del u At)site s f args b ls rt(Y8 _ _ _ _ L)Here Kind Enter).
- unfold Yfj1 in Kind;apply bool_decide_spec in Kind;destruct Kind as[->| ->].
+destruct(Yfi5 site)eqn:Sender.
*exact(Yfi9 input ctxt s0 k en site s args b ls rt D Root Visit Sender Here Enter).
*destruct(YfiF site)eqn:Recipient;[|exact(Other _ _ _ _ _ _ Visit Here Forward Sender Recipient Enter)].
exact(YfiG input ctxt s0 k en site s args b ls rt D Root Visit Recipient Here Enter).
+destruct site;try contradiction;destruct Here as[->_];discriminate Forward.
Qed.
End QbJR.
Module QbJS.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbJQ QbJ5 QbJ7 Qq3 SiteEm Qca SiteTracker QyN QJ Qaq QN QT Qam.
Open Scope N_scope.
Local Opaque evaluate.
Definition YfjG(p:prog 64):=match p with|panLang.Call _ f xs|DecCall _ _ f xs _=>if bool_decide(f=strlit "htab_set") &&negb(YfjB p||Yfi5 p||YfiF p)then[xs]else[] |_=>[]end.
Definition YfjH:=subs YcL++List.flat_map(fun g=>subs(bodyof g))YSi.
Definition YfjI:=Eval vm_compute in List.flat_map YfjG YfjH.
Definition YfjJ(x:exp 64):=x=Var Local(strlit "written") \/x=Var Local(strlit "set_for") \/x=Ybc(strlit "bs")72 \/x=Ybc(strlit "ts")8 \/x=Ybc(strlit "ts")24 \/x=Ybc(strlit "ts")40 \/x=Ybc(strlit "ev")168.
Example delegated_set_arguments_checked:List.Forall(fun xs=>exists x key value,xs=[x;key;value] /\YfjJ x)YfjI.
Proof.
repeat(apply List.Forall_cons;[eexists;eexists;eexists;split;[reflexivity|unfold YfjJ;repeat first[left;reflexivity|right];reflexivity]|]);apply List.Forall_nil.
Qed.
Lemma YfjK {A B}(f:A->list B)l x y:List.In x l ->List.In y(f x) ->List.In y(List.flat_map f l).
Proof. intros I J;apply List.in_flat_map;exists x;exact(conj I J). Qed.
Theorem YfjL {F}(en s:state 64 F)site xs:code en=Yi ->reached YcL en site s ->YJ site(strlit "htab_set")xs ->YfjB site=false ->Yfi5 site=false ->YfiF site=false ->exists x key value,xs=[x;key;value] /\YfjJ x.
Proof.
intros C Visit H Fw S R;destruct delegation_update_scope as(A&B&_).
assert(Node:List.In site YfjH).
{ destruct(YdiV YcL en YSi C(fun f I=>YsY f YSi(proj1(forallb_forall _ _)A f I)) (fun g f Ig I=>YsY f YSi(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)B g Ig)f I))_ _ Visit)as[L|(g&Ig&Ip)];apply List.in_or_app.
- left;exact(lreach_sub _ _ _ _ L).
- right;exact(YfjK(fun n=>subs(bodyof n))YSi g site Ig Ip). }
apply(proj1(List.Forall_forall _ _)delegated_set_arguments_checked).
change(List.In xs(List.flat_map YfjG YfjH));apply(YfjK YfjG YfjH site xs Node).
unfold YfjG;rewrite Fw,S,R;destruct site;try contradiction;destruct H as[-> ->];left;reflexivity.
Qed.
End QbJS.
Module QbJT.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbJQ QbJ5 QbJO Qaxr QbJD Qaxs Qq3 SiteEm SiteTracker Qca QyN QJ Qaf QcK QT QN QnC QcT Qak Qr8 QU QaL.
Open Scope N_scope.
Local Opaque evaluate.
Import lemmas.
Definition YfjM(args:list(exp 64)):=match args with|panLang.Load One(Op asm.Add[Var Global g;Const off])::_=>bool_decide(g=strlit "ts") && ((w2n off=?16) || (w2n off=?48)) |_=>false end.
Lemma YfjN x xs:YfjM(x::xs)=true ->x=YeKB 16 \/x=YeKB 48.
Proof.
cbn[YfjM];intros K.
repeat lazymatch type of K with(match ?q with _=>_ end=true)=>destruct q;try discriminate end.
apply andb_true_iff in K as[G O];apply bool_decide_spec in G;subst.
apply orb_true_iff in O as[O|O];apply N.eqb_eq in O;[left|right];match type of O with w2n ?off=_=>rewrite<-(n2w_w2n off),O end;reflexivity.
Qed.
Definition YfjO(p:prog 64):=match p with|panLang.Call _ f xs|DecCall _ _ f xs _=>negb(bool_decide(f=strlit "jset")) ||YfjM xs|_=>true end.
Example delegation_jset_check:forallb YfjO(subs YcL)=true/\ forallb(fun g=>forallb YfjO(subs(bodyof g)))YSi=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfjP {F}(en u:state 64 F)tx:code en=Yi ->reached YcL en(YN0 false)u ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->exists tab,Ya u(strlit "t")tab/\(Yan u tx 16 tab \/Yan u tx 48 tab).
Proof.
intros C Visit Ts;destruct journal_origin_checks as(Names&Parents&_).
destruct(Ygm YeKE(fun _=>false)Qaxr.journal_name Names Parents YcL en u(YN0 false)C eq_refl eq_refl Visit eq_refl)as(p&s&Prior&_& [Bad|(f&xs&ls&rt&N&Here&Enter& ->)]);[discriminate Bad|].
pose proof(YN _ _ C _ _ Prior)as Cs.
assert(Name:f=strlit "jset").
{ unfold Qaxr.journal_name in N;apply orb_true_iff in N as[N|N];apply bool_decide_spec in N;subst f;[reflexivity|].
pose proof Enter as(vs&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cs(jname_declaration true)Look)as Bad;discriminate Bad. }
subst f;destruct delegation_update_scope as(A&B&_);destruct delegation_jset_check as(R&All).
assert(Ok:YfjO p=true).
{ destruct(YdiV YcL en YSi C(fun f I=>YsY f YSi(proj1(forallb_forall _ _)A f I)) (fun g f Ig I=>YsY f YSi(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)B g Ig)f I))_ _ Prior)as[L|(g&Ig&Ip)].
- exact(proj1(forallb_forall _ _)R _(lreach_sub _ _ _ _ L)).
- exact(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)All _ Ig)_ Ip). }
assert(K:YfjM xs=true).
{ destruct p;try contradiction;destruct Here as[-> ->];exact Ok. }
destruct xs as[|x xs];[discriminate K|];apply YfjN in K.
destruct(YdG s _ _ _ ls rt _ _ _ 0%nat(strlit "t")x Cs Enter(jname_declaration false)eq_refl eq_refl)as(tab&_&V&T).
exists tab;split;[exact T|];destruct K as[->| ->];[left|right];apply(YeKG s);assumption.
Qed.
End QbJT.
Module QbJU.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbJT QbJP QbJD QJ QyN QaR Qaxq QaJ Qa0 Qad Qae QaT QU QiN QaE QnC QT QN Qat.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YfjQ {F}(en:state 64 F)bs tx msg fence first owns tab:Y7 en bs tx msg fence first owns ->YeK8 en bs tx msg tab ->exists hp r,Yn en hp/\w2n hp<=w2n Yy/\Yo r=tab/\Ybl en hp r/\Yau owns r.
Proof.
intros(hp&old&fresh&warm&Ptr&_&Fit&_&_&_&_&_&_&_&B&T&W&Group&_) (base&specs&spec&Which&Member&Slot).
assert(Row:exists r,List.In r((old++fresh)++warm) /\Yo r=tab).
{ destruct Which as[(-> & ->)|[(-> & ->)|(-> & ->)]].
- destruct(YeK9 en bs _ _ spec tab B Member Slot)as(r&I&E).
exists r;split;[apply List.in_or_app;left;apply List.in_or_app;auto|exact E].
- destruct(YeK9 en tx _ _ spec tab T Member Slot)as(r&I&E).
exists r;split;[apply List.in_or_app;left;apply List.in_or_app;auto|exact E].
- destruct(YeK9 en msg _ _ spec tab W Member Slot)as(r&I&E).
exists r;split;[apply List.in_or_app;auto|exact E]. }
destruct Row as(r&I&Address);destruct(proj1 Group r I)as(Ready&Apart).
exists hp,r;auto.
Qed.
Theorem YfjR {F}(en:state 64 F)bs tx msg fence first owns log tab:Y7 en bs tx msg fence first owns ->owns log YP ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "t")tab ->YeK8 en bs tx msg tab ->Yfj9 en.
Proof.
intros Tables Log G T Slot;destruct(YfjQ en bs tx msg fence first owns tab Tables Slot)as(hp&r&Ptr&Fit& <- &Ready&Apart).
exists hp,log,r;exact(conj Ptr(conj G(conj T(conj Ready(fun b n S=>Apart _ _ _ _ Log S))))).
Qed.
Theorem YfjS {F}(en u:state 64 F)bs tx msg fence first owns log:code en=Yi ->reached YcL en(YN0 false)u ->Y7 u bs tx msg fence first owns ->owns log YP ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Yfj9 u.
Proof.
intros C Visit Tables O G.
pose proof Tables as(h&old&fresh&warm&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(YfjP en u tx C Visit Ts)as(tab&Named&Slots).
apply(YfjR u bs tx msg fence first owns log tab Tables O G Named).
destruct Slots as[Slot|Slot];[exists tx,tx_rows,(Build_record_table 16 20 24 32)|exists tx,tx_rows,(Build_record_table 48 32 32 8)];split;[right;left;auto|split;[cbn;tauto|exact Slot]|right;left;auto|split;[cbn;tauto|exact Slot]].
Qed.
End QbJU.
Module QbJV.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbJS QbJU QbJ3 QbJ5 QbJ7 QbJQ QyN QnC QQ QT QJ Qaq QaR Qaxq QaD Qa0 QaT QU QaL QbJ2 Qam Qdt Qbm Qr8 Qac Qmv QG.
Open Scope N_scope.
Local Opaque evaluate.
Definition YfjT {F}(s e:state 64 F)(x:exp 64):=match x with|Var Local name=>exists tab lo,sourceBase<=w2n tab/\Ya s name tab/\YQ9 s lo tab 20 24|_=>exists bs tx msg fence first owns,Y7 e bs tx msg fence first owns/\ (x=Ybc(strlit "ev")168 ->forall tab,eval s x=Some(ValWord tab) ->Yan e msg 152 tab)end.
Lemma YfjU {F}(s:state 64 F)g p off tab:FLOOKUP(globals s)g=Some(ValWord p) ->eval s(Ybc g off)=Some(ValWord tab) ->Yan s p off tab.
Proof.
intros G Read;destruct(YcOa s g off _ Read)as(holder&w&Gl&Dom&Slot&E).
rewrite G in Gl;injection Gl as<-;injection E as<-;exact(conj Dom Slot).
Qed.
Theorem YfjV {F}(en s:state 64 F)site xs b ls rt:mapped en ->reached YcL en site s ->YJ site(strlit "htab_set")xs ->YfjB site=false ->Yfi5 site=false ->YfiF site=false ->QJ.entry_call s(strlit "htab_set")xs b ls rt -> (forall x key value,xs=[x;key;value] ->YfjT s(set_locals ls(dec_clock s))x) ->exists hp r,YGP(set_locals ls(dec_clock s))hp r.
Proof.
intros M Visit Here Fw S R Enter Input;pose proof(path_mapped _ _ _ _ M Visit)as Ms.
destruct(YfjL en s site xs(proj1 M)Visit Here Fw S R)as(x&key&value& -> &Cases).
specialize(Input x key value eq_refl).
destruct Cases as[->|[->|Fields]].
- destruct Input as(tab&lo&Base&T&St);exact(Yfhv s _ key value tab lo b ls rt Ms Base T St Enter).
- destruct Input as(tab&lo&Base&T&St);exact(Yfhv s _ key value tab lo b ls rt Ms Base T St Enter).
- destruct(YdG s _ _ b ls rt _ _ _ 0%nat(strlit "t")x(proj1 Ms)Enter Yfhs eq_refl eq_refl)as(tab&_&V&T).
set(e:=set_locals ls(dec_clock s))in*.
assert(Facts:exists bs tx msg fence first owns,Y7 e bs tx msg fence first owns/\YeK8 e bs tx msg tab).
{ destruct Fields as[->|[->|[->|[->| ->]]]];destruct Input as(bs&tx&msg&fence&first&owns&Tables&Warm);exists bs,tx,msg,fence,first,owns;split;try exact Tables;pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
- exists bs,(block_rows++[YaL]),YaL;split;[auto|split;[apply List.in_or_app;right;now left|exact(YfjU s _ bs 72 tab Bs V)]].
- exists tx,tx_rows,(Build_record_table 8 20 24 32);split;[right;left;auto|split;[cbn;tauto|exact(YfjU s _ tx 8 tab Ts V)]].
- exists tx,tx_rows,(Build_record_table 24 52 56 32);split;[right;left;auto|split;[cbn;tauto|exact(YfjU s _ tx 24 tab Ts V)]].
- exists tx,tx_rows,(Build_record_table 40 52 56 8);split;[right;left;auto|split;[cbn;tauto|exact(YfjU s _ tx 40 tab Ts V)]].
- exists msg,message_access_rows,(Build_record_table 152 20 24 4);split;[right;right;auto|split;[now left|exact(Warm eq_refl tab V)]]. }
destruct Facts as(bs&tx&msg&fence&first&owns&Tables&Slot).
destruct(YfjQ e bs tx msg fence first owns tab Tables Slot)as(hp&r&Ptr&Fit& <- &Ready&Apart).
exists hp,r;exact(conj Ms(conj T(conj Ptr(conj Fit Ready)))).
Qed.
End QbJV.
Module QbJW.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qdx Qd0 QJ Qaq Qaj QN SiteTracker Qf0.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qfz QpI Qq3 SiteEm Qca.
Section Prefix.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variables(leaf callee_mark:prog 64->bool)(callee:funname->bool).
Hypothesis same:forall x y,Yx y=Yx x ->P x ->P y.
Hypothesis leaves:forall p,leaf p=true ->ProofBatch0063.Qfz.Yyn root start P p.
Hypothesis calls:forall p f xs,callee f=true ->YJ p f xs ->Yhc root start P p f xs.
Hypothesis scope:forallb(fun p=>negb(leaf p) ||forallb(fun q=>negb(callee_mark q))(subs p))(subs root)=true.
Theorem YfjW q t:Yfm leaf callee root=true ->P start ->lreach root start q t ->callee_mark q=true ->P t.
Proof.
intros Check Init At Mark.
assert(Both:forall p s,lreach root start p s ->lreach p s q t ->Yfm leaf callee p=true/\ P s).
{ intros p s Path;induction Path as[|p s x v Path IH Edge];intros Tail;[auto|].
pose proof(Yqu _ _ _ _ _ _(lrs _ _ _ _ _ _(lr0 _ _)Edge)Tail)as From.
destruct(IH From)as(Q&Own).
assert(Off:leaf p=false).
{ pose proof(proj1(forallb_forall _ _)scope _(lreach_sub _ _ _ _ Path))as G.
apply orb_true_iff in G as[G|G];[exact(proj1(negb_true_iff _)G)|].
pose proof(proj1(forallb_forall _ _)G _(lreach_sub _ _ _ _ From))as Bad.
change(negb(callee_mark q)=true)in Bad;rewrite Mark in Bad;discriminate. }
clear IH From Tail;rename x into next.
destruct Edge;cbn[Yfm]in Q;rewrite Off in Q;repeat rewrite andb_true_iff in Q.
- exact(conj Q(same s(set_var x val s)eq_refl Own)).
- exact(conj(proj1 Q)Own).
- destruct Q as[A B];exact(conj B(Yeu5 root start P same leaf callee leaves calls p A s None u(lrs _ _ _ _ _ _ Path(l_seql p q0 s))Own H Logic.I)).
- destruct Q as[A B];destruct(negb _);now split.
- exact(conj(proj2 Q)(same s(dec_clock s)eq_refl Own)).
- destruct Q as[Ord B];split;[cbn[Yfm];rewrite Off,Ord,B;reflexivity|].
destruct H3 as[Normal|Next];rewrite ?Normal,?Next in H2.
+exact(Yeu5 root start P same leaf callee leaves calls p B(dec_clock s)None u(lrs _ _ _ _ _ _ Path(l_wbody g p s w H H0 H1))(same s(dec_clock s)eq_refl Own)H2 Logic.I).
+pose proof(YfU p Ord _ _ _ H2)as Exit;contradiction.
- discriminate.
- destruct Q as[Ready Later];split;[exact Later|].
apply(same u(set_var key val(set_locals(locals s)u))eq_refl).
exact(calls(DecCall key sh f args _)f args Ready(conj eq_refl eq_refl)s body ls rt(Some(panSem.Return val))u Path Own H H0 Logic.I). }
exact(proj2(Both q t At(lr0 _ _))).
Qed.
End Prefix.
End QbJW.
Module QbJX.
Import Base.
Import panLang.
Import panSem panProps.
Import Qfz Qdx QJ Qaj QQ QUd SiteTracker Qaq Qac.
Import QbJW Qq3 SiteEm Qca.
Section Heap.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis locality:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Variables(leaf mark:prog 64->bool)(callee:funname->bool).
Theorem YfjX q t:mapped start ->Yfm leaf callee root=true ->forallb(fun p=>negb(leaf p) ||forallb(fun q=>negb(mark q))(subs p))(subs root)=true -> (forall p,leaf p=true ->ProofBatch0063.Qfz.Yyn root start P p) -> (forall p f args,callee f=true ->YJ p f args ->Yhc root start P p f args) ->P start ->lreach root start q t ->mark q=true ->P t.
Proof.
intros M Check Scope Leaves Calls Init At Mark.
set(Q:=fun s:state 64 F=>forall u,Yx u=Yx s ->memaddrs u=memaddrs start ->be u=be start ->P u).
assert(Same:forall s t,Yx t=Yx s ->Q s ->Q t).
{ intros s v E Hold u Eu;rewrite E in Eu;exact(Hold u Eu). }
assert(Domain:forall p z,lreach root start p z ->memaddrs z=memaddrs start/\be z=be start).
{ intros p z R;pose proof(Y8 _ _ _ _ R)as Path;split;[rewrite(proj2(path_mapped _ _ _ _ M Path));exact(eq_sym(proj2 M))|exact(reached_byte_order _ _ _ _ Path)]. }
assert(Work:forall p f args,callee f=true ->YJ p f args ->Yhc root start Q p f args).
{ intros p f args A H s body ls rt r z Site Inv Enter E Flow u Obs Dom Byte.
destruct(Domain _ _ Site)as(D&B).
pose proof(Calls p f args A H s body ls rt r z Site(Inv s eq_refl D B)Enter E Flow)as End.
destruct(evaluate_invariants _ _ _ _ E)as(Dz&_&Bz&_).
apply(locality z u Obs);[rewrite Dz;exact(eq_trans Dom(eq_sym D))|rewrite Bz;exact(eq_trans Byte(eq_sym B))|exact End]. }
assert(Leaf:forall p,leaf p=true ->ProofBatch0063.Qfz.Yyn root start Q p).
{ intros p On s o z Path Live Run Flow u Obs Dom Byte.
destruct(Domain _ _ Path)as(D&B).
pose proof(Leaves p On s o z Path(Live s eq_refl D B)Run Flow)as End.
destruct(evaluate_invariants _ _ _ _ Run)as(Dz&_&Bz&_).
apply(locality z u Obs);[rewrite Dz;exact(eq_trans Dom(eq_sym D))|rewrite Bz;exact(eq_trans Byte(eq_sym B))|exact End]. }
pose proof(YfjW root start Q leaf mark callee Same Leaf Work Scope q t Check(fun u MG D B=>locality start u MG D B Init)At Mark)as Finish.
exact(Finish t eq_refl(proj1(Domain _ _ At))(proj2(Domain _ _ At))).
Qed.
End Heap.
End QbJX.
Module QbJY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyN QbJ5 QnC QeS QG Qaf QJ Qaq SiteTracker Qe0 QU Qav QF4 Qb1Z QT.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbJ7 QKD QbJ9 Qc0 QbJB QbJV Qmv QbV Qat Qa9.
Definition YfjY(p:prog 64):=match p with|panLang.Call _ f xs|DecCall _ _ f xs _=>match xs with Var Local n::_=>bool_decide(f=strlit "htab_set") &&(bool_decide(n=strlit "written")||bool_decide(n=strlit "set_for")) |_=>false end|_=>false end.
Example pair_local_scope:forallb(YaD YfjY Yfi6)(functions guestAst)=true/\ (keeps_local(strlit "written")YkE&&nobind(strlit "written")YkE=true) /\ (keeps_local(strlit "set_for")YkE&&nobind(strlit "set_for")YkE=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YfjZ {F}(s e:state 64 F)written second name tab:Yjf s written second ->(tab=written \/tab=second) ->Ya s name tab ->YfjT s e(Var Local name).
Proof.
intros(hp&a&b&Ptr&Al&Max&Gr)InTab Named.
assert(I:exists ar,List.In(auth_row tab ar)[auth_row written a;auth_row second b]).
{ destruct InTab as[->| ->];[exists a;now left|exists b;right;now left]. }
destruct I as(ar&Member);pose proof(proj1(proj1 Gr _ Member))as Ready.
pose proof Ready as(Base&_&_&Contents).
exists tab,tab;split;[exact Base|split;[exact Named|]].
exists hp,ar;split;[exact Ptr|split;[exact Al|split;[exact Max|split;[exact Contents|]]]].
assert(A:Yau(Yur tab tab)(auth_row tab ar)).
{ intros d len c k(-> & ->)Seg;left;pose proof(proj1(Ydw s hp _ c k Ready Seg))as Low;change(w2n tab<=w2n c)in Low;lia. }
exact(proj1(YfV _ _)A tab(w2n tab-w2n tab)(conj eq_refl eq_refl)).
Qed.
Definition Yfja {F}(en:state 64 F):=forall gate written second site s xs,lreach YcL en YkE gate ->lreach YkE gate site s ->YfjY site=true ->YJ site(strlit "htab_set")xs ->w2n written+88<=w2n second ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->Yjf gate written second ->Yjf s written second.
Theorem Yfjb input ctxt s0 k en site s name key value e:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YcL en ->YfiK en ->Yfja en ->reached YcL en site s ->YJ site(strlit "htab_set")[Var Local name;key;value] ->Yfi5 site=false ->YfiF site=false ->(name=strlit "written" \/name=strlit "set_for") ->YfjT s e(Var Local name).
Proof.
intros D start Root Keys Carry Visit Here S R Names.
assert(M:YfjY site=true)by(destruct site;try contradiction;destruct Here as[-> ->];destruct Names as[->| ->];reflexivity).
destruct pair_local_scope as(Closed&KW&KS).
pose proof(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Root)as C.
pose proof(Yfi7 YfjY en s site Closed C Visit M)as Lex.
destruct(YfiM input ctxt s0 k en site s _ D Root Lex Here S R Keys)as(gate&tab&second&P&Path&Order&Pair&First&Second).
pose proof(Carry gate tab second site s _ P Path M Here Order First Second Pair)as Live.
destruct Names as[->| ->].
- apply(YfjZ s e tab second _ tab Live(or_introl eq_refl));unfold Ya;rewrite(YjI _ _ _ _ _ KW Path);exact First.
- apply(YfjZ s e tab second _ second Live(or_intror eq_refl));unfold Ya;rewrite(YjI _ _ _ _ _ KS Path);exact Second.
Qed.
Lemma Yfjc site x key value:YJ site(strlit "htab_set")[x;key;value] ->YfjY site=true ->exists name,x=Var Local name/\(name=strlit "written" \/name=strlit "set_for").
Proof.
destruct site;cbn[YJ];try contradiction;intros[-> ->];destruct x;try discriminate;match goal with|- context[Var ?sc _]=>destruct sc end;try discriminate;cbn[YfjY];intros P;apply andb_true_iff in P as(_&N);apply orb_true_iff in N;eexists;split;first[reflexivity|destruct N as[N|N];apply bool_decide_spec in N;auto].
Qed.
End QbJY.
Module QbJZ.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import QN QT QJ QQ Qac Qab Qbo QdF Qb12 QaQ Qad Qae Qmv Qb1Z Qeu QU Qaa QaM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QyN Qbk QT1 QrV Qbj Qbe Qr7 Qap.
Import SiteTracker.
Lemma Yfjd {F}(s t:state 64 F)r:mapped s ->evaluate(Ybpe,s)=(r,t) ->YaX r ->exists b ls rt val z last,QJ.entry_call s(strlit "alloc")[Const(n2w 24)]b ls rt/\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ let mid:=set_var(strlit "code")val(set_locals(locals s)z)in lchild Ybpe s first_tail mid/\ evaluate(first_tail,mid)=(r,last) /\Yj t=Yj last.
Proof.
intros M E Flow;unfold Ybpe in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s(strlit "alloc")[Const(n2w 24)]b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]z]eqn:B in E;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Sh in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in Sh as(S&T);apply bool_decide_spec in S,T.
destruct(evaluate(first_tail,_))as[o last]eqn:Rest in E;injection E as<- <-.
exists b,ls,rt,v,z,last;split;[exact Enter|split;[exact B|split;[eapply l_cont;eassumption|split;[exact Rest|reflexivity]]]].
- injection E as<- <-;destruct(YcD s z _ _ _ _ _ _(proj1 M)(proj1 create_facts)Enter B Flow)as[w Bad];discriminate.
Qed.
Lemma Yfje {F}(s t:state 64 F)r:mapped s ->evaluate(copy_tail,s)=(r,t) ->YaX r ->exists b ls rt v z mid,QJ.entry_call s(strlit "memcpy")copy_args b ls rt/\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\Yj mid=Yj z/\ evaluate(Ybpb,s)=(None,mid) /\evaluate(YXC,mid)=(r,t).
Proof.
intros M E Flow;unfold copy_tail in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Ybpb,s))as[o mid]eqn:C in E.
assert(Out:YaX o)by(destruct o;[injection E as<- <-;exact Flow|exact I]).
pose proof C as Run;unfold Ybpb in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|injection Run as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|injection Run as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in Run;[injection Run as<- <-;contradiction|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call s(strlit "memcpy")copy_args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]z]eqn:B in Run;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|];injection Run as<- <-.
exists b,ls,rt,v,z,(set_locals(locals s)z);exact(conj Enter(conj B(conj eq_refl(conj C E)))).
- injection Run as<- <-;destruct(YcD s z _ _ _ _ _ _(proj1 M)(proj1(proj2 create_facts))Enter B Out)as[w Bad];discriminate.
Qed.
Lemma Yfjf {F}(s t:state 64 F)dst i n tail r:mapped s ->Ya s YYA dst ->i<3 ->w2n dst+23<=dimword 64 ->evaluate(Seq(prefix_byte i n)tail,s)=(r,t) ->YaX r ->exists u,evaluate(prefix_byte i n,s)=(None,u) /\evaluate(tail,u)=(r,t) /\ locals u=locals s/\globals u=globals s/\Yeh s u(w2n dst)23.
Proof.
intros M D Off Fit E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(prefix_byte i n,s))as[o u]eqn:B in E.
assert(Out:YaX o)by(destruct o;[injection E as<- <-;exact Flow|exact I]).
assert(Done:o=None).
{ destruct o as[[| | | |rv|tag ex|evt]|];try contradiction;try reflexivity.
- exfalso;exact(QT1.Ydp3 _ _ _ _ _ B).
- change(tag=strlit "EvmErr")in Out;subst tag;exfalso.
exact(Ylq _(YkU 0) (prefix_byte i n)eq_refl s u _(proj1 M)B). }
subst o.
assert(Addr:eval s(Ybpa i)=Some(ValWord(dst+n2w i)%w)).
{ unfold Ybpa;destruct(N.eqb_spec i 0)as[->|Nz];[rewrite(proj1 WORD_ADD_0);exact D|exact(Ybj _ _ _ _ D)]. }
exists u;split;[exact B|split;[exact E|]].
apply(YG3(Ybpa i) (Const(n2w n))s u(dst+n2w i)%w(w2n dst)23 Addr);[rewrite Yq by lia;lia|exact B].
Qed.
Lemma Yfjg {F}(s t:state 64 F)dst:mapped s ->Ya s YYA dst ->w2n dst+23<=dimword 64 ->evaluate(Ybpb,s)=(None,t) ->locals t=locals s/\globals t=globals s/\Yeh s t(w2n dst)23.
Proof.
intros M D Room Run;destruct(Ydh s t None _ _ Run)as(b&ls&rt&ret&z& (vs&Args&Look&_) &Body&Frame&Loc).
change(extra.OPT_MMAP(eval s)[increment YYA(n2w 3);panLang.Load One(increment(strlit "auth")(n2w 32));Const(n2w 20)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite(Ybj s _ dst _ D)in Args.
destruct(eval s(panLang.Load One(increment(strlit "auth")(n2w 32))))as[v|]in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),(proj2 scan_code_lookup)in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Addr:w2n(dst+n2w 3)%w=w2n dst+3)by(rewrite Yq by lia;reflexivity).
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(YYC en z(dst+n2w 3)%w 20 ret eq_refl eq_refl ltac:(reflexivity)ltac:(lia)Body)as Cells;pose proof(YOW en z _(proj1 M)Body)as Globals end.
split;[exact Loc|split;[exact(eq_trans(f_equal(@globals _ _)Frame)Globals)|]].
intros a Away;change(memory(Yj t)a=memory s a);rewrite Frame;apply Cells;lia.
Qed.
Theorem Yfjh {F}(s t:state 64 F)hp r:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Ybpe,s)=(r,t) ->YaX r ->exists mid last,lreach Ybpe s YXC mid/\Ya mid YYA hp/\ evaluate(YXC,mid)=(r,last) /\Yj t=Yj last/\ Yn mid(Yac hp(n2w 24)) /\w2n hp+24<=w2n(Yac hp(n2w 24))<=w2n Yy/\ (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals mid)k=FLOOKUP(globals s)k) /\ memaddrs mid=memaddrs s/\be mid=be s/\Yeh s mid(w2n hp)23.
Proof.
intros M H Max Eval Flow.
destruct(Yfjd s t r M Eval Flow)as(b&ls&rt&val&z&last&En&Alloc&Edge&Tail&End).
destruct(YejW s z _ b ls rt val(proj1 M)En Alloc)as(dst&nb&Hd&Arg& -> &Mem&Dom&Byte&Code&Keys&Top&Fit&Cap).
pose proof(eq_trans(eq_sym H)Hd)as E;injection E as<-;injection Arg as N;subst nb.
specialize(Fit Max);change(w2n(n2w 24:word 64))with 24 in Fit.
assert(Room:w2n hp+23<=dimword 64)by(pose proof(w2n_lt(Yac hp(n2w 24)));lia).
set(entry:=set_var YYA(ValWord hp)(set_locals(locals s)z))in*.
pose proof(lrs _ _ _ _ _ _(lr0 _ _)Edge)as Lex.
pose proof(Y8 _ _ _ _ Lex)as Path.
change(reached Ybpe s first_tail entry)in Path.
assert(Dst:Ya entry YYA hp)by(unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yfjf entry last hp 0 239 Ybpd r(path_mapped _ _ _ _ M Path)Dst ltac:(lia)Room Tail Flow)as(u0&B0&R0&L0&G0&F0).
pose proof(reached_child _ _ _ _ _ _ Path(seq_right_run _ _ _ _ B0))as P0.
assert(D0:Ya u0 YYA hp)by(unfold Ya;rewrite L0;exact Dst).
destruct(Yfjf u0 last hp 1 1 Ybpc r(path_mapped _ _ _ _ M P0)D0 ltac:(lia)Room R0 Flow)as(u1&B1&R1&L1&G1&F1).
pose proof(reached_child _ _ _ _ _ _ P0(seq_right_run _ _ _ _ B1))as P1.
assert(D1:Ya u1 YYA hp)by(unfold Ya;rewrite L1;exact D0).
destruct(Yfjf u1 last hp 2 0 copy_tail r(path_mapped _ _ _ _ M P1)D1 ltac:(lia)Room R1 Flow)as(u2&B2&R2&L2&G2&F2).
pose proof(reached_child _ _ _ _ _ _ P1(seq_right_run _ _ _ _ B2))as P2.
assert(D2:Ya u2 YYA hp)by(unfold Ya;rewrite L2;exact D1).
pose proof(path_mapped _ _ _ _ M P2)as Mu.
destruct(Yfje u2 last r Mu R2 Flow)as(p&loc&sh&v&fin&mid&Call&Copy&Fr&Copied&Rest).
pose proof(reached_child _ _ _ _ _ _ P2(seq_right_run _ _ _ _ Copied))as Reached.
destruct(Yfjg u2 mid hp Mu D2 Room Copied)as(L&G&Fcopy).
assert(Named:Ya mid YYA hp)by(unfold Ya;rewrite L;exact D2).
assert(Gl:globals mid=globals z)by(rewrite G,G2,G1,G0;reflexivity).
pose proof(reached_byte_order _ _ _ _ Reached)as Order.
exists mid,last;split;[exact(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _ Lex(l_seqr _ _ _ _ B0))(l_seqr _ _ _ _ B1))(l_seqr _ _ _ _ B2))(l_seqr _ _ _ _ Copied))|split;[exact Named|split;[exact Rest|split;[exact End|]]]].
split;[unfold Yn;rewrite Gl;exact Top|split;[exact(conj Fit Cap)|]].
split;[intros;rewrite Gl;auto|split;[rewrite(proj2(path_mapped _ _ _ _ M Reached)),(proj2 M);reflexivity|split;[exact Order|]]].
intros a Away;rewrite(Fcopy a Away),(F2 a Away),(F1 a Away),(F0 a Away);exact(f_equal(fun m=>m a)Mem).
Qed.
Import QtS QfO Qht.
Theorem Yfji {F}(s t:state 64 F)r bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbA u msg in mapped s ->scan s ->owns fence(w2n first-w2n fence) ->evaluate(Ybpe,s)=(r,t) ->YaX r ->exists hp mid last,Yn s hp/\lreach Ybpe s YXC mid/\ Ya mid YYA hp/\evaluate(YXC,mid)=(r,last) /\Yj t=Yj last/\scan mid/\ Yn mid(Yac hp(n2w 24)) /\w2n hp+24<=w2n(Yac hp(n2w 24))<=w2n Yy/\ Yeh s mid(w2n hp)23/\ (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals mid)k=FLOOKUP(globals s)k).
Proof.
intros scan M Gr Own E Out;pose proof(proj1(proj1 Gr))as(hp&os&fs&ws0&Ptr&A&Cap&_).
destruct(Yfjh s t hp r M Ptr Cap E Out)as(mid&last&At&Dst&Tail&Frame&Top&Size&Names&Dom&Byte&Mem).
exists hp,mid,last;split;[exact Ptr|split;[exact At|split;[exact Dst|split;[exact Tail|split;[exact Frame|]]]]].
split;[|exact(conj Top(conj Size(conj Mem Names)))].
refine(Yene s mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns hp _ 48 ltac:(lia)ltac:(lia)ltac:(lia)M(proj1 Gr)(proj2 Gr)Own Ptr Top(YmB _ _)ltac:(lia)_ Dom Byte _).
- intros k InK;apply Names;destruct InK as[<-|[<-|[<-|[<-|[]]]]];discriminate.
- intros a Fit _;exact(Mem a(or_introl Fit)).
Qed.
End QbJZ.
Module QXd.
Import Qas.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qae Qa0 Qdq QaT Qbm QZ QQ QJ Qab Qac QU QT QN QpZ.
Open Scope N_scope.
Import Qkv QdO QGd.
Import alignment.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import QBC Qaws Qawu QVv QUI Qcq Qab.
Import Parameters SourceSemantics.
Import QaQ Qawx QfO QtS Qht.
Import QbIi Ql4 QbIj QyN QbX QlD.
Import asm.
Import panLang.
Import Q4I QbIh Qap.
Import extra.
Import QQs QbJ4 Qmv QbJ6 QEs QbJ8 QbJ9 Qbo QaU.
Local Opaque evaluate Yi.
Definition Yg9:prog 64:=match YkE with Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq loop _)))=>loop|_=>Skip end.
Definition Yfjj n:exp 64:=panLang.Load One(increment(strlit "te")(n2w n)).
Example authorization_loop_shape:YkE=Dec(strlit "auths")One(Yfjj 144)(Dec(strlit "n")One(Yfjj 152)(Dec(strlit "i")One(Const(n2w 0)) (Seq Yg9(panLang.Return(Const(n2w 0)))))).
Proof. reflexivity. Qed.
Local Opaque Yg9.
Theorem Yfjk {F}(s t:state 64 F)raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:let scan:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns/\YbA u msg in mapped s ->scan s ->owns fence(w2n first-w2n fence) ->eval s Yfhy=Some(ValWord msg) ->Ytl s msg bs ->evaluate(YcL,s)=(YdZ raised ret,t) ->exists written second stop head last te ben auths count r,Yn s written/\sourceBase<=w2n written/\w2n written+88<=w2n second/\ YCT head YnM written 20 24 second/\Yzs head second stop 20 24/\scan head/\YU7 s head written/\ reached YcL s Yg9 head/\evaluate(Yg9,head)=(r,last) /\YaX r/\clock t<=clock last/\Yj t=Yj last/\ Yl s msg 8=Word te/\Yl s msg 0=Word ben/\Yl head te 144=Word auths/\Yl head te 152=Word count/\ Ya head(strlit "written")written/\Ya head(strlit "set_for")second/\ Ya head(strlit "msg")msg/\Ya head(strlit "te")te/\Ya head(strlit "benv")ben/\ Ya head(strlit "auths")auths/\Ya head(strlit "n")count/\Ya head(strlit "i")(n2w 0).
Proof.
intros scan M Gr Own Rd Rec Run.
destruct(YfiI YcL s s t raised ret bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns M Gr Own Rd Rec(reached_root _ _)Run)as(tab&second&stop&gate&outer&te&ben&H&Base&Order&St&New&Sg&Fg&Site&Tail&Frame&Tv&Bv&W&Sf&Lm&Lt&Lb).
rewrite authorization_loop_shape in Site,Tail.
destruct(Yfi0 _ _ _ _ _ _ _ _ _ Site Tail)as(auths&u&ReadA&At1&R1&F1).
destruct(Yfi0 _ _ _ _ _ _ _ _ _ At1 R1)as(count&v&ReadN&At2&R2&F2).
destruct(Yfi0 _ _ _ _ _ _ _ _ _ At2 R2)as(i&last&I&At3&R3&F3).
injection I as<-.
match type of R3 with evaluate(_,?x)=_=>set(head:=x)in*end.
assert(At:reached YcL s Yg9 head)by(eapply reached_child;[exact At3|apply seq_left_run]).
rewrite evaluate_eqn in R3;cbn[evaluate_body]in R3;rewrite fix_clock_evaluate in R3.
destruct(evaluate(Yg9,head))as[r z]eqn:E.
assert(Exit:YaX r/\Yj t=Yj z).
{ destruct r as[r|];[injection R3 as -> <-;destruct raised;split;first[reflexivity|exact Logic.I|congruence]|].
rewrite evaluate_eqn in R3;cbn[evaluate_body eval]in R3;destruct(_<=? _)in R3;[|destruct raised;discriminate R3].
injection R3 as _<-;split;[exact Logic.I|rewrite Frame,F1,F2,F3;reflexivity]. }
destruct Exit as(Flow&Finish).
assert(Time:clock t<=clock z)by(pose proof(YaP _ _ _ _ At)as T;rewrite Run,E in T;exact T).
destruct(YKx _ _ _ _ ReadA)as(a&La&A);change(Ya gate(strlit "te")a)in La;unfold Ya in La,Lt;rewrite Lt in La;injection La as<-.
destruct(YKx _ _ _ _ ReadN)as(a&La&Nn);unfold Ya in La;cbn[set_var set_locals locals]in La;rewrite FLOOKUP_UPDATE,Lt in La;injection La as<-.
assert(Sh:scan head)by(exact(Yz2 gate head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns(path_mapped _ _ _ _ M Site)eq_refl eq_refl eq_refl eq_refl Own Sg)).
exists tab,second,stop,head,z,te,ben,auths,count,r.
split;[exact H|split;[exact Base|split;[exact Order|split;[exact St|split;[exact New|split;[exact Sh|split;[exact Fg|]]]]]]].
split;[exact At|split;[exact E|split;[exact Flow|split;[exact Time|split;[exact Finish|split;[exact Tv|split;[exact Bv|split;[exact A|split;[exact Nn|]]]]]]]]].
unfold Ya in*;unfold head;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;assumption||reflexivity.
Qed.
End QXd.
Module QbJa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdx QJ.
Open Scope N_scope.
Import QN QT QcK.
Local Opaque evaluate Yi guestAst.
Import QyN.
Import QpI SiteTracker.
Definition Yfjl(f:funname):bool:=existsb(fun g=>bool_decide(f=g)) (List.map strlit["recover_authority";"warm_address";"validate_authorization_checks";"account_exists";
"charge_state_gas";"charge_gas";"htab_set";"get_pre_state_account";"get_code";"set_code";"increment_nonce"]).
End QbJa.
Module QbJb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdx QG QJ.
Open Scope N_scope.
Import QN QT QcK.
Local Opaque evaluate Yi guestAst.
Import QyN.
Import QbW.
Definition Yfjm:prog 64:=Call(Some(None,None))(strlit "htab_set") [Var Local(strlit "set_for");Var Local(strlit "authority");Const(n2w 1)].
Example publisher_parent:Yq5 Ybpf(Seq Yfjm Ybpe).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yfjn {F}(start s:state 64 F)q:code start=Yi ->reached QG.entry_call start q s ->Ybpf q=true ->q=Ybpe.
Proof.
intros C At Pass;destruct(YkM _ _ _ _ _ publisher_parent C At Pass)as(u&Site&Child).
inversion Child;subst;try reflexivity;discriminate Pass.
Qed.
End QbJb.
Module QbJc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyN Qbf Qae QnC QG QY QJ Qaq SiteTracker Qe0 QF4 Qb1Z QQ QT Qac.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QKD Qmv Qat Qa9.
Import QbJX QbJZ QbJa QbJb Qdb Qf5 Qdx Qfz QpI Qaj Qab.
Definition Yfjo(q:prog 64):=Ybpf q||YmL q.
Definition Yfjp f:=Yfjl f||arithmetic_reader 8 f.
Lemma Y1T {F}(s t:state 64 F)written second:w2n written<=w2n second ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Yjf s written second ->Yjf t written second.
Proof.
intros Order Data Dom Byte Pair;pose proof Pair as(hp&a&b&H&A&Cap&_).
assert(G:globals t=globals s)by exact(f_equal snd Data).
assert(Top:Yn t hp)by(unfold Yn;rewrite G;exact H).
exact(Ywj s t written second hp hp Pair H Top A ltac:(lia)Dom Byte(fun c _ _=>f_equal(fun m=>m c)(f_equal fst Data))Order).
Qed.
Lemma Yfjq {F}(start en:state 64 F)root written second:mapped start ->reached QG.entry_call start root en ->w2n written<=w2n second ->let P:=fun t:state 64 F=>Yjf t written second in(forall site f xs,Yfjl f=true ->YJ site f xs ->Yhc root en P site f xs) -> (forall q,Yfjo q=true ->ProofBatch0063.Qfz.Yyn root en P q) /\ (forall q f args,Yfjp f=true ->YJ q f args ->Yhc root en P q f args).
Proof.
intros M At Order P Writers;pose proof(path_mapped _ _ _ _ M At)as Mg;split.
- intros q Leaf x o t Lex Live Run Flow;pose proof(Y8 _ _ _ _ Lex)as Visit;pose proof(path_mapped _ _ _ _ Mg Visit)as Mx.
apply orb_true_iff in Leaf as[Code|Pure].
+pose proof(Yfjn start x q(proj1 M)(reached_trans _ _ _ _ _ _ At Visit)Code)as ->.
pose proof Live as(hp&a&b&H&Al&Max&_).
destruct(Yfjh x t hp o Mx H Max Run Flow)as(mid&last&Sub&Name&Pub&End&Top&Size&_&Dom&Byte&Mem).
assert(Lm:P mid).
{ apply(Ywj x mid written second hp _ Live H Top(YmB _ _)ltac:(lia)Dom Byte);[intros;apply Mem;left;lia|lia]. }
pose proof(Yqu _ _ _ _ _ _ Lex Sub)as Within.
assert(Final:P last).
{ refine(YEx YXC mid P(fun _=>false)Yfjl(path_mapped _ _ _ _ Mx(Y8 _ _ _ _ Sub)) (fun x y _=>Y1T x y written second ltac:(lia))_ _ _ o last Lm Pub Flow).
- intros p Bad;discriminate Bad.
- intros p f args Write Call u body loc sh r v V Inv Enter E Out;exact(Writers p f args Write Call u body loc sh r v(Yqu _ _ _ _ _ _ Within V)Inv Enter E Out).
- vm_compute;reflexivity.
}
exact(Y1T last t written second ltac:(lia)(f_equal(@Yx _)End) (f_equal(@memaddrs _ _)End)(f_equal(@be _ _)End)Final).
+destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(Y1T x t written second ltac:(lia)(YdJ no_reads Yh3 q Pure x t o(proj1 Mx)Run)D B Live).
- intros q f args Allow Call;apply orb_true_iff in Allow as[Write|Read];[exact(Writers q f args Write Call)|].
intros x body ls rt r z Lex Live(vs&Args&Look&_)Run _;pose proof(Ydb _ _ _ _(proj1 Mg)Lex)as C.
rewrite C in Look;destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(Y1T x z written second ltac:(lia)(Yb3 8 f Read _ _ _ _ Look(set_locals ls(dec_clock x))z r C Run)D B Live).
Qed.
End QbJc.
Module QbJd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyN QnC QJ SiteTracker Qe0 QF4 Qb1Z QT.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import Qmv Qat Qa9.
Import QbJX Qdx Qab Qw3 QHK Qag QpI.
Example charge_heap_check:forallb(entry_ok(strlit "heap_ptr")fee_member)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
End QbJd.
Module QbJe.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QKD Qat Qa9 Qmv Qad Qae QQ QJ Qjy QaV Q8O Qav QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qab QN QJ.
Import lemmas.
Import QaT Qca.
Import Q9z QbH Qci Qlc QaI Qce Qaq Qme Qe3 Qfd QaS Qav Qfz SiteTracker Qac QJ.
Example recovery_frontier_checks:check_marks[]Ylz=true/\ Yg8 Ylz=true/\ excludes_site Ynb Yno Ylz=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yfjr {F}(s t:state 64 F)hp out:code s=Yi ->base_addr s=n2w sourceBase ->Yn s hp ->sourceBase<=w2n hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(Ylz,s)=(out,t) ->Yb2c out ->exists top,Yn t top/\ aligned 3 top/\ w2n hp<=w2n top<=w2n Yy.
Proof.
intros C Base H Low A Cap Run Resume.
destruct recovery_frontier_checks as(Marks&Pure&No).
assert(Init:YgZ s).
{ exists hp;split;[exact H|split;[exact Low|split;[exact Cap|exact A]]]. }
assert(Rel:YXK Ylz s 0).
{ apply(Yb2p Ylz s C Marks);intros lower Old key sh tail st Visit Bound.
exact(YbLe Ylz s lower C Base Old Init Pure _ st Visit eq_refl Bound). }
destruct(YxZ Ylz s 0 C Base Rel(Ylz,s) (reached_root _ _)Pure _ t Run Resume(N.le_0_l _)Init)as(top&Top&_&_&Al).
assert(Floor:YaJ(w2n hp)(globals s))by(exists hp;split;[exact H|lia]).
destruct(YGM _ _ _ _ _ C Marks Pure No Floor Run Resume)as(h&Ptr&Size).
rewrite Top in Ptr;injection Ptr as<-;exists top;auto.
Qed.
Definition Yfjs {F} root(gate:state 64 F)site xs written second:=forall u b ls rt out t hp,lreach root gate site u ->QJ.entry_call u(strlit "recover_authority")xs b ls rt ->Yjf u written second ->Yn u hp ->evaluate(b,set_locals ls(dec_clock u))=(out,t) ->Yah out ->forall cell,w2n written<=w2n cell ->w2n cell+8<=w2n hp ->memory t cell=memory u cell.
Theorem Yfjt {F} root(gate:state 64 F)site xs written second:mapped gate ->base_addr gate=n2w sourceBase ->w2n written<=w2n second ->Yfjs root gate site xs written second ->Yhc root gate(fun t=>Yjf t written second)site(strlit "recover_authority")xs.
Proof.
intros M Base Order Cells u b ls rt out t Path Pair Enter Run Good.
pose proof(Y8 _ _ _ _ Path)as At.
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id.
change(b=Ylz)in Id;subst b.
pose proof Pair as(hp&a&d&H&A&Cap&Group).
pose proof(proj1(proj1(proj1 Group _(or_introl eq_refl))))as BaseW.
change(sourceBase<=w2n written)in BaseW.
pose proof(Yv7 u written second hp Pair H)as Floor.
assert(Res:Yb2c out)by(destruct out as[[| | | |v|tag err|event]|];cbn in*;tauto).
destruct(Yfjr(set_locals ls(dec_clock u))t hp out(proj1 Mu) (eq_trans(YR6 _ _ _ _ At)Base)H ltac:(lia)A Cap Run Res)as(top&Top&Al&Size).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(Ywj u t written second hp top Pair H Top Al Size D B(Cells u _ ls rt out t hp Path Enter Pair H Run Good)Order).
Qed.
End QbJe.
Module QbJf.
Import Qas.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics Parameters.
Import Qmv Qat Qa9 Qau Qae Qad.
Open Scope N_scope.
Import QT QU QJ QhP QQ QcH.
Definition Yk7(owns:word 64->N->Prop) (key b:word 64)n:=owns b n \/ (b=key/\ n=24).
Theorem Yfju {F}(s t:state 64 F)hp owns prefix row suffix key value ret:Yeq s hp(Yk7 owns key)(prefix++row::suffix) ->List.NoDup(map Yo(prefix++row::suffix)) -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->88<=w2n key ->w2n key+24<=w2n hp ->Yaw row=20 -> (forall a,YcI key 20 a ->YD key 24 a) ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")(Yo row) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop new,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yeq t stop(Yk7 owns key)(prefix++Yd7 row new::suffix) /\ forall b n a,Yop(Yk7 owns key)(prefix++suffix)b n ->YD b n a ->memory t a=memory s a.
Proof.
intros Group Unique Bounds Base Room Width Query Hp Al Cap M Tab K V Run.
apply(Ycy7 s t hp(Yk7 owns key)prefix row suffix key value ret Group Unique).
- intros b n[Owned|(-> & ->)];[exact(Bounds b n Owned)|lia].
- intros cell Q;exists key,24;split;[left;right;auto|apply Query;rewrite<-Width;exact Q].
- rewrite Width;pose proof(w2n_lt hp);lia.
- exact Hp.
- exact Al.
- exact Cap.
- exact M.
- exact Tab.
- exact K.
- exact V.
- exact Run.
Qed.
End QbJf.
Module QbJg.
Import Qas.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics Parameters.
Import Qmv Qat QdY Qa9 Qau Qae Qad.
Open Scope N_scope.
Import QT QU QJ QQ QcH.
Import QbJf QKD.
Theorem Yfjv {F}(s t:state 64 F)hp owns row peer key value ret:Yeq s hp owns[row;peer] ->Yo row<>Yo peer -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->88<=w2n key ->w2n key+24<=w2n hp ->Yaw row=20 -> (forall b n,YV row b n ->YU key 24 b n) -> (forall a,YcI key 20 a ->YD key 24 a) ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")(Yo row) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists top a,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ Yeq t top owns[Yd7 row a;peer] /\ forall b n c,Yop owns[peer]b n ->YD b n c ->memory t c=memory s c.
Proof.
intros(Items&Apart)Ne Bounds Low High Width KeySafe Query Hp Al Cap M Tab K V Run.
set(Y:=Yop owns[peer]).
destruct(Items row(or_introl eq_refl))as(R&Safe).
destruct(Items peer(or_intror(or_introl eq_refl)))as(P&PSafe).
assert(PeerFit:forall b n,YV peer b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n Seg;destruct P as(B&_&S&Ct);exact(Yh1 _ _ _ _ _ _ Ct B S b n Seg). }
assert(YFit:forall b n,Y b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n[O|(p& [<-|[]] &S)];[exact(Bounds b n O)|exact(PeerFit b n S)]. }
assert(Single:Yeq s hp(Yk7 Y key) [row]).
{ split;[|intros p q[<-|[]][<-|[]]N;contradiction].
intros p[<-|[]];split;[exact R|];intros b n c k[[O|(p& [<-|[]] &S)]|(-> & ->)]C.
- exact(Safe b n c k O C).
- exact(Apart row peer(or_introl eq_refl)(or_intror(or_introl eq_refl))Ne b n c k S C).
- exact(KeySafe c k C). }
destruct(Yfju s t hp Y[]row[]key value ret Single ltac:(constructor;[intros[]|constructor])YFit Low High Width Query Hp Al Cap M Tab K V Run)as(top&a&Top&AlTop&Span&G&Keep).
assert(Frame:forall b n c,Y b n ->YD b n c ->memory t c=memory s c).
{ intros b n c O C;exact(Keep b n c(or_introl(or_introl O))C). }
destruct(proj1 G _(or_introl eq_refl))as(New&NewTableApart).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Pnew:YaB t top peer).
{ destruct P as(B&W&S&Ct);split;[exact B|split;[exact W|split;[exact S|]]].
refine(Ygu s t hp top _ _ _(table_lanes peer)_ Ct(proj1 Span)W eq_refl D Byte _).
intros b n c Seg C;apply(Frame b n c);[right;exists peer;exact(conj(or_introl eq_refl)Seg)|exact C]. }
assert(Cross:Yau(YV peer)(Yd7 row a)).
{ intros b n c k S C;apply(NewTableApart b n c k);[left;right;exists peer;exact(conj(or_introl eq_refl)S)|exact C]. }
exists top,a;split;[exact Top|split;[exact AlTop|split;[exact Span|split;[|exact Frame]]]].
split.
- intros r[<-|[<-|[]]];[split;[exact New|]|exact(conj Pnew PSafe)].
intros b n c k O C;exact(NewTableApart b n c k(or_introl(or_introl O))C).
- intros p q[<-|[<-|[]]][<-|[<-|[]]]Different;try contradiction;[exact Cross|exact(YCx _ _ Cross)].
Qed.
Lemma Yfjw {F}(s:state 64 F)hp owns a b:Yeq s hp owns[a;b] ->Yeq s hp owns[b;a].
Proof. apply Ycxz;cbn;tauto. Qed.
Theorem Yfjx {F}(s t:state 64 F)hp(X extra:word 64->N->Prop)written second a b tab key ret:let kept:=fun base len=>X base len \/extra base len in Yeq s hp kept[auth_row written a;auth_row second b] -> (forall p k,kept p k ->88<=w2n p/\24<=k/\w2n p+k<=w2n hp) ->written<>second ->(tab=written \/tab=second) ->88<=w2n key ->w2n key+24<=w2n hp -> (forall row,YaB s hp row ->Yo row=tab ->forall p k,YV row p k ->YU key 24 p k) -> (forall c,YcI key 20 c ->YD key 24 c) ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")(n2w 1) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists top a1 b1,Yn t top/\aligned 3 top/\w2n hp<=w2n top<=w2n Yy/\ Yeq t top kept[auth_row written a1;auth_row second b1] /\ forall p k c,X p k ->YD p k c ->memory t c=memory s c.
Proof.
intros kept Gr Fits Ne[->| ->]Low High Away Query H Al Cap M Tab K V Run.
- destruct(Yfjv s t hp kept(auth_row written a)(auth_row second b)key(n2w 1)ret Gr Ne Fits Low High eq_refl(Away _(proj1(proj1 Gr _(or_introl eq_refl)))eq_refl)Query H Al Cap M Tab K V Run)as(top&a1&T&A&Bound&Pair&Frame).
exists top,a1,b;split;[exact T|split;[exact A|split;[exact Bound|split;[exact Pair|]]]].
intros p k c O C;exact(Frame p k c(or_introl(or_introl O))C).
- destruct(Yfjv s t hp kept(auth_row second b)(auth_row written a)key(n2w 1)ret(Yfjw _ _ _ _ _ Gr)ltac:(change(second<>written);congruence)Fits Low High eq_refl(Away _(proj1(proj1 Gr _(or_intror(or_introl eq_refl))))eq_refl)Query H Al Cap M Tab K V Run)as(top&b1&T&A&Bound&Pair&Frame).
exists top,a,b1;split;[exact T|split;[exact A|split;[exact Bound|split;[exact(Yfjw _ _ _ _ _ Pair)|]]]].
intros p k c O C;exact(Frame p k c(or_introl(or_introl O))C).
Qed.
End QbJg.
Module QbJh.
Import Qas.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics Parameters.
Import Qmv Qat Qa9.
Open Scope N_scope.
Import QT QU QJ QQ QG.
Import extra.
Import Qak QXd Qkl QeS Qc0 SiteTracker Qaq.
Definition Yfjy(name:mlstring):list(exp 64):= [Var Local name;Var Local(strlit "authority");Const(n2w 1)].
Example delegation_insert_sites:allcalls(strlit "htab_set")Yg9= [Yfjy(strlit "written");Yfjy(strlit "set_for")].
Proof. vm_compute;reflexivity. Qed.
Example delegation_table_locals:forallb(fun k=>keeps_local k Yg9&&nobind k Yg9) [strlit "written";strlit "set_for"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfjz {F}(head u:state 64 F)q args body ls rt written second:mapped head ->Ya head(strlit "written")written ->Ya head(strlit "set_for")second ->lreach Yg9 head q u ->YJ q(strlit "htab_set")args ->QJ.entry_call u(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock u)in body=Yh guestFn_htab_set/\ exists tab key,(tab=written \/tab=second) /\Ya u(strlit "authority")key/\ Ya call(strlit "t")tab/\Ya call(strlit "key")key/\Ya call(strlit "value")(n2w 1).
Proof.
intros M W S Lex Here(vs&Args&Look&Tick)call.
pose proof(Ydb _ _ _ _(proj1 M)Lex)as C.
pose proof(Yal _ _ _ _ _ _ _ _ _ C setter_decl Look)as ->;split;[reflexivity|].
rewrite C in Look;destruct(Y2u _ _ _ Look)as(tab&key&val& -> &T&K&V).
pose proof(Ygi _ _ _ _ _ _ Lex Here)as In;rewrite delegation_insert_sites in In.
assert(Slots:forall k,List.In k[strlit "written";strlit "set_for"] ->FLOOKUP(locals u)k=FLOOKUP(locals head)k).
{ intros k I;exact(YjI k _ _ _ _(proj1(forallb_forall _ _)delegation_table_locals k I)Lex). }
assert(Operands:forall name,args=Yfjy name ->Ya u name tab/\Ya u(strlit "authority")key/\val=n2w 1).
{ intros name ->.
destruct(mmap_nth _ _ _ 0%nat _ Args eq_refl)as(x& [= <-] &A).
destruct(mmap_nth _ _ _ 1%nat _ Args eq_refl)as(y& [= <-] &B).
destruct(mmap_nth _ _ _ 2%nat _ Args eq_refl)as(z& [= <-] &D).
injection D as Eq;exact(conj A(conj B(eq_sym Eq))). }
exists tab,key;destruct In as[Eq|[Eq|[]]];destruct(Operands _(eq_sym Eq))as(LocalTab&Auth& ->).
all:split;[|exact(conj Auth(conj T(conj K V)))].
- left;unfold Ya in W,LocalTab;rewrite(Slots _(or_introl eq_refl)),W in LocalTab;injection LocalTab as EqTab;exact(eq_sym EqTab).
- right;unfold Ya in S,LocalTab;rewrite(Slots _(or_intror(or_introl eq_refl))),S in LocalTab;injection LocalTab as EqTab;exact(eq_sym EqTab).
Qed.
End QbJh.
Module QbJi.
Import Qas.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics Parameters.
Import Qmv Qat QbV Qa9 Qau.
Open Scope N_scope.
Import QT QJ.
Import QcF QcC QZ.
Definition YyK {F}(s:state 64 F)tab:=let a:=table_arrays_at(YEc s tab)in w2n(array_order a)+(Yde a+1)*8.
Lemma Yfk0 {F}(s:state 64 F)hp row:YaB s hp row ->YyK s(Yo row)<=w2n hp.
Proof.
intros R;unfold YyK;rewrite(YrX s hp row(YaQ _ _ _ R)).
destruct R as(_&_&_&_&_&_&_&Bound&_);exact Bound.
Qed.
Lemma Yfk1 {F}(s t:state 64 F)tab:Yl t tab 48=Yl s tab 48 ->Yl t tab 80=Yl s tab 80 ->YyK t tab=YyK s tab.
Proof.
intros Ord Cap;unfold YyK,YEc,YQU;cbn[table_arrays_at array_order Yde array_half];now rewrite Ord,Cap.
Qed.
Lemma Yfk2 {F}(s:state 64 F)hp row key:YaB s hp row ->YyK s(Yo row)<=w2n key ->forall p k,YV row p k ->YU key 24 p k.
Proof.
intros R End p k Seg;unfold YyK in End;rewrite(YrX s hp row(YaQ _ _ _ R))in End.
assert(AtKey:YaB s key row).
{ destruct R as(Base&Width&Stride&Min&Ks&Ns&Ord&Size&Shape).
exact(conj Base(conj Width(conj Stride(conj Min(conj Ks(conj Ns(conj Ord(conj End Shape)))))))). }
right;exact(proj2(Ydw s key row p k AtKey Seg)).
Qed.
End QbJi.
Module QbJj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qam QhC Qdd QZ QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Qa7 Qax Qbg QaM.
Import panProps.
Import Ast.
Import Qa0Z QyP QQ QeM.
Definition Yfk3:=Op asm.Add[Var Local(strlit "arr");Panop Mul[Var Local(strlit "i");panLang.Const(n2w 16)];panLang.Const(n2w 8)]:exp 64.
Lemma Yfk4 {F}(s:state 64 F)arr idx:Ya s(strlit "arr")arr ->Ya s(strlit "i")idx ->eval s Yfk3=Some(ValWord(YmG arr idx+n2w 8)%w).
Proof.
intros A I;cbn[Yfk3 eval extra.OPT_MMAP];rewrite A,I;unfold YmG,Yg1.
change(Some(ValWord(arr+(idx*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+idx*n2w 16)+n2w 8)%w)).
rewrite(proj1 WORD_ADD_0),WORD_ADD_ASSOC;reflexivity.
Qed.
Lemma Yfk5 {F}(s t:state 64 F)arr idx p n width hi ret:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")idx ->Ya s(strlit "width")width ->descriptor s arr idx p n ->w2n p+w2n n<=hi ->hi<dimword 64 ->evaluate(Yh guestFn_tx_fixed_bytes,s)=(Some(panSem.Return ret),t) ->exists address,ret=ValWord address/\w2n p<=w2n address/\w2n address+w2n width<=hi.
Proof.
intros M A I Width(P&N)Fit High Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&fin&Args&Look&Call&Body& ->).
change(extra.OPT_MMAP(eval s)[panLang.Load One(indexed_address(strlit "arr")(strlit "i")16);panLang.Load One Yfk3]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(indexed_address(strlit "arr")(strlit "i")16)))as[v|]eqn:R in Args;[|discriminate Args].
destruct(eval s(panLang.Load One Yfk3))as[w|]eqn:S in Args;[injection Args as<-|discriminate Args].
destruct(YgT _ _ _ R)as(a& ->);destruct(YgT _ _ _ S)as(b& ->).
pose proof(YlY _ _ _ _(Yvy s _ _ _ _ 16 A I)R)as W;change(memory s(YmG arr idx)=panSem.Word a)in W;rewrite P in W;injection W as<-.
pose proof(YlY _ _ _ _(Yfk4 s arr idx A I)S)as W;rewrite N in W;injection W as<-.
rewrite(proj1 M)in Look;destruct(YaAl p n val hi(YaAk p n pc ls rt(dec_clock s)z val M Look Call)Fit High)as(flag&addr&size&total& -> &Low&Size&Pos&End&Range).
destruct(YPm _ _ _ _ _ _ _ Body)as(_&Next);destruct(YPm _ _ _ _ _ _ _ Next)as(G&Done).
lazymatch type of Done with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(It:FLOOKUP(locals en)(strlit "it")=Some(panSem.RStruct[ValWord flag;ValWord addr;ValWord size;ValWord total]))by(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Wi:Ya en(strlit "width")width)by(apply Yat;[discriminate|exact Width]).
pose proof(Yvs _ _ _ _ Done)as V;cbn[eval]in V;rewrite It in V;change(Some(ValWord addr)=Some ret)in V;injection V as<-.
cbn[eval]in G;rewrite It,Wi in G;cbn[ValWord word_cmp]in G;destruct(decide(size=width))as[->|Ne];[exists addr;auto|].
change(Some(ValWord(if negb(bool_decide(size=width))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G.
destruct(bool_decide(size=width))eqn:Z in G;[apply bool_decide_spec in Z;contradiction|discriminate G].
Qed.
Lemma Yfk6 {F}(s t:state 64 F)arr count lo hi j(tab:word 64)ret:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "width")(n2w 20) ->Yrp s arr count lo hi ->j<count ->hi+7<=w2n tab ->evaluate(Yh guestFn_tx_fixed_bytes,s)=(Some(panSem.Return ret),t) ->exists key,ret=ValWord key/\lo<=w2n key/\w2n key+27<=w2n tab.
Proof.
intros M A I W Rows J End Run;destruct(Rows j J)as(p&n&Row&L&_&Room).
destruct(Yfk5 s t arr _ p n(n2w 20)hi ret M A I W Row Room ltac:(pose proof(w2n_lt tab);lia)Run)as(k& -> &Low&Fit).
change(w2n(n2w 20:word 64))with 20 in Fit;exists k;repeat split;lia.
Qed.
End QbJj.
Module QbJk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT Qam QhC Qdd QZ QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Qa7 Qax QaM.
Import panProps.
Import Ast.
Import Qa0Z QyP QQ QeM QbJj.
Lemma Yfk7 {F}(s t:state 64 F)arr idx p n hi ret:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")idx ->descriptor s arr idx p n ->w2n p+w2n n<=hi ->hi<dimword 64 ->evaluate(Yh guestFn_tx_to_item,s)=(Some(panSem.Return ret),t) ->exists key,ret=ValWord key/\(key=n2w 0 \/w2n p<=w2n key/\w2n key+20<=hi).
Proof.
intros M A I(P&N)Fit High Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&fin&Args&Look&Call&Body& ->).
change(extra.OPT_MMAP(eval s)[panLang.Load One(indexed_address(strlit "arr")(strlit "i")16);panLang.Load One Yfk3]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(indexed_address(strlit "arr")(strlit "i")16)))as[v|]eqn:R in Args;[|discriminate Args].
destruct(eval s(panLang.Load One Yfk3))as[w|]eqn:S in Args;[injection Args as<-|discriminate Args].
destruct(YgT _ _ _ R)as(a& ->);destruct(YgT _ _ _ S)as(b& ->).
pose proof(YlY _ _ _ _(Yvy s _ _ _ _ 16 A I)R)as W;change(memory s(YmG arr idx)=panSem.Word a)in W;rewrite P in W;injection W as<-.
pose proof(YlY _ _ _ _(Yfk4 s arr idx A I)S)as W;rewrite N in W;injection W as<-.
rewrite(proj1 M)in Look;destruct(YaAl p n val hi(YaAk p n pc ls rt(dec_clock s)z val M Look Call)Fit High)as(flag&addr&size&total& -> &Low&Size&Pos&End&Range).
destruct(YPm _ _ _ _ _ _ _ Body)as(_&Next).
lazymatch type of Next with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(It:FLOOKUP(locals en)(strlit "it")=Some(panSem.RStruct[ValWord flag;ValWord addr;ValWord size;ValWord total]))by(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite(evaluate_eqn(Seq _ _))in Next;cbn[evaluate_body]in Next;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Next.
assert(Test:eval en(Cmp Equal(RField 2(Var Local(strlit "it")))(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(size=n2w 0)then n2w 1 else n2w 0))).
{ cbn[eval];rewrite It;reflexivity. }
cbn[evaluate_body]in Next;rewrite Test in Next.
destruct(bool_decide(size=n2w 0))eqn:Zero in Next;cbn[ValWord negb]in Next.
- rewrite(evaluate_eqn(panLang.Return _))in Next;cbn[evaluate_body eval]in Next;destruct(_<=?_)in Next;[injection Next as<- _|discriminate];exists(n2w 0);auto.
- rewrite(evaluate_eqn panLang.Skip)in Next;cbn[evaluate_body]in Next.
destruct(YPm _ _ _ _ _ _ _ Next)as(G&Done).
pose proof(Yvs _ _ _ _ Done)as V;cbn[eval]in V;rewrite It in V;change(Some(ValWord addr)=Some ret)in V;injection V as<-.
cbn[eval]in G;rewrite It in G;cbn[ValWord word_cmp]in G.
change(Some(ValWord(if negb(bool_decide(size=n2w 20))then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in G.
destruct(bool_decide(size=n2w 20))eqn:W in G;[apply bool_decide_spec in W;subst size|discriminate].
exists addr;split;[reflexivity|right;change(w2n(n2w 20:word 64))with 20 in*;lia].
Qed.
Theorem Yfk8 {F}(s t:state 64 F)arr count lo hi j(tab:word 64)ret p:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->Yrp s arr count lo hi ->j<count ->hi+7<=w2n tab -> (p=Yh guestFn_tx_to_item \/(p=Yh guestFn_tx_fixed_bytes/\Ya s(strlit "width")(n2w 20))) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists key,ret=ValWord key/\(key=n2w 0 \/lo<=w2n key/\w2n key+27<=w2n tab).
Proof.
intros M A I Rows J End[->|(-> &Width)]Run.
- destruct(Rows j J)as(ptr&n&Row&Low&_&Room).
destruct(Yfk7 s t arr _ ptr n hi ret M A I Row Room ltac:(pose proof(w2n_lt tab);lia)Run)as(key& -> & [Null|(L&Bound)]).
+exists key;auto.
+exists key;split;[reflexivity|right;lia].
- destruct(Yfk6 s t arr count lo hi j tab ret M A I Width Rows J End Run)as(key& -> &L&Bound);exists key;auto.
Qed.
End QbJk.
Module QbJl.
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
Import QG QJ Qav QaX QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb9.
Import ProtectedGlobal.
Import Qbd Qa3C Qak QgG Qdc.
Definition Yfk9:=Yh guestFn_check_transaction.
Definition YfkA(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "price" /\f=strlit "check_transaction")|_=>false end.
Example admission_after_record:forallb(cut_entry YiI YfkA YwV)(functions guestAst)=true/\ YfA YiI YfkA YwV QG.entry_call=true/\ YfA YiI YfkA YwV Ygv=false/\ forallb(YaD YfkA Qdc.writer_family)(functions guestAst)=true/\ excludes_site YfkA Qdc.writer_family Yup=true/\ forallb(YaD YfkA YRp)(functions guestAst)=true/\excludes_site YfkA YRp Yq9=true/\ YfkA Yaq=false/\YfkA(Seq Yq9 Ytm)=false/\YfkA Ygv=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QbJl.
Module QbJm.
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
Import QJ QaX QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal.
Import Qa3C Qdc Qef QiB Qbe.
Definition price_callees f:=existsb(fun k=>bool_decide(f=strlit k))["_rlp_validate_items_body";"acct_empty";"acct_new";"alloc";"calculate_blob_gas_price";"calculate_total_blob_gas";"check_transaction";"decode_account_from_leaf";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"fee_mul";"get_account";"get_account_optional";"get_code";"get_pre_state_account_optional";"heap_mark";"heap_release";"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"is_valid_delegation";"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"memcpy";"memeq";"memzero";"min";"mpt_fail";"mul64x64";"nlz32";"nodedb_lookup";"record_pre_state_read";"rlp_decode_fully";"rlp_fail";"rlp_item";"rlp_item_header";"rlp_item_total";"rlp_item_total_unchecked";"rlp_list_count";"rlp_list_to_slices";"rlp_read_length";"rlp_validate_items";"scratch_alloc";"scratch_mark";"scratch_release";"sk_make";"taylor_exponential";"trap_with";"trie_lookup";"trie_walk";"u256_add";"u256_add_carry";"u256_div";"u256_divmod";"u256_fits_word";"u256_from_word";"u256_is_zero";"u256_lt";"u256_mul";"u256_mul_full";"u256_sub";"u256_to_digits";"udivmod";"ws_account_leaf";"ws_get_account_optional";"ws_get_code"].
End QbJm.
Module QbJn.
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
Import QJ QN QT.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QYu.
Definition validated_tail:=match Yeg1 with Seq _(DecCall _ _ _ _ q)=>q|_=>Skip end.
End QbJn.
Module QbJo.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import QN QT QJ QaQ Qef.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qkl QhA QzT.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Definition YfkB f:=f=Yt1 \/f=block_reads \/f=transaction_code.
End QbJo.
Module QbJp.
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
Import QJ QaX QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal.
Import Qa3C Qak Qdc.
Definition YfkC:=match Yun with Seq _ q=>q|_=>Skip end.
Definition YfkD:=match YfkC with DecCall _ _ _ _ q=>q|_=>Skip end.
Import QaM.
End QbJp.
Module QbJq.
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
Import QJ QaX QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal.
Import Qa3C Qdc QbJl Qef QiB Qbe QaQ QgV QzT Qdt QhA Qkl QbJo.
Local Abbreviation setter:= (Yh guestFn_htab_set).
Definition YfkE {F}(en:state 64 F)bo off:=forall u field holder tab key t rv,reached Yfk9 en setter u ->YfkB field ->YF7 u field holder tab key ->evaluate(setter,u)=(Some(panSem.Return rv),t) ->memory t(bo+n2w off)%w=memory u(bo+n2w off)%w.
End QbJq.
Module QbJr.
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
Import QJ QaX QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal.
Import Qa3C Qdc Qef QiB Qbe QaQ QgV QzT QhA Qkl QbJp Qdt QbJo QbJq.
Local Abbreviation lookup:= (Yh guestFn_get_account).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Definition YfkF:=match YfkD with DecCall _ _ _ _ tail=>tail|_=>Skip end.
Definition lookup_table_frames {F}(en:state 64 F)bo off:=forall u field holder tab key t v,reached lookup en setter u ->YfkB field ->YF7 u field holder tab key ->evaluate(setter,u)=(Some(panSem.Return v),t) ->memory t(bo+n2w off)%w=memory u(bo+n2w off)%w.
End QbJr.
Module QbJs.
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
Import QG QJ QaX QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal.
Import Qa3C Qdc QaC.
Lemma YfkG {F} k sh f args tail(s t:state 64 F):evaluate(DecCall k sh f args tail,s)=(None,t) ->exists body ls rt v z last,QJ.entry_call s f args body ls rt/\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\ let ready:=set_var k v(set_locals(locals s)z)in child_run(DecCall k sh f args tail)s tail ready/\evaluate(tail,ready)=(None,last) /\t=YcX s last k.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate];destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C].
rewrite fix_clock_evaluate;destruct(evaluate(b,_))as[[r|]z]eqn:R;[destruct r|];try discriminate.
destruct(_&&_)%bool eqn:Sh;[|discriminate];apply andb_true_iff in Sh as[X Y];apply bool_decide_spec in X,Y.
destruct(evaluate(tail,_))as[o last]eqn:E;intros[= -> <-].
assert(Ent:QJ.entry_call s f args b ls rt)by(exists vs;auto).
do 6 eexists;split;[exact Ent|split;[exact R|split;[eapply continuation_run;eassumption|split;[exact E|reflexivity]]]].
Qed.
End QbJs.
Module QbJt.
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
Import QJ QaX QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ProtectedGlobal.
Import Qa3C Qdc.
Lemma YfkH {F} g x y(s t:state 64 F):evaluate(If g x y,s)=(None,t) -> (child_run(If g x y)s x s/\evaluate(x,s)=(None,t)) \/ (child_run(If g x y)s y s/\evaluate(y,s)=(None,t)).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[w]| | ]|]eqn:E;try discriminate.
pose proof(branch_run g x y s w E)as Edge;destruct(negb _)in Edge|-*;auto.
Qed.
End QbJt.
Module QbJu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT QN QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Qa7 Qbg QaM.
Import panProps.
Import Ast.
Import Qa0Z QVa QyP QQ QbJk Q1N Qa7X Qda.
Definition YfkI(fixed:bool):prog 64:=if fixed then YQj(strlit "tx_fixed_bytes")[loc "arr";loc "k";panLang.Const(n2w 20)]else YQj(strlit "tx_to_item")[loc "arr";loc "k"].
Definition YfkJ:=panLang.Store(increment(strlit "tx")(n2w 152))(loc "w"):prog 64.
Definition Y6m(p:prog 64):=match p with Seq(If _(panLang.Call _ f _) (panLang.Call _ g _))_=>bool_decide(f=strlit "tx_fixed_bytes") &&bool_decide(g=strlit "tx_to_item")|_=>false end.
Definition recipient_guard:=match prefix_target Y6m[]YxM with Some(Seq(If g _ _)_)=>g|_=>panLang.Const(n2w 0)end.
Definition YfkK:=If recipient_guard(YfkI true)(YfkI false).
Definition YfkL:=match prefix_target Y6m[]YxM with Some(Seq _(Seq _ q))=>q|_=>panLang.Skip end.
Local Opaque evaluate Yi guestAst YfkL.
Lemma YfkM:FLOOKUP Yi(strlit "tx_to_item")=Some([(strlit "arr",One);(strlit "i",One)],(Yh guestFn_tx_to_item,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YfkN {F}(s t:state 64 F) (fixed:bool)tx arr j count lo hi(tab:word 64):mapped s ->Ya s(strlit "tx")tx ->Ya s(strlit "arr")arr ->Ya s(strlit "k")(n2w j) ->Yrp s arr count lo hi ->j<count ->hi+7<=w2n tab ->evaluate(YfkI fixed,s)=(None,t) ->Ya t(strlit "tx")tx/\exists key,Ya t(strlit "w")key/\(key=n2w 0 \/lo<=w2n key/\w2n key+27<=w2n tab).
Proof.
intros M Tx A K Rows J End;destruct fixed;intro Run;destruct(YbFD _ _ _ _ Run)as(vs&pc&ls&sh&val&z&Args&L&Body& ->);cbn[extra.OPT_MMAP eval loc]in Args;rewrite A,K in Args;injection Args as<-.
all:split;[apply Yat;[discriminate|exact Tx]|].
- unfold lookup_code in L;rewrite(proj1 M),YadN in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Yfk8 en z arr count lo hi j tab val _ M ltac:(reflexivity)ltac:(reflexivity)Rows J End(or_intror(conj eq_refl eq_refl))Body)as(key& -> &Range).
exists key;exact(conj(YaS _ _ _)Range).
- unfold lookup_code in L.
rewrite(proj1 M),YfkM in L.
destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Yfk8 en z arr count lo hi j tab val _ M ltac:(reflexivity)ltac:(reflexivity)Rows J End(or_introl eq_refl)Body)as(key& -> &Range).
exists key;exact(conj(YaS _ _ _)Range).
Qed.
End QbJu.
Module QbJv.
Import alist.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM Qak QJ.
Local Opaque evaluate Yi.
Import QaC QaB Qaa QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 Qar QtU QbX.
Import Qa7X Q6Q Qa7Z Q1G QaQ Q0P Qo0 QaXd QaN QahR.
Lemma YfkO {F} (s t:state 64 F)tx hp fp sp:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n hp ->evaluate(YbCi,s)=(None,t) ->forall a,w2n a+8<=w2n tx+208 ->memory t a=memory s a.
Proof.
intros M P O Tx Fit E a Low.
destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&ret&mid&last&_&L&Call&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "decode_access_list")=Some([(strlit "p",One);(strlit "len",One)],(YbBc,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(YbCQ(set_locals ls(dec_clock s))mid _ hp fp sp M P O Call)as(Frame&p&n&ws& -> &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Tb:Ya bound(strlit "tx")tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
assert(Pair:FLOOKUP(locals bound)(strlit "acc")=Some(panSem.RStruct[ValWord p;ValWord n]))by(unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbCm _ _ _ _ _ Tb Pair Body)as(_&_&_&Clean).
change(memory last a=memory s a);rewrite(Clean a);try(intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia).
apply(Frame(Yjx a(memory s a)));[intros b ->;lia|reflexivity].
Qed.
Theorem YfkP {F}(s t:state 64 F)tx hp fp sp a:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s(strlit "tx")tx ->w2n tx+400<=w2n hp ->w2n a+8<=w2n tx+208 ->evaluate(YCk,s)=(None,t) ->exists next,YaH t next fp sp/\YbD next fp sp/\w2n hp<=w2n next/\memory t a=memory s a.
Proof.
intros M P O Tx Fit Low E;unfold YCk in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[test]| |]|]eqn:Cond in E;try discriminate E.
destruct(negb(bool_decide(test=n2w 0)))eqn:Take in E.
2:{ rewrite evaluate_eqn in E;injection E as<-;exists hp;auto 8 using N.le_refl. }
destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&ret&mid&last&_&L&Call&Body& ->).
rewrite(proj1 M)in L.
assert(Pre:QtU.framed(set_locals ls(dec_clock s))(set_locals ls(dec_clock s))hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(YbBy _ _ _ _ L _ _ _ _ _ _ _ Pre Call)as(_&_&Pm& (_&_&Below) &_).
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in*end.
assert(Tb:Ya bound(strlit "tx")tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tx).
pose proof(YI _(set_locals ls(dec_clock s))_ _ Call M)as Mb.
destruct(YbCn bound last _ _ _ _ Mb Pm O Tb Fit Body)as(p&n&ws&_&_&_&_&_&next&Ptr&Ord&Grow&_).
exists next;split;[exact Ptr|split;[exact Ord|split;[lia|]]].
change(memory last a=memory s a);rewrite(YfkO bound last _ _ _ _ Mb Pm O Tb Fit Body a Low).
apply Below;destruct O as(_&H&H' &_);lia.
Qed.
Lemma YfkQ {F}(s t:state 64 F)auth tx a hp fp sp:mapped s ->Ya s(strlit "tx")tx ->YaH s hp fp sp ->YbD hp fp sp ->w2n tx+400<=w2n hp ->w2n a+8<=w2n tx+208 ->evaluate((if auth:bool then YZz else YRk),s)=(None,t) ->exists next,YaH t next fp sp/\YbD next fp sp/\w2n hp<=w2n next/\memory t a=memory s a.
Proof.
intros M Tx P O Fit Low Run.
assert(Away:forall i,208<=i<400 ->a<>(tx+n2w i)%w)by(intros i R Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia).
destruct auth.
- destruct(YdWc s t(strlit "t")(n2w 4)YbCH Run)as[Tag| ->];[|exists hp;auto 8 using N.le_refl].
exact(YbD5 s t a tx M Tx Tag(Away 272 ltac:(lia))(Away 280 ltac:(lia))Run hp fp sp P O ltac:(lia)).
- destruct(YdWc s t(strlit "t")(n2w 3)(match YRk with If _ body _=>body|_=>Skip end)Run)as[Tag| ->];[|exists hp;auto 8 using N.le_refl].
exact(Ycq6 s t a tx M Tx Tag ltac:(intros;apply Away;lia)Run hp fp sp P O ltac:(lia)).
Qed.
Theorem YfkR {F}(s t:state 64 F)tx hp fp sp a rv:mapped s ->Ya s(strlit "tx")tx ->YaH s hp fp sp ->YbD hp fp sp ->w2n tx+400<=w2n hp ->w2n a+8<=w2n tx+208 ->evaluate(Seq YCk after_access,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Proof.
intros M Tx P O Fit Low Run;destruct(YaG YCk after_access s t rv eq_refl Run)as(u&Acc&Rest).
destruct(YfkP s u tx hp fp sp a M P O Tx Fit Low Acc)as(h1&P1&O1&G1&E1).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite(QaN.Ybg(strlit "tx")YCk eq_refl _ _ _ Acc Logic.I);exact Tx).
pose proof(YI _ s u _ Acc M)as Mu.
rewrite following_access in Rest;destruct(YaG YRk(Seq YZz YbCK)u t rv eq_refl Rest)as(v&Blob&R2).
destruct(YfkQ u v false tx a h1 fp sp Mu Tu P1 O1 ltac:(lia)Low Blob)as(h2&P2&O2&G2&E2).
assert(Tv:Ya v(strlit "tx")tx)by(unfold Ya;rewrite(QaN.Ybg(strlit "tx")YRk eq_refl _ _ _ Blob Logic.I);exact Tu).
pose proof(YI _ u v _ Blob Mu)as Mv.
destruct(YaG YZz YbCK v t rv eq_refl R2)as(z&Auth&Sign).
destruct(YfkQ v z true tx a h2 fp sp Mv Tv P2 O2 ltac:(lia)Low Auth)as(h3&P3&O3&G3&E3).
assert(Tz:Ya z(strlit "tx")tx)by(unfold Ya;rewrite(QaN.Ybg(strlit "tx")YZz eq_refl _ _ _ Auth Logic.I);exact Tv).
pose proof(YbCe z t tx rv a ltac:(intros d R Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia) (eq_trans(evaluate_code_invariant _ _ _ _ Auth)(proj1 Mv))Tz Sign)as(_&E4).
now rewrite E4,E3,E2,E1.
Qed.
End QbJv.
Module QbJw.
Import QcI.
Import alist.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM Qak QJ.
Local Opaque evaluate Yi.
Import QaC QaZ Q3N Qaa QQ Qaj Qdb.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QaO QaK QgI QyP Qf0 Qar QtU QbX Qo0 Qa7X Qa7Z Q1G Qbl QlY Qa1B Qg2 QcA QgM QaN.
Import alignment.
Import QaXg QbJu QaX Qb3x Qk2 QsK Qa7Z.
Section Region.
Variable floor:N.
Hypothesis bound:floor<=400.
Definition YfkS {F}(se:senv)(p:prog 64):=forall(s t:state 64 F)tx hp fp sp,mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s tx_key tx ->sok se s ->w2n tx+400<=w2n hp ->evaluate(p,s)=(None,t) ->YaH t hp fp sp/\ forall a,w2n tx+floor<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a.
Local Lemma prefix_read se {F} p:YmY no_reads p=true ->@YfkS F se p.
Proof.
intros Q s t tx hp fp sp M P O T A Room E;pose proof(YgH _(@Yh3 F)_ Q _ _ _(proj1 M)E)as Same.
unfold YaH;rewrite(f_equal snd Same:globals t=globals s),(f_equal fst Same:memory t=memory s);auto.
Qed.
Local Lemma prefix_store se {F} off e n:vsize se e=Some n ->off+8*n<=floor ->@YfkS F se(Store(Op asm.Add[Var Local tx_key;Const(n2w off)])e).
Proof.
intros Size Room s t tx hp fp sp M P O T So Lim E;split;[unfold YaH;rewrite(proj2(Ybr _ _ _ _ E));exact P|].
intros a After Before;change(evaluate(Store(increment tx_key(n2w off))e,s)=(None,t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Ybj _ _ _ _ T)in E.
destruct(eval s e)as[v|]eqn:V;[|discriminate];cbn[ValWord]in E.
destruct(mem_stores(tx+n2w off)%w(flatten v)(memaddrs s)(memory s))as[m|]eqn:Write;[injection E as<-|discriminate].
eapply YEB;[apply YbCa|exact Write].
intros d D Eq;apply(f_equal w2n)in Eq;rewrite(Ydhe se s e v n So V Size)in D;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Local Lemma YfkT se {F} off key i:sget se key=Some(Comb[One;One]) -> (i=0 \/i=1) ->off+8<=floor -> @YfkS F se(Store(increment tx_key(n2w off))(RField i(Var Local key))).
Proof.
intros Name I Off s t tx hp fp sp M P O T S Room E.
destruct(S _ _ Name)as(val&V&Sh);destruct(QbX.YIa val Sh)as(x&y& ->).
assert(Read:exists w,eval s(RField i(Var Local key))=Some(ValWord w)).
{ destruct I as[->| ->];cbn[eval];rewrite V;[exists x|exists y];reflexivity. }
destruct Read as(w&W);destruct(YbT s t _ _ _ _(Ybj _ _ _ _ T)W E)as(_&_&Keep).
split;[unfold YaH;rewrite(proj2(Ybr _ _ _ _ E));exact P|].
intros cell Lo Hi;apply Keep;intro Eq;subst cell;rewrite Yq in Lo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Local Lemma prefix_seq se {F} p q:QaN.framed tx_key p=true -> @YfkS F se p ->@YfkS F se q ->@YfkS F se(Seq p q).
Proof.
intros K L R s t tx hp fp sp M P O T A Room E;destruct(Ya5 _ _ _ _ E)as(u&Part&End).
destruct(L _ _ _ _ _ _ M P O T A Room Part)as(Pu&Cu).
assert(Tu:Ya u tx_key tx)by(unfold Ya;rewrite(Ybg _ _ K _ _ _ Part Logic.I);exact T).
destruct(R _ _ _ _ _ _(YI _ _ _ _ Part M)Pu O Tu(sok_SP se s u A(YHo(p,s)None u Part(or_introl eq_refl)))Room End)as(Pt&Ct).
split;[exact Pt|intros a Low High;rewrite(Ct a Low High);apply Cu;assumption].
Qed.
Local Lemma prefix_decl se {F} key sh e p:key<>tx_key ->@YfkS F((key,sh)::se)p ->@YfkS F se(Dec key sh e p).
Proof.
intros Ne IH s t tx hp fp sp M P O T A Room E;pose proof E as Raw;destruct(Yd3 _ _ _ _ _ _ E)as(v&u&V&Run& ->).
assert(Sh:shape_of v=sh)by(rewrite evaluate_eqn in Raw;cbn[evaluate_body]in Raw;rewrite V in Raw;destruct(bool_decide _)eqn:B in Raw;[apply bool_decide_spec in B;congruence|discriminate]).
apply(IH(set_var key v s)u tx hp fp sp M P O);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact T|exact(YGS _ _ _ _ _ A Sh)|exact Room|exact Run].
Qed.
Local Lemma prefix_if se {F} e p q:@YfkS F se p ->@YfkS F se q ->@YfkS F se(If e p q).
Proof.
intros L R s t tx hp fp sp M P O T A Room E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|];try discriminate E;destruct(negb _);[apply(L _ _ _ _ _ _ M P O T A Room E)|apply(R _ _ _ _ _ _ M P O T A Room E)].
Qed.
Local Lemma prefix_framed_call se {F} key f args:@frame_call F f -> @YfkS F se(Call(Some(Some(Local,key),None))f args).
Proof.
intros Pure s t tx hp fp sp M P O T A Room E;destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&sh&val&mid&_&L&Run& ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in*.
assert(Pre:QtU.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Pure _ _ _ _ L entry entry mid hp fp sp val Pre Run)as(_&_&Q& (_&_&Below) &_).
split;[exact Q|intros a Low High;apply Below;destruct O as(_&H&H' &_);lia].
Qed.
Local Lemma prefix_bind se {F} key shape f args q:key<>tx_key ->@frame_call F f -> @YfkS F((key,shape)::se)q ->@YfkS F se(DecCall key shape f args q).
Proof.
intros Ne Callee IH s t tx hp fp sp M P O T S Room E.
destruct(shaped_bind _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&mid&last&_&L&Call&Sh&Body& ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in*.
assert(Pre:QtU.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Callee _ _ _ _ L entry entry mid hp fp sp val Pre Call)as(Mm&_&Q& (_&_&Below) &_).
set(z:=set_var key val(set_locals(locals s)mid))in*.
assert(Tz:Ya z tx_key tx)by(unfold z,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact T).
assert(Sz:sok((key,shape)::se)z)by(unfold z;apply YGS;[exact S|exact Sh]).
destruct(IH z last tx hp fp sp Mm Q O Tz Sz Room Body)as(Pt&Keep).
split;[exact Pt|intros a Lo Hi;change(memory last a=memory s a);rewrite(Keep a Lo Hi);apply Below;destruct O as(_&H&H' &_);lia].
Qed.
End Region.
Definition YfkU {F}:=@YfkS 400 F.
Theorem YfkV {F}:@YfkU F[] (before_mark Y6m after_slices).
Proof.
unfold YfkU;cbv[after_slices YbDa YPo YbDY YbDZ prefix_target YfK Y6m YxM Yh guestFn_decode_transaction_rlp body before_mark].
repeat first[apply prefix_read;reflexivity|eapply prefix_store;[lia|reflexivity|vm_compute;discriminate]|apply prefix_seq;[reflexivity| |]|apply prefix_if|apply prefix_decl;[discriminate|]|apply prefix_framed_call;first[match goal with|-(_<=_)%N=>lia end|exact(@YcqI F)|exact(@YcqH F)]].
Qed.
Theorem YfkW {F}:@YfkS 208 F[] (before_mark YbCk after_slices).
Proof.
cbv[after_slices YbDa YPo YbDY YbDZ prefix_target YfK YbCk YxM Yh guestFn_decode_transaction_rlp body before_mark].
repeat first[apply prefix_read;reflexivity|eapply prefix_store;[lia|reflexivity|vm_compute;congruence]|apply YfkT;[lia|reflexivity|solve[left;reflexivity|right;reflexivity]|lia]|apply prefix_seq;[reflexivity| |]|apply prefix_if|apply prefix_decl;[discriminate|]|apply prefix_framed_call;[lia|first[exact(@YcqI F)|exact(@YcqH F)|exact(@YbBz F)|exact(@YcqJ F)]]|apply prefix_bind;[lia|discriminate|exact(@YcqK F)|]].
Qed.
Definition YfkX:=match YPo with Seq _(Seq _(Seq _ q))=>q|_=>Skip end.
Theorem YfkY {F}:@YfkS 208 F[] (before_mark(YfK "lst")YfkX).
Proof.
cbv[YfkX YPo YbDY YbDZ prefix_target YfK YxM Yh guestFn_decode_transaction_rlp body before_mark].
repeat first[apply prefix_read;reflexivity|eapply prefix_store;[lia|reflexivity|vm_compute;congruence]|apply prefix_seq;[reflexivity| |]|apply prefix_if|apply prefix_decl;[discriminate|]|apply prefix_framed_call;first[match goal with|-(_<=_)%N=>lia end|exact(@YaHR F)]].
Qed.
Import QyP.
Theorem YfkZ {F}(s t:state 64 F)tx arr n hp fp sp lo hi:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s tx_key tx ->w2n tx+400<=w2n arr ->w2n arr+n*16<=w2n hp ->Yrp s arr n lo hi ->caller_path Y6m(Seq YfkK(Seq YfkJ YfkL))t after_slices s ->Yrp t arr n lo hi.
Proof.
intros M P O Tx Base End Rows Path;destruct(YfS _ _ _ _ _ Path)as(z&Run&Same).
destruct(YfkV s z tx hp fp sp M P O Tx ltac:(intros x sh Bad;discriminate)ltac:(lia)Run)as(_&Keep).
assert(Word:forall j k,j<n ->k=0 \/k=8 ->memory t(arr+n2w(j*16+k))%w=memory s(arr+n2w(j*16+k))%w).
{ intros j k J K;rewrite<-(f_equal(fun d=>fst d(arr+n2w(j*16+k))%w)Same:memory z(arr+n2w(j*16+k))%w=memory t(arr+n2w(j*16+k))%w).
apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
intros j J;destruct(Rows j J)as(p&l& (Pointer&Size) &Bounds);exists p,l;split;[|exact Bounds].
unfold descriptor;rewrite(proj2(YAm arr j 8)),(proj1(YAm arr j 8)).
rewrite(Word j 8 J(or_intror eq_refl));replace(j*16)with(j*16+0)by lia;rewrite(Word j 0 J(or_introl eq_refl)),N.add_0_r.
rewrite<-(proj1(YAm arr j 8)),<-(proj2(YAm arr j 8));auto.
Qed.
End QbJw.
Module QbJx.
Import Qac.
Import alist.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM QJ.
Local Opaque evaluate Yi.
Import QaC QaZ Q3N Qaa QQ QfX Qaj Qdb.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QaO QgI Qf0 Qar QtU QbX Qa7X Q1G Qbl Qg2 QcA QdV QgM QaN.
Import alignment.
Import QaXg QbJu QbJv QfX QaX.
Definition Yfka(lo:N) {F} (pr:prog 64):=forall(s t:state 64 F)tx hp fp sp,mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Ya s tx_key tx ->aligned 3 tx ->w2n tx+400<=w2n hp ->evaluate(pr,s)=(None,t) ->YaH t hp fp sp/\ forall a,w2n a+8<=w2n tx+lo ->memory t a=memory s a.
Local Lemma prefix_read(lo:N) {F} p:YmY no_reads p=true ->@Yfka lo F p.
Proof.
intros Q s t tx hp fp sp M P O T A Room E;pose proof(YgH _(@Yh3 F)_ Q _ _ _(proj1 M)E)as Same.
unfold YaH;rewrite(f_equal snd Same:globals t=globals s),(f_equal fst Same:memory t=memory s);auto.
Qed.
Local Lemma prefix_store(lo:N) {F} off e:lo<=off<400 -> @Yfka lo F(Store(Op asm.Add[Var Local tx_key;Const(n2w off)])e).
Proof.
intros Off s t tx hp fp sp M P O T A Room E;split;[unfold YaH;rewrite(proj2(Ybr _ _ _ _ E));exact P|].
intros a Low;eapply(YtE s t _ _(tx+n2w off)%w(w2n tx+lo)M(Ybj _ _ _ _ T));[rewrite Yq by(pose proof(w2n_lt hp);lia);lia|exact E|lia].
Qed.
Local Lemma prefix_seq(lo:N) {F} p q:QaN.framed tx_key p=true -> @Yfka lo F p ->@Yfka lo F q ->@Yfka lo F(Seq p q).
Proof.
intros K L R s t tx hp fp sp M P O T A Room E;destruct(Ya5 _ _ _ _ E)as(u&Part&End).
destruct(L _ _ _ _ _ _ M P O T A Room Part)as(Pu&Cu).
assert(Tu:Ya u tx_key tx)by(unfold Ya;rewrite(Ybg _ _ K _ _ _ Part Logic.I);exact T).
destruct(R _ _ _ _ _ _(YI _ _ _ _ Part M)Pu O Tu A Room End)as(Pt&Ct).
split;[exact Pt|intros a Low;rewrite(Ct a Low);apply Cu;exact Low].
Qed.
Local Lemma prefix_decl(lo:N) {F} key sh e p:key<>tx_key ->@Yfka lo F p ->@Yfka lo F(Dec key sh e p).
Proof.
intros Ne IH s t tx hp fp sp M P O T A Room E;destruct(Yd3 _ _ _ _ _ _ E)as(v&u&_&Run& ->).
apply(IH(set_var key v s)u tx hp fp sp M P O);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact T|exact A|exact Room|exact Run].
Qed.
Local Lemma prefix_if(lo:N) {F} e p q:@Yfka lo F p ->@Yfka lo F q ->@Yfka lo F(If e p q).
Proof.
intros L R s t tx hp fp sp M P O T A Room E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|];try discriminate E;destruct(negb _);[apply(L _ _ _ _ _ _ M P O T A Room E)|apply(R _ _ _ _ _ _ M P O T A Room E)].
Qed.
Local Lemma prefix_framed_call(lo:N) {F} key f args:lo<=400 ->@frame_call F f -> @Yfka lo F(Call(Some(Some(Local,key),None))f args).
Proof.
intros Small Pure s t tx hp fp sp M P O T A Room E;destruct(YqI _ _ _ _ _ E)as(vs&pc&ls&sh&val&mid&_&L&Run& ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in*.
assert(Pre:QtU.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Pure _ _ _ _ L entry entry mid hp fp sp val Pre Run)as(_&_&Q& (_&_&Below) &_).
split;[exact Q|intros a Low;apply Below;destruct O as(_&H&H' &_);lia].
Qed.
Local Lemma prefix_bind(lo:N) {F} key shape f args q:lo<=400 ->key<>tx_key ->@frame_call F f ->@Yfka lo F q -> @Yfka lo F(DecCall key shape f args q).
Proof.
intros Small Ne Callee IH s t tx hp fp sp M P O T A Room E.
destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&mid&last&_&L&Call&Body& ->);rewrite(proj1 M)in L.
set(entry:=set_locals ls(dec_clock s))in*.
assert(Pre:QtU.framed entry entry hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Callee _ _ _ _ L entry entry mid hp fp sp val Pre Call)as(Mm&_&Q& (_&_&Below) &_).
set(bound:=set_var key val(set_locals(locals s)mid))in*.
assert(Tb:Ya bound tx_key tx)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact T).
destruct(IH bound last tx hp fp sp Mm Q O Tb A Room Body)as(Pt&Clean).
split;[exact Pt|intros a Low;change(memory last a=memory s a);rewrite(Clean a Low);apply Below;destruct O as(_&H&H' &_);lia].
Qed.
Local Example recipient_to_access:prefix_target YbCk[strlit "tx"]YfkL=Some(Seq YCk after_access).
Proof. reflexivity. Qed.
Theorem Yfkb {F}:@Yfka 160 F(before_mark YbCk YfkL).
Proof.
cbv[YfkL Y6m prefix_target YxM Yh guestFn_decode_transaction_rlp body before_mark YbCk].
repeat first[apply prefix_read;reflexivity|apply prefix_store;split;vm_compute;discriminate||reflexivity|apply prefix_seq;[reflexivity| |]|apply prefix_decl;[discriminate|]|apply prefix_framed_call;[lia|exact(@YcqH F)]|apply prefix_bind;[lia|discriminate|exact(@YcqK F)|]].
Qed.
Theorem Yfkc {F}(s t:state 64 F)tx hp fp sp ret:mapped s ->Ya s(strlit "tx")tx ->aligned 3 tx ->YaH s hp fp sp ->YbD hp fp sp ->w2n tx+400<=w2n hp ->evaluate(YfkL,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n tx+160 ->memory t cell=memory s cell.
Proof.
intros M Tx Al P O Fit Run.
destruct(Yhh _ _ _ _ recipient_to_access _ _ _ _ _(reached_root _ s)Run)as(u&fin&Path&Site&Names&Rest).
destruct(YsJ _ _ _ _ _ Path _ _ Rest)as(exit&Exit&Same).
rewrite Run in Exit;injection Exit as<-.
destruct(YfS _ _ _ _ _ Path)as(z&Prefix&End).
destruct(Yfkb s z tx hp fp sp M P O Tx Al Fit Prefix)as(Pz&Keep).
assert(Gu:globals z=globals u)by exact(f_equal snd End).
assert(Pu:YaH u hp fp sp)by(unfold YaH;rewrite<-Gu;exact Pz).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite Names by(left;reflexivity);exact Tx).
pose proof(path_mapped _ _ _ _ M Site)as Mu.
intros cell Low;pose proof(YfkR u fin tx hp fp sp cell ret Mu Tu Pu O Fit ltac:(lia)Rest)as Tail.
rewrite(f_equal(fun d=>fst d cell)Same:memory t cell=memory fin cell),Tail,<-(f_equal(fun d=>fst d cell)End:memory z cell=memory u cell);exact(Keep cell Low).
Qed.
End QbJx.
Module QbJy.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT QZ QaK QN QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Qaa Qa7 QaO QaM.
Import panProps.
Import Ast.
Import Qa0Z QyP QQ Q1N QbJt Qda QaB QbJu QbJx QaXg Qo0 Qel QaQ.
Import alignment.
Local Opaque evaluate Yi guestAst YfkL.
Local Lemma Yfkd {F}:@YcqC F YfkK.
Proof. unfold YfkK;apply region_if;unfold YfkI,YQj;apply YcqE;[apply YbBz|apply YcqJ]. Qed.
Local Example returns_tx:YbQo(strlit "tx")YfkL=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfke {F}(b fin:state 64 F)ret tx arr j count lo hi(tab hp fp sp:word 64):mapped b ->evaluate(Seq YfkK(Seq YfkJ YfkL),b)=(Some(panSem.Return ret),fin) ->Ya b(strlit "tx")tx ->Ya b(strlit "arr")arr ->Ya b(strlit "k")(n2w j) ->Yrp b arr count lo hi ->j<count ->hi+7<=w2n tab ->aligned 3 tx ->YaH b hp fp sp ->YbD hp fp sp ->w2n tx+400<=w2n hp ->exists key,ret=ValWord tx/\Yl fin tx 152=panSem.Word key/\(key=n2w 0 \/lo<=w2n key/\w2n key+27<=w2n tab).
Proof.
intros Mb Exec Tx A K Rows J End Al P O Fit.
destruct(YaG YfkK _ b fin ret eq_refl Exec)as(c&Read&Rest).
destruct(YaG YfkJ _ c fin ret eq_refl Rest)as(after&Put&Tail).
destruct(Yfkd b c tx hp fp sp Mb P O Tx Al Fit Read)as(Pc&_).
assert(Q:Ya c(strlit "tx")tx/\exists key,Ya c(strlit "w")key/\(key=n2w 0 \/lo<=w2n key/\w2n key+27<=w2n tab)).
{ destruct(YfkH _ _ _ _ _ Read)as[(_&E)|(_&E)];[exact(YfkN b c true tx arr j count lo hi tab Mb Tx A K Rows J End E)|exact(YfkN b c false tx arr j count lo hi tab Mb Tx A K Rows J End E)]. }
destruct Q as(T&key&W&Bounds).
destruct(YbT c after _(loc "w")_ key(Ybj c _ tx(n2w 152)T)W Put)as(_&Cell&_).
destruct(Ybr _ _ _ _ Put)as(L&G).
assert(Ta:Ya after(strlit "tx")tx)by(unfold Ya;rewrite L;exact T).
assert(Pa:YaH after hp fp sp)by(unfold YaH;rewrite G;exact Pc).
exists key;split;[eapply(YbQp _ _ returns_tx);[exact Ta|exact Tail]|split;[|exact Bounds]].
unfold Yl;exact(eq_trans(Yfkc after fin tx hp fp sp ret(YI _ _ _ _ Put(YI _ _ _ _ Read Mb))Ta Al Pa O Fit Tail(tx+n2w 152)%w ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))Cell).
Qed.
End QbJy.
Module QbJz.
Import Qbg.
Import alignment.
Import QaX.
Import alist.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM Qak QJ.
Local Opaque evaluate Yi.
Import QbC QaZ Qaa.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QtU QbX QlY QbJu QbC QaN QbJt Qaa.
Definition Yfkf {F}(s:state 64 F)key(bounds:option(N*N)):=match bounds with|None=>True|Some(lo,hi)=>exists w,Ya s key w/\lo<=w2n w<=hi end.
Definition Yfkg key pre(p:prog 64)post:=forall F(s t:state 64 F),Yfkf s key pre ->evaluate(p,s)=(None,t) ->Yfkf t key post.
Definition Yfkh(x y:option(N*N)):=match x,y with|Some(l,h),Some(l',h')=>Some(N.min l l',N.max h h')|_,_=>None end.
Lemma Yfki {F}(s:state 64 F)key x y:Yfkf s key x \/Yfkf s key y ->Yfkf s key(Yfkh x y).
Proof. destruct x as[[l h]|],y as[[m n]|];cbn;auto;intros[(w&K&B)|(w&K&B)];exists w;split;[exact K|lia|exact K|lia]. Qed.
Lemma Yfkj key pre p:QaN.framed key p=true ->Yfkg key pre p pre.
Proof. intros Check F s t B Run;destruct pre as[[lo hi]|];[|exact Logic.I].
destruct B as(w&K&H);exists w;split;[unfold Ya;rewrite(QaN.Ybg _ _ Check _ _ _ Run Logic.I);exact K|exact H]. Qed.
Lemma Yfkk key pre n:Yfkg key pre(Assign Local key(Const(n2w n))) (Some(w2n(n2w n:word 64),w2n(n2w n:word 64))).
Proof. intros F s t _ Run;destruct(Yc5 _ _ _ _ Run)as(v& [= <-] & ->);exists(n2w n);split;[apply YaS|lia]. Qed.
Lemma Yfkl key lo hi n:hi+n<dimword 64 ->Yfkg key(Some(lo,hi)) (Assign Local key(increment key(n2w n)))(Some(lo+n,hi+n)).
Proof. intros Fit F s t(w&K&B)Run;destruct(Yc5 _ _ _ _ Run)as(v&E& ->);rewrite(Ybj _ _ _ _ K)in E;injection E as<-.
exists(w+n2w n)%w;split;[apply YaS|rewrite Yq by lia;lia]. Qed.
Lemma Yfkm key lo mid hi p q:Yfkg key lo p mid ->Yfkg key mid q hi ->Yfkg key lo(Seq p q)hi.
Proof. intros L R F s t H Run;destruct(Ya5 _ _ _ _ Run)as(u&X&Y);exact(R F u t(L F s u H X)Y). Qed.
Lemma Yfkn key lo a b g p q:Yfkg key lo p a ->Yfkg key lo q b ->Yfkg key lo(If g p q)(Yfkh a b).
Proof. intros L R F s t H Run;apply Yfki;destruct(YfkH _ _ _ _ _ Run)as[(_&E)|(_&E)];[left;exact(L F s t H E)|right;exact(R F s t H E)]. Qed.
Definition Yfko key pre mark p target post:=forall F(s t:state 64 F),Yfkf s key pre ->caller_path mark target t p s ->Yfkf t key post.
Lemma Yfkp key b mark p:mark p=true ->Yfko key b mark p p b.
Proof. intros Mark F s t B P;inversion P;subst;congruence. Qed.
Lemma Yfkq key pre mid post mark target p q:mark(Seq p q)=false ->Yfkg key pre p mid ->Yfko key mid mark q target post ->Yfko key pre mark(Seq p q)target post.
Proof. intros No L R F s t B P;inversion P;subst;try congruence;eapply R;[eapply L;eassumption|eassumption]. Qed.
Lemma Yfkr key pre post mark target name sh e q:mark(Dec name sh e q)=false ->key<>name ->Yfko key pre mark q target post ->Yfko key pre mark(Dec name sh e q)target post.
Proof. intros No Ne IH F s t B P;inversion P;subst;try congruence;eapply IH;[|eassumption].
destruct pre as[[l h]|];[|exact Logic.I];destruct B as(w&K&B);exists w;split;[apply Yat;[congruence|exact K]|exact B]. Qed.
Lemma Yfks key pre post mark target n sh q:mark(Dec key sh(Const(n2w n))q)=false ->Yfko key(Some(w2n(n2w n:word 64),w2n(n2w n:word 64)))mark q target post ->Yfko key pre mark(Dec key sh(Const(n2w n))q)target post.
Proof. intros No IH F s t B P;inversion P;subst;try congruence;match goal with H:eval _(Const _) =Some _|-_=>injection H as<- end;eapply IH;[|eassumption].
exists(n2w n);split;[apply YaS|lia]. Qed.
Lemma Yfkt key pre post mark target name sh f args q:mark(DecCall name sh f args q)=false ->key<>name ->Yfko key pre mark q target post ->Yfko key pre mark(DecCall name sh f args q)target post.
Proof. intros No Ne IH F s t B P;inversion P;subst;try congruence;eapply IH;[|eassumption].
destruct pre as[[l h]|];[|exact Logic.I];destruct B as(w&K&B);exists w;split;[apply Yat;[congruence|exact K]|exact B]. Qed.
Local Ltac solve_interval_step:=first[apply Yfkj;reflexivity|apply Yfkk|apply Yfkl;vm_compute;reflexivity|eapply Yfkm;[solve_interval_step|solve_interval_step]|eapply Yfkn;[solve_interval_step|solve_interval_step]].
Local Ltac solve_interval_path:=first[apply Yfkp;reflexivity|eapply Yfkq;[reflexivity|solve_interval_step|solve_interval_path]|eapply Yfkr;[reflexivity|discriminate|solve_interval_path]|eapply Yfks;[reflexivity|solve_interval_path]|eapply Yfkt;[reflexivity|discriminate|solve_interval_path]].
Theorem Yfku:exists b,Yfko(strlit "k")None Y6m after_slices(Seq YfkK(Seq YfkJ YfkL))b/\ b=Some(3,5).
Proof. eexists;split;[solve_interval_path|vm_compute;reflexivity]. Qed.
Theorem Yfkv:exists b,Yfko(strlit "nfields")None(YfK "lst")YPo YbDa b/\ b=Some(9,14).
Proof. eexists;split;[solve_interval_path|vm_compute;reflexivity]. Qed.
End QbJz.
Module QbK0.
Import QgM Qaa QbJz Qbg.
Import alignment.
Import QaX.
Import alist.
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
Import QN QT.
Open Scope N_scope.
Import QU QaM Qak QJ.
Local Opaque evaluate Yi.
Import QaZ Qaa QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q7j QWx Qa7 QgI Qf0 QtU QbX Qa7X QlY Qa0a QbJt QaZ.
Definition Yfkw:=match prefix_target(Yaeu "nfields")[]YPo with Some q=>q|None=>Skip end.
Definition field_choice:=match Yfkw with Dec _ _ _(Seq c _)=>c|_=>Skip end.
Definition Yfkx {F}(s:state 64 F)lo hi:=exists flag addr size tail,FLOOKUP(locals s)(strlit "top")=Some(panSem.RStruct[ValWord flag;ValWord addr;ValWord size;ValWord tail]) /\ lo<=w2n addr/\w2n addr+w2n size=hi.
Definition Yfky es:=Call(Some(Some(Local,strlit "top"),None))(strlit "rlp_decode_fully")es:prog 64.
Lemma Yfkz {F}(s t:state 64 F)p len es:mapped s ->w2n p+w2n len<dimword 64 ->extra.OPT_MMAP(eval s)es=Some[ValWord p;ValWord len] ->evaluate(Yfky es,s)=(None,t) ->Yfkx t(w2n p)(w2n p+w2n len).
Proof.
intros M End Args Run;destruct(YqI _ _ _ _ _ Run)as(vs&pc&ls&sh&v&mid&A&Look&Body& ->).
rewrite Args in A;injection A as<-;rewrite(proj1 M)in Look.
destruct(YaAq _ _ _(YaAp p len pc ls sh(dec_clock s)mid v M Look Body)End)as(f&a&n& -> &Lo&Hi).
exists f,a,n,len;split;[cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|auto].
Qed.
Theorem Yfl0 {F}(s t:state 64 F)p len:mapped s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->0<w2n len ->w2n p+w2n len<dimword 64 ->evaluate(field_choice,s)=(None,t) ->Yfkx t(w2n p)(w2n p+w2n len).
Proof.
intros M P Len Positive End Run;destruct(YfkH _ _ _ _ _ Run)as[(_&Typed)|(_&Untyped)].
- destruct(Ya5 _ _ _ _ Typed)as(u&Read&Rest).
assert(Add:w2n(p+n2w 1)%w=w2n p+1)by(apply Yq;lia).
assert(Sub:w2n(len-n2w 1)%w=w2n len-1)by(rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n len);lia);reflexivity).
set(es:=[increment(strlit "p")(n2w 1);Op asm.Sub[Var Local(strlit "len");Const(n2w 1)]]:list(exp 64)).
assert(Args:extra.OPT_MMAP(eval s)es=Some[ValWord(p+n2w 1)%w;ValWord(len-n2w 1)%w]).
{ unfold es;cbn[extra.OPT_MMAP];rewrite(Ybj _ _ _ _ P);cbn[eval extra.OPT_MMAP];rewrite Len;reflexivity. }
destruct(Yfkz s u _ _ es M ltac:(rewrite Add,Sub;lia)Args Read)as(f&a&n&z&Top&Low&High).
lazymatch type of Rest with evaluate(?q,_)=_=>pose proof(QaN.Ybg(strlit "top")q eq_refl _ _ _ Rest Logic.I)as Frame end.
exists f,a,n,z;split;[rewrite Frame;exact Top|rewrite Add in Low,High;rewrite Sub in High;lia].
- destruct(YfkH _ _ _ _ _ Untyped)as[(_&Read)|(_&Bad)].
+exact(Yfkz s t p len[Var Local(strlit "p");Var Local(strlit "len")]M End ltac:(cbn[extra.OPT_MMAP eval];rewrite P,Len;reflexivity)Read).
+rewrite evaluate_eqn in Bad;cbn[evaluate_body eval]in Bad;repeat match type of Bad with context[match ?x with _=>_ end]=>destruct x in Bad end;discriminate.
Qed.
Local Definition Yfl1:=match Yfkw with Dec _ _ _(Seq _ q)=>q|_=>Skip end.
Lemma Yfl2 {F} mark tgt(t:state 64 F)p s keys:caller_path mark tgt t p s ->prefix_target mark keys p=Some tgt ->YCO keys s t.
Proof.
intros Path;induction Path as[Hit|k sh e q st v Off V Sh Path IH|a q st mid Off Step Path IH|k sh f args q st pc ls rt v mid Off Enter Call Sv St Path IH];intros Check name InName;[reflexivity|..].
- cbn[prefix_target]in Check;rewrite Off in Check;destruct(existsb _ _)eqn:B in Check;[discriminate|].
rewrite(IH Check name InName);exact(unshadowed keys k st st v B name InName).
- cbn[prefix_target]in Check;rewrite Off in Check;destruct(_&&_)%bool eqn:B in Check;[|discriminate].
apply andb_true_iff in B as(_&All);rewrite forallb_forall in All;rewrite(IH Check name InName);exact(QaN.Ybg name a(All name InName)_ _ _ Step Logic.I).
- cbn[prefix_target]in Check;rewrite Off in Check;destruct(existsb _ _)eqn:B in Check;[discriminate|].
rewrite(IH Check name InName);exact(unshadowed keys k st mid v B name InName).
Qed.
Local Example top_slot_path:prefix_target(YfK "lst")[strlit "top"]Yfl1=Some YbDa.
Proof. reflexivity. Qed.
Definition top_at(pr:prog 64):=forall F(s b:state 64 F)p len,mapped s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->0<w2n len ->w2n p+w2n len<dimword 64 ->caller_path(YfK "lst")YbDa b pr s ->Yfkx b(w2n p)(w2n p+w2n len).
Local Lemma Yfl3:top_at(Seq field_choice Yfl1).
Proof.
intros F s b p len M P Len Pos End Path;inversion Path;subst;try discriminate.
lazymatch goal with Run:evaluate(field_choice,s)=(None,?u),Tail:caller_path _ _ _ Yfl1 ?u|-_=>destruct(Yfl0 s u p len M P Len Pos End Run)as(f&a&n&tail&Top&Bounds);exists f,a,n,tail;split;[rewrite(Yfl2 _ _ _ _ _ _ Tail top_slot_path(strlit "top")(or_introl eq_refl));exact Top|exact Bounds]end.
Qed.
Local Lemma Yfl4 p q:QaN.framed(strlit "p")p=true ->QaN.framed(strlit "len")p=true ->top_at q ->top_at(Seq p q).
Proof.
intros PP LL Next F s b addr len M P L Pos End Path;inversion Path;subst;try discriminate.
lazymatch goal with Run:evaluate(p,s)=(None,?u),Tail:caller_path _ _ _ q ?u|-_=>apply(Next F u b addr len(YI _ _ _ _ Run M));[unfold Ya;rewrite(QaN.Ybg _ _ PP _ _ _ Run Logic.I);exact P|unfold Ya;rewrite(QaN.Ybg _ _ LL _ _ _ Run Logic.I);exact L|exact Pos|exact End|exact Tail]end.
Qed.
Local Lemma Yfl5 k sh e q:k<>strlit "p" ->k<>strlit "len" ->top_at q ->top_at(Dec k sh e q).
Proof.
intros NP NL Next F s b addr len M P L Pos End Path;inversion Path;subst;try discriminate.
lazymatch goal with Tail:caller_path _ _ _ q(set_var k ?v s)|-_=>exact(Next F(set_var k v s)b addr len M(Yat s k v _ _ NP P)(Yat s k v _ _ NL L)Pos End Tail)end.
Qed.
Theorem Yfl6:top_at YPo.
Proof.
cbv[YPo YbDY YbDZ prefix_target YfK YxM Yh guestFn_decode_transaction_rlp body].
repeat first[exact Yfl3|apply Yfl4;[reflexivity|reflexivity|]|apply Yfl5;[discriminate|discriminate|]].
Qed.
End QbK0.
Module QbK1.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QsI QamF Qca Qc0 Qe0 SiteTracker QeS QJ.
Open Scope N_scope.
Local Opaque evaluate.
Import QXd QaM QrM QbK0 Qaq QpI.
Definition Yfl7(p:prog 64):=match p with Dec k _ _ _=>bool_decide(k=strlit "authority")|_=>false end.
Definition Yfl8(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "htab_set")|_=>false end.
Definition Yfl9(p:prog 64):=match p with Seq(If(Cmp asm.NotEqual(Var Local k)_)_ _) (Seq(If _ _ _)_) =>bool_decide(k=strlit "cid_ok")|_=>false end.
Definition YflA:=match Yg9 with While _(Dec _ _ _(Dec _ _ _ b))=>b|_=>Skip end.
Definition Y4p:=List.hd Skip(List.filter Yfl9(subs YflA)).
Definition YFl:=match Y4p with Seq q _=>q|_=>Skip end.
Definition YflB:exp 64:=Cmp asm.NotEqual(Var Local(strlit "authority"))(panLang.Const(n2w 0)).
Definition Yjr:=match Y4p with Seq _(Seq(If _ b _)_)=>b|_=>Skip end.
Definition YflC:=match Y4p with Seq _(Seq _ b)=>b|_=>Skip end.
Example selection_shapes:inside_mark Yfl7 Yfl8 Yg9=true/\ List.filter Yfl7(subs Yg9)=[Dec(strlit "authority")One(panLang.Const(n2w 0))YflA] /\ first_mark_before_call Yfl9(strlit "htab_set")YflA=Some Y4p/\ prefix_target Yfl9[strlit "authority"]YflA=Some Y4p/\ Y4p=Seq YFl(Seq(If YflB Yjr Skip)YflC) /\ allcalls(strlit "htab_set")YFl=[] /\allcalls(strlit "htab_set")YflC=[] /\ keeps_local(strlit "authority")Yjr&&nobind(strlit "authority")Yjr=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YflD {F} root(head u:state 64 F)q args key:inside_mark Yfl7 Yfl8 root=true ->List.filter Yfl7(subs root)=[Dec(strlit "authority")One(panLang.Const(n2w 0))YflA] ->lreach root head q u ->YJ q(strlit "htab_set")args ->Ya u(strlit "authority")key ->exists before chosen,lreach root head Y4p before/\ Ya before(strlit "authority")(n2w 0) /\evaluate(YFl,before)=(None,chosen) /\ Ya chosen(strlit "authority")key/\key<>n2w 0/\lreach Yjr chosen q u.
Proof.
intros Inside Names Site Here Key;destruct selection_shapes as(_&_&Prefix&Slots&Shape&NoSelect&NoBump&Keep).
assert(Mark:Yfl8 q=true)by(destruct q;try contradiction;destruct Here as[->_];reflexivity).
destruct(Y5H _ _ _ _ _ _ Inside Site Mark)as(node&s&I&Scope&Path).
assert(List.In node(List.filter Yfl7(subs root)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Scope)|exact I]).
rewrite Names in H;destruct H as[<-|[]].
destruct(lreach_dec _ _ _ _ _ _ _ Path)as[(-> &_)|(v& [= <-] &Rest)];[contradiction|].
destruct(YsW _ _ _ _ _ _ _ _ Prefix Rest Here)as(before&P&Tail).
pose proof(Yfl2 _ _ _ _ _ _ P Slots(strlit "authority")(or_introl eq_refl))as Z.
cbn[set_var set_locals locals]in Z;rewrite FLOOKUP_UPDATE in Z.
assert(At:lreach root head Y4p before).
{ eapply Yqu;[exact Scope|];eapply Yqu;[eapply lrs;[apply lr0|apply l_dec;reflexivity]|exact(YAH _ _ _ _ _ P)]. }
rewrite Shape in Tail;destruct(lreach_seq _ _ _ _ _ Tail)as[(-> &_)|[Left|(chosen&E&Next)]];[contradiction| |].
{ pose proof(Ygi _ _ _ _ _ _ Left Here)as Bad;rewrite NoSelect in Bad;contradiction. }
destruct(lreach_seq _ _ _ _ _ Next)as[(-> &_)|[Gate|(s1&_&Wrong)]];[contradiction| |].
2:{ pose proof(Ygi _ _ _ _ _ _ Wrong Here)as Bad;rewrite NoBump in Bad;contradiction. }
destruct(YdNE _ _ _ _ _ _ Gate)as[(-> &_)|(w&Test&Body)];[contradiction|].
destruct(negb(bool_decide(w=n2w 0)))eqn:Take.
2:{ pose proof(Ygi _ _ _ _ _ _ Body Here)as Bad;contradiction. }
assert(Actual:Ya chosen(strlit "authority")key)by(unfold Ya in*;rewrite(YjI _ _ _ _ _ Keep Body)in Key;exact Key).
exists before,chosen;split;[exact At|split;[exact Z|split;[exact E|split;[exact Actual|split;[|exact Body]]]]].
intros ->;cbn[YflB eval]in Test;rewrite Actual in Test;injection Test as<-;discriminate Take.
Qed.
Theorem YflE {F}(head u:state 64 F)q args key:lreach Yg9 head q u ->YJ q(strlit "htab_set")args ->Ya u(strlit "authority")key ->exists before chosen,lreach Yg9 head Y4p before/\ Ya before(strlit "authority")(n2w 0) /\evaluate(YFl,before)=(None,chosen) /\ Ya chosen(strlit "authority")key/\key<>n2w 0/\lreach Yjr chosen q u.
Proof.
exact(YflD Yg9 head u q args key(proj1 selection_shapes)(proj1(proj2 selection_shapes))).
Qed.
End QbK1.
Module Q9s.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QsI Qc0 Qe0 SiteTracker QJ.
Open Scope N_scope.
Local Opaque evaluate.
Import QXd QaM Qaq QpI.
Import QbK1 QaC QaZ Qmv QWF Quu QT QQ Qac QN Qab QbFK Q9z QcH Qau.
Import SourceSemantics Parameters.
Definition YflF(p:prog 64):=match p with If g _ _=>g|_=>panLang.Const(n2w 0)end.
Definition YflG(p:prog 64):=match p with If _ b _=>b|_=>Skip end.
Definition YflH:=YflG YFl.
Definition Yng:=YflG YflH.
Definition YflI:=match Yng with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YTm:=Call(Some(None,None))(strlit "warm_address")[Var Local(strlit "rec")]:prog 64.
Definition Y9B:=match YflG YflI with Seq _ q=>q|_=>Skip end.
Definition YflJ:=match Y9B with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition Yt4:exp 64:=Var Local(strlit "auth").
Example selection_ast:YFl=If(YflF YFl)YflH Skip/\ YflH=If(YflF YflH)Yng Skip/\ Yng=DecCall(strlit "rec")One(strlit "recover_authority")[Yt4]YflI/\ YflI=If(YflF YflI)(Seq YTm Y9B)Skip/\ Y9B=DecCall(strlit "ok")One(strlit "validate_authorization_checks")[Yt4;Var Local(strlit "rec")]YflJ/\ YflJ=If(YflF YflJ)(Assign Local(strlit "authority")(Var Local(strlit "rec")))Skip.
Proof. repeat split;reflexivity. Qed.
Lemma YflK {F} g body(s t:state 64 F):evaluate(If g body Skip,s)=(None,t) ->s<>t ->lchild(If g body Skip)s body s/\evaluate(body,s)=(None,t).
Proof.
intros E D;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:V;try discriminate E.
pose proof(l_branch g body Skip s w V)as Branch;destruct(negb _)in Branch,E.
- exact(conj Branch E).
- rewrite evaluate_eqn in E;injection E as Eq;contradiction.
Qed.
Import Qce Qme QbH Qav Qqp Qfd Qe3 QdD QaS Qeq Qlc.
Definition YflL(p:prog 64):=check_marks[]p&&Yg8 p&&excludes_site Ynb Yno p.
Example selection_floors:YflL YflI=true/\YflL Yjr=true/\ forallb(YaD Yfl8 writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YflM {F}(s t:state 64 F)key:mapped s ->Ya s(strlit "authority")(n2w 0) ->evaluate(YFl,s)=(None,t) ->Ya t(strlit "authority")key ->key<>n2w 0 ->exists ls z,lreach YFl s Yng s/\ QJ.entry_call s(strlit "recover_authority")[Yt4]Ylz ls One/\ evaluate(Ylz,set_locals ls(dec_clock s))=(Some(panSem.Return(ValWord key)),z) /\ forall low,YaJ low(globals z) ->YaJ low(globals t).
Proof.
intros M Zero Run Chosen Nz.
destruct selection_ast as(A&B&C&D&E&G).
assert(Diff:s<>t)by(intros<-;unfold Ya in Zero,Chosen;rewrite Zero in Chosen;injection Chosen as Eq;congruence).
rewrite A in Run;destruct(YflK _ _ _ _ Run Diff)as(Edge1&Next).
rewrite B in Next;destruct(YflK _ _ _ _ Next Diff)as(Edge2&Capture).
assert(Path:lreach YFl s Yng s).
{ eapply lrs;[eapply lrs;[apply lr0|rewrite A;exact Edge1]|rewrite B;exact Edge2]. }
rewrite C in Capture;pose proof(YHU _ _ _ _ _ s t Capture)as Tick.
destruct(Yhn _ _ _ _ _ _ _ Capture)as(vs&body&ls&rt&val&z&endst&Args&Look&Recover&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "recover_authority")=Some([(strlit "auth",One)],(Ylz,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as ->_ ->|discriminate].
set(mid:=set_var(strlit "rec")val(set_locals(locals s)z))in*.
pose proof Tail as Save;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Recover)(proj1 M))as CodeZ.
unfold Ya in Chosen;rewrite Yejn in Chosen by discriminate.
assert(MidZero:Ya mid(strlit "authority")(n2w 0))by(exact Zero).
assert(Rec:FLOOKUP(locals mid)(strlit "rec")=Some val)by(unfold mid;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Diff2:mid<>endst)by(intros<-;unfold Ya in MidZero;rewrite MidZero in Chosen;injection Chosen as Eq;congruence).
rewrite D in Tail;destruct(YflK _ _ _ _ Tail Diff2)as(_&Sequence).
destruct(YNv _ _ _ _ Sequence)as(check&Warm&Checked).
assert(Keep:forall k,FLOOKUP(locals check)k=FLOOKUP(locals mid)k).
{ intro k;exact(YeO k(YTm,mid)eq_refl _ _ Warm(or_introl eq_refl)). }
rewrite E in Checked;destruct(Yhn _ _ _ _ _ _ _ Checked)as(vv&fn&ll&shape&ok&y&fin&_&_&_&Accept& ->).
rewrite Yejn in Chosen by discriminate.
set(last:=set_var(strlit "ok")ok(set_locals(locals check)y))in*.
assert(ZeroLast:Ya last(strlit "authority")(n2w 0)).
{ change(FLOOKUP(locals check)(strlit "authority")=Some(ValWord(n2w 0)));rewrite Keep;exact MidZero. }
assert(Diff3:last<>fin)by(intros<-;unfold Ya in ZeroLast;rewrite ZeroLast in Chosen;injection Chosen as Eq;congruence).
rewrite G in Accept;destruct(YflK _ _ _ _ Accept Diff3)as(_&Assign).
destruct(Ya3u _ _ _ _ Assign)as(w&Read&Locals).
rewrite Locals,FLOOKUP_UPDATE in Chosen;change(FLOOKUP(locals check)(strlit "rec")=Some w)in Read.
rewrite Keep,Rec in Read;injection Read as<-;injection Chosen as ->.
exists ls,z;split;[exact Path|split;[exists vs;auto|split;[exact Recover|]]].
intros low Init;apply(YGM YflI mid _ low None CodeZ eq_refl eq_refl eq_refl Init Save Logic.I).
Qed.
Import QaI QG QxW Qlc Qf7 Qav QcK QaU QY Qad Qae.
Definition YflN(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "recover_authority")|_=>false end.
Example recovery_caller_sources:forallb(YaD YflN writer_family)(functions guestAst)=true/\ forallb(YaD YflN Ykd)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YflO {F}(start head u:state 64 F)q args key:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yg9 head ->lreach Yg9 head q u ->YJ q(strlit "htab_set")args ->Ya u(strlit "authority")key ->exists before ls z,lreach Yg9 head Yng before/\ QJ.entry_call before(strlit "recover_authority")[Yt4]Ylz ls One/\ evaluate(Ylz,set_locals ls(dec_clock before))=(Some(panSem.Return(ValWord key)),z) /\ clock u<=clock z/\Yn before key/\sourceBase<=w2n key/\aligned 3 key/\ Yn z(Yac key(n2w 24)) /\w2n key+24<=w2n(Yac key(n2w 24))<=w2n Yy/\ (forall a,YcI key 20 a ->YD key 24 a) /\YaJ(w2n key+24)(globals u).
Proof.
intros M Base Global Site Here Key.
destruct(YflE head u q args key Site Here Key)as(before&chosen&Visit&Zero&E&Selected&Nz&Suffix).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Global(Y8 _ _ _ _ Visit)))as Mb.
destruct(YflM before chosen key Mb Zero E Selected Nz)as(ls&z&Path&En&Recover&Floor).
assert(Caller:lreach Yg9 head Yng before).
{ refine(Yqu _ _ _ _ _ _ _ Path);rewrite(proj1(proj2(proj2(proj2(proj2 selection_shapes)))))in Visit.
exact(lrs _ _ _ _ _ _ Visit(l_seql _ _ _)). }
pose proof(reached_trans _ _ _ _ _ _ Global(Y8 _ _ _ _ Caller))as At.
assert(HereRec:YJ Yng(strlit "recover_authority")[Yt4])by(split;reflexivity).
pose proof(Ybz _ _ _ _ _ _ _ _ _ At HereRec En)as GlobalRec.
destruct(YCP YflN(proj1 recovery_caller_sources)(proj2 recovery_caller_sources)eq_refl eq_refl eq_refl start before Yng M Base eq_refl At)as(hp&H&Low&Cap&Al).
assert(NZ:ValWord key<>ValWord(n2w 0))by(intro Bad;injection Bad as Eq;contradiction).
destruct(YfWk(set_locals ls(dec_clock before))z hp _ Mb H Al Cap Recover NZ)as(Val&Top&Size).
injection Val as<-.
destruct(YfWf start _ z _ M Base GlobalRec Recover NZ)as(gate&k&_&Val&_&_&_&_&_&Cover).
injection Val as<-.
assert(After:YaJ(w2n key+24)(globals chosen))by(apply Floor;exists(Yac key(n2w 24));auto).
assert(Mc:mapped chosen)by(exact(YI _ _ _ _ E Mb)).
assert(HereSet:Yfl8 q=true)by(destruct q;try contradiction;destruct Here as[->_];reflexivity).
assert(AtSetter:YaJ(w2n key+24)(globals u)).
{ refine(Yom Yjr chosen(w2n key+24) (proj1 Mc)_ Yfl8(proj2(proj2 selection_floors))eq_refl eq_refl After q u(Y8 _ _ _ _ Suffix)HereSet).
intros p y xs VisitReset Reset;pose proof(YaR _ _(proj1 permanent_sponge_checks)Yjr chosen p y(proj1 Mc)eq_refl VisitReset)as Off.
destruct p;cbn[YJ]in Reset;try contradiction;destruct Reset as[->_];discriminate Off. }
exists before,ls,z;split;[exact Caller|split;[exact En|split;[exact Recover|split;[|exact(conj H(conj Low(conj Al(conj Top(conj Size(conj Cover AtSetter))))))] ]]].
pose proof(Yas _ _ _ _(Y8 _ _ _ _ Suffix))as T.
pose proof(Ybz _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Path)HereRec En)as R.
pose proof(YaP _ _ _ _ R)as Time;rewrite E,Recover in Time;cbn[snd]in Time;lia.
Qed.
Theorem YflP {F}(head before:state 64 F)initial key:mapped head ->Yn head initial ->w2n initial<=w2n Yy ->lreach Yg9 head Yng before ->Yn before key ->w2n initial<=w2n key.
Proof.
intros M H Cap Path Ptr.
assert(Floor:YkB(YlB(w2n initial))head)by(exists initial;exact(conj H(conj(N.le_refl _)Cap))).
assert(Seen:YkB(YlB(w2n initial))before).
{ refine(Yom Yg9 head(w2n initial) (proj1 M)_ YflN(proj1 recovery_caller_sources)eq_refl eq_refl Floor Yng before(Y8 _ _ _ _ Path)eq_refl).
intros p y xs Visit Reset;pose proof(YaR _ _(proj1 permanent_sponge_checks)Yg9 head p y(proj1 M)eq_refl Visit)as Off.
destruct p;cbn[YJ]in Reset;try contradiction;destruct Reset as[->_];discriminate Off. }
destruct Seen as(h&P&Bound&_);unfold Yn in Ptr;rewrite Ptr in P;injection P as<-;exact Bound.
Qed.
End Q9s.
Module QbK2.
Import Qas.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import SourceSemantics Parameters.
Import Qmv QQs Qat QdY Qa9 Qae.
Open Scope N_scope.
Import QT QU QJ QQ QG Qac.
Import QKD.
Import QbJg QbJh QXd QbJi QbK1 Q9s QbJ9 QbJY SiteTracker QamF Qca Qq3 QeS Qaq QY Qdx Qy4 QaV.
Definition YflQ(p:prog 64):=match p with While _ _=>true|_=>false end.
Example direct_loop_checks:inside_mark YflQ Yfl8 YkE=true/\ List.filter YflQ(subs YkE)=[Yg9].
Proof. vm_compute;split;reflexivity. Qed.
Import QcF QcC.
Theorem YflR {F}(start gate:state 64 F)site xs written second:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YkE gate ->w2n written+88<=w2n second ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->YJ site(strlit "htab_set")xs ->forall u body ls rt out t,lreach YkE gate site u ->Yjf u written second ->QJ.entry_call u(strlit "htab_set")xs body ls rt ->evaluate(body,set_locals ls(dec_clock u))=(out,t) ->Yah out -> (forall tab key,Ya(set_locals ls(dec_clock u))(strlit "t")tab ->Ya u(strlit "authority")key ->YyK u tab<=w2n key) ->Yjf t written second/\forall peer,(peer=written \/peer=second) -> ~Ya(set_locals ls(dec_clock u))(strlit "t")peer ->YyK t peer=YyK u peer.
Proof.
intros M Base Root Order W S Here u body ls rt out t Lex Pair Enter Run Good Bounds.
assert(Mark:Yfl8 site=true)by(destruct site;try contradiction;destruct Here as[->_];reflexivity).
destruct(Y5H YflQ Yfl8 YkE gate u site(proj1 direct_loop_checks)Lex Mark)as(loop&head&On&Prior&Path).
assert(In:List.In loop(List.filter YflQ(subs YkE)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Prior)|exact On]).
rewrite(proj2 direct_loop_checks)in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Root(Y8 _ _ _ _ Prior))as Global.
pose proof(path_mapped _ _ _ _ M Global)as Mh.
destruct pair_local_scope as(_&Wk&Sk).
assert(Wh:Ya head(strlit "written")written)by(unfold Ya;rewrite(YjI _ _ _ _ _ Wk Prior);exact W).
assert(Sh:Ya head(strlit "set_for")second)by(unfold Ya;rewrite(YjI _ _ _ _ _ Sk Prior);exact S).
destruct(Yfjz head u site xs body ls rt written second Mh Wh Sh Path Here Enter)as(-> &tab&key&Choice&Auth&Tab&Key&V).
set(e:=set_locals ls(dec_clock u))in*.
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ Path))as Mu.
destruct(YcOd e t out(proj1 Mu)Run Good)as(rv& ->).
destruct(YflO start head u site xs key M Base Global Path Here Auth)as(before&rl&z&_&_&_&_&_&Low&_&_&_&Query&ceil&Ptr&High&_).
pose proof(Bounds tab key Tab Auth)as End.
pose proof(Yv7 u written second ceil Pair Ptr)as Below.
destruct Pair as(hp&a&d&H&A&Cap&Group).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
set(X:=Yur YnM written).
assert(Gr:Yeq e hp X[auth_row written a;auth_row second d]).
{ apply(YyO u e hp hp _ _ Group ltac:(lia)eq_refl eq_refl);reflexivity. }
pose proof(proj1(proj1(proj1 Gr _(or_introl eq_refl))))as WrittenBase.
change(sourceBase<=w2n written)in WrittenBase.
assert(Fits:forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b n(-> & ->);change(w2n YnM)with 88;change sourceBase with 2701131776 in WrittenBase;lia. }
assert(KeyLow:88<=w2n key)by(change sourceBase with 2701131776 in Low;lia).
assert(Ne:written<>second)by(intros Eq;rewrite Eq in Order;lia).
assert(Stable:forall r top,YaB u hp r ->YaB t top r ->YyK t(Yo r)=YyK u(Yo r)).
{ intros r top Old New;unfold YyK;rewrite(YrX _ _ _(YaQ _ _ _ Old)), (YrX _ _ _(YaQ _ _ _ New));reflexivity. }
destruct Choice as[->| ->].
- pose proof(Yfk2 e hp(auth_row written a)key(proj1(proj1 Gr _(or_introl eq_refl)))End)as Apart.
destruct(Yfjv e t hp X(auth_row written a)(auth_row second d)key(n2w 1)rv Gr Ne Fits KeyLow High eq_refl Apart Query H A Cap Mu Tab Key V Run)as(top&a' &Top&Al&Size&New&_).
split;[exists top,a',d;exact(conj Top(conj Al(conj(proj2 Size)New)))|].
intros peer[->| ->]Other;[contradiction|].
exact(Stable _ top(proj1(proj1 Group _(or_intror(or_introl eq_refl)))) (proj1(proj1 New _(or_intror(or_introl eq_refl))))).
- pose proof(Yfk2 e hp(auth_row second d)key(proj1(proj1 Gr _(or_intror(or_introl eq_refl))))End)as Apart.
destruct(Yfjv e t hp X(auth_row second d)(auth_row written a)key(n2w 1)rv(Yfjw e hp X _ _ Gr)ltac:(change(second<>written);congruence)Fits KeyLow High eq_refl Apart Query H A Cap Mu Tab Key V Run)as(top&d' &Top&Al&Size&New&_).
split;[exists top,a,d';exact(conj Top(conj Al(conj(proj2 Size)(Yfjw t top X _ _ New))))|].
intros peer[->| ->]Other;[|contradiction].
exact(Stable _ top(proj1(proj1 Group _(or_introl eq_refl))) (proj1(proj1 New _(or_intror(or_introl eq_refl))))).
Qed.
End QbK2.
Module QbK3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QKD QdY Qat QbV Qa9 Qmv Qad Qae QQs QQ QJ Qjy QoG Q8O QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qab QN QJ.
Import lemmas.
Import Qb7l QaR QbE QaT Qa0 QoG Qca.
Definition YflS {F}(s:state 64 F)written second a d:=exists bs tx msg fence first owns buf,Y7 s bs tx msg fence first owns/\ FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) /\w2n buf+52<=w2n tx/\w2n buf+52<=w2n written/\ owns buf 52/\forall peer,List.In peer[auth_row written a;auth_row second d] ->forall c k,YV peer c k ->exists base n,owns base n/\w2n base<=w2n c/\w2n c+k<=w2n base+n.
Theorem YflT {F}(s t:state 64 F)hp written second a d rv:let pair:=[auth_row written a;auth_row second d]in mapped s ->w2n written<=w2n second ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yeq s hp(Yur YnM written)pair ->YflS s written second a d ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return rv),t) ->exists top,Yn t top/\aligned 3 top/\w2n top<=w2n Yy/\Yeq t top(Yur YnM written)pair.
Proof.
intros pair M Order H A Cap Group(bs&tx&msg&fence&first&owns&buf&Tables&Sk&Gap&Old&Buf&Cover)Run.
destruct Tables as(h&os&fs&ws&Hp&_&_&_&Room&_&_&_&_&Ts&_&Tx&_&Rows&_).
unfold Yn in Hp;rewrite H in Hp;injection Hp as<-.
set(spec:=Build_record_table 40 52 56 8).
assert(I:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybv s tx _ _ spec Tx I)as(pre&target&post&Where& (Slot&_)).
assert(T:List.In target((os++fs)++ws)).
{ apply List.in_or_app;left;apply List.in_or_app;right;rewrite Where;apply List.in_or_app;right;now left. }
destruct(proj1 Rows target T)as(Ready&Away).
destruct(YeyT s t hp tx buf target rv M H A Cap Sk Gap ltac:(pose proof(w2n_lt fence);lia)Ts Slot Ready(fun c k Seg=>Away buf 52 c k Buf Seg)Run)as((top&Top&Al&Size) &_&Keep).
exists top;split;[exact Top|split;[exact Al|split;[exact(proj2 Size)|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
apply(YyO s t hp top _ pair Group(proj1 Size)D B).
intros row c k cell In Seg Inside;pose proof(proj1(proj1 Group row In))as R.
pose proof(proj1(Ydw s hp row c k R Seg))as Low.
destruct R as(Base&Width&Wide&Contents).
destruct(Yh1 s hp _ _ _ _ Contents Base Wide c k Seg)as(L&Len&Hi).
destruct(Cover row In c k Seg)as(base&n&O&Lo&End).
apply(Keep c k cell L Len Hi);[right;destruct In as[<-|[<-|[]]];cbn[auth_row Yo]in Low;lia| |exact Inside].
intros x m Part;destruct(Away base n x m O Part);[left|right];lia.
Qed.
Theorem YflU {F}(s t:state 64 F)hp written second a d rv:let pair:=[auth_row written a;auth_row second d]in mapped s ->w2n written<=w2n second ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yeq s hp(Yur YnM written)pair ->YflS s written second a d ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return rv),t) ->Yjf t written second.
Proof.
intros pair M Order H A Cap Gr Catalog Run.
destruct(YflT s t hp written second a d rv M Order H A Cap Gr Catalog Run)as(top&Pt&Al&Size&New);exists top,a,d;auto.
Qed.
Import Qfz SiteTracker Qac.
Definition YflV {F} root(gate:state 64 F)site xs written second:=forall u b ls rt,lreach root gate site u ->QJ.entry_call u(strlit "get_code")xs b ls rt ->forall hp a d,Yn u hp ->Yeq u hp(Yur YnM written) [auth_row written a;auth_row second d] ->YflS(set_locals ls(dec_clock u))written second a d.
Theorem YflW {F} root(gate:state 64 F)site xs written second:mapped gate ->w2n written<=w2n second ->YflV root gate site xs written second ->Yhc root gate(fun t=>Yjf t written second)site(strlit "get_code")xs.
Proof.
intros M Order Catalog u b ls rt out t Path Pair Enter Run Good.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Path))as Mu.
pose proof(entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id.
change(b=Yh guestFn_get_code)in Id;subst b.
set(e:=set_locals ls(dec_clock u))in*.
assert(Ret:exists v,out=Some(panSem.Return v)).
{ destruct out as[[| | | |v|tag err|event]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Good;subst tag.
destruct Enter as(vs&_&L&_);rewrite(proj1 Mu)in L;exfalso.
exact(Yip(strlit "get_code")ltac:(vm_compute;reflexivity)_ _ _ _ L e t err(proj1 Mu)Run). }
destruct Ret as(v& ->);destruct Pair as(hp&a&d&H&A&Cap&Gr).
specialize(Catalog u _ ls rt Path Enter hp a d H Gr).
apply(YflU e t hp written second a d v Mu Order H A Cap);[|exact Catalog|exact Run].
apply(YyO u e hp hp _ _ Gr ltac:(lia)eq_refl eq_refl);reflexivity.
Qed.
End QbK3.
Module QbK4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QKD QRD QdY Qat Qa9 Qmv QaB Qad Qae QQs QZ QQ QJ Qjy QaV QoG Q8O Qav QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qs2 QjR QaJ Qaj Qab Qr8 QN QJ Qpl.
Theorem YflX {F}(s t:state 64 F)child warm hp written second a b out:let pair:= [auth_row written a;auth_row second b]in mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 168=Word(Yo warm) ->Ybl s hp warm ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yeq s hp(Yur YnM written)pair -> (forall row,List.In row pair ->Yau(YV row)warm) ->evaluate(Yh guestFn_warm_address,s)=(out,t) ->Yah out ->exists top,Yn t top/\aligned 3 top/\w2n top<=w2n Yy/\ Yeq t top(Yur YnM written)pair.
Proof.
intros pair M Ev Slot Ready H Al Lim Group Peers Run Good.
assert(Ret:exists v,out=Some(panSem.Return v)).
{ destruct out as[[| | | |v|tag err|event]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcDn(strlit "EvmErr")err _ _ Run)as(label&e&u&At& -> &_).
pose proof(YazR YcMz YpA dispatch_nonfee_closed _ _ _ _ warm_address_lookup ltac:(vm_compute;reflexivity))as Ch.
pose proof(YaR _ _ dispatch_nonfee_closed _ _ _ _(proj1 M)Ch At)as Bad;discriminate Bad. }
destruct Ret as(v& ->).
destruct warm_address_facts as(Bd&Tset).
rewrite Bd in Run.
pose proof(fun Hf=>YaG _ _ s t v Hf Run)as RS;destruct(RS eq_refl)as(u&Call&Rt).
destruct(call_none _ _ s u Call)as(body&ls&rt&rv&z&En&Body&Eu).
destruct(YdG s(strlit "htab_set")_ body ls rt _ _ _ 0%nat(strlit "t") (panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab& -> &Etab&Ht).
destruct(YdG s(strlit "htab_set")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)as(kw&_&Ek&Hk).
destruct(YdG s(strlit "htab_set")_ _ ls rt _ _ _ 2%nat(strlit "value")(Const(n2w 1))(proj1 M)En Tset eq_refl eq_refl)as(vw&_&_&Hv).
assert(Etr:tab=Yo warm).
{ pose proof(Yecr s _ child 168 tab Ev Etab)as Sl;rewrite Slot in Sl;injection Sl as E0;exact(eq_sym E0). }
subst tab.
set(e2:=set_locals ls(dec_clock s))in*.
assert(Me2:mapped e2)by exact M.
assert(Ready2:Ybl e2 hp warm).
{ destruct Ready as(Base&Width&Wide&Contents);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ymt s e2 hp hp _ _ _(table_lanes warm)_ Contents ltac:(lia)Width eq_refl eq_refl eq_refl);reflexivity. }
destruct(YIQ(w2n hp)e2 z _ Me2(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Body Logic.I)as(top&Pt&Size).
destruct(Y2t e2 z _ Me2(ex_intro _ hp(conj H Al))Body Logic.I)as(h&P&At);rewrite Pt in P;injection P as<-.
pose proof(YgH(fun _=>false)ltac:(intros f Bad;discriminate Bad)(panLang.Return(Const(n2w 0)))eq_refl u t _ ltac:(rewrite Eu;exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)(proj1 M)))Rt)as Dt.
destruct(evaluate_invariants _ _ _ _ Body)as(Dz&_&Bz&_).
destruct(evaluate_invariants _ _ _ _ Rt)as(Dt' &_&Bt' &_).
assert(Mt:memory t=memory z)by(pose proof(f_equal fst Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Gt:globals t=globals z)by(pose proof(f_equal snd Dt)as E0;cbn in E0;rewrite E0,Eu;reflexivity).
assert(Dmt:memaddrs t=memaddrs s)by(rewrite Dt',Eu;exact Dz).
assert(Bmt:be t=be s)by(rewrite Bt',Eu;exact Bz).
exists top;split;[unfold Yn;rewrite Gt;exact Pt|split;[exact At|split;[exact(proj2 Size)|]]].
apply(YyO s t hp top _ pair Group(proj1 Size)Dmt Bmt).
intros row base n cell In Seg Inside;destruct(proj1(proj1 Group row In))as(Base&Width&Wide&Contents).
destruct(Yh1 s hp _ _ _ _ Contents Base Wide base n Seg)as(L&Len&Hi).
assert(Apart:Yau(fun c k=>c=base/\k=n)warm)by(intros c k x m(-> & ->)Part;exact(Peers row In _ _ _ _ Seg Part)).
rewrite Mt;exact(Ylk e2 z hp warm kw vw rv Ready2 H Lim Me2 Ht Hk Hv Body base n cell L Len Hi(proj1(YfV _ _)Apart base n(conj eq_refl eq_refl))Inside).
Qed.
Theorem warm_peer_frame {F}(s t:state 64 F)child warm hp written second a b out:let pair:= [auth_row written a;auth_row second b]in mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 168=Word(Yo warm) ->Ybl s hp warm ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yeq s hp(Yur YnM written)pair -> (forall row,List.In row pair ->Yau(YV row)warm) ->evaluate(Yh guestFn_warm_address,s)=(out,t) ->Yah out ->Yjf t written second.
Proof.
intros pair M Active Slot Ready H A Cap Gr Peers Run Good.
destruct(YflX s t child warm hp written second a b out M Active Slot Ready H A Cap Gr Peers Run Good)as(top&Pt&Al&Max&Preserved).
exists top,a,b;exact(conj Pt(conj Al(conj Max Preserved))).
Qed.
End QbK4.
Module QbK5.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM SiteTracker Qe0 QJ.
Open Scope N_scope.
Import QaW.
Import QcT QK1.
Lemma YflY {F} mark p(s:state 64 F)q u:lchild p s q u ->mark q=true ->YjT mark p=true.
Proof.
intros Edge Seen;destruct Edge;cbn[YjT];try exact Seen;try solve[apply Bool.orb_true_iff;auto].
destruct(negb _)in Seen;apply Bool.orb_true_iff;auto.
Qed.
Theorem lexical_parent {F} mark parent root(s:state 64 F)q u:mark root=false ->forallb parent(collect_sites(YjT mark)root)=true ->lreach root s q u ->mark q=true ->exists p v,lreach root s p v/\lchild p v q u/\parent p=true.
Proof.
intros Off Parents Visit On;inversion Visit as[|p v q0 u0 Before Edge];subst;[congruence|].
exists p,v;split;[exact Before|split;[exact Edge|]].
rewrite forallb_forall in Parents.
apply Parents;apply(ProofBatch0074.QK1.selected_lexical_site _ _ _ _ _ Before).
exact(YflY _ _ _ _ _ Edge On).
Qed.
End QbK5.
Module QbK6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qe0 QJ SiteTracker QN QT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QcT QaQ QbY Qdc QgI QaM Qab QY6 QK1.
Import QbK5 QaW.
Definition address_key(create:bool):=if create then strlit "ct" else strlit "sender".
Definition YflZ(create:bool):=if create then strlit "compute_contract_address" else strlit "recover_sender_with_chain_id".
Definition address_mark create(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=YflZ create)|_=>false end.
Local Lemma Yfla {F} mark root(s:state 64 F)q u parent:mark root=false ->collect_sites(YjT mark)root=[parent] ->lreach root s q u ->mark q=true ->exists v,lreach root s parent v/\lchild parent v q u.
Proof.
intros Off Only At Seen.
destruct(lexical_parent mark(fun p=>true)root s q u Off ltac:(rewrite Only;reflexivity)At Seen)as(p&v&Before&E&_).
pose proof(ProofBatch0074.QK1.selected_lexical_site _ _ _ _ _ Before(YflY _ _ _ _ _ E Seen))as Member.
rewrite Only in Member;destruct Member as[<-|[]];eauto.
Qed.
End QbK6.
Module QbK7.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QsI Qe0 SiteTracker QJ.
Open Scope N_scope.
Local Opaque evaluate.
Import QaM QpI.
Import Qmv QT Qab.
Import SourceSemantics Parameters.
Definition Yflb(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "warm_address")|_=>false end.
Definition Yflc(p:prog 64):=match p with Seq a _=>Yflb a|_=>false end.
Definition warm_test(p:prog 64):=match p with If _ a _=>Yflc a|_=>false end.
Import QcK.
End QbK7.
Module QbK8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QKD QRD QdY Qat Qa9 Qmv QU Qad Qae QQs QZ QQ QJ QcU QaV QoG Q8O Qav QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Theorem Yfld {F}(s t:state 64 F)child warm hp key written second a b out:let pair:= [auth_row written a;auth_row second b]in mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 168=Word(Yo warm) ->Ya s(strlit "addr")key ->YaT s hp warm ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yaw warm<=24 ->aligned 3 key ->w2n key+24<=w2n hp ->Yau(fun c k=>c=key/\k=24)warm ->Yeq s hp(Yur YnM written)pair -> (forall row,List.In row pair ->Yau(YV row)warm) ->evaluate(Yh guestFn_warm_address,s)=(out,t) ->Yah out ->exists stop moved,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yo moved=Yo warm/\YaT t stop moved/\ Yeq t stop(Yur YnM written)pair/\ (forall row,List.In row pair ->Yau(YV row)moved).
Proof.
intros pair M Ev Slot K Tr H Al Lim Width Ak End Apart Group Peers Run Good.
assert(Ret:exists v,out=Some(panSem.Return v)).
{ destruct out as[[| | | |v|tag err|event]|];try contradiction;[eauto|].
change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcDn(strlit "EvmErr")err _ _ Run)as(label&e&u&At& -> &_).
pose proof(YazR YcMz YpA dispatch_nonfee_closed _ _ _ _ warm_address_lookup ltac:(vm_compute;reflexivity))as Ch.
pose proof(YaR _ _ dispatch_nonfee_closed _ _ _ _(proj1 M)Ch At)as Bad;discriminate Bad. }
destruct Ret as(v& ->).
destruct(Yecs s t child warm hp key v M Ev Slot K Tr H Al Lim Width Ak End Apart Run)as(stop&moved&Top&Al' &Span&Addr&_&_&Row&Move&Keep&Dom&Byte).
assert(Bounds:forall r,List.In r pair ->forall base n,YV r base n ->88<=w2n base/\24<=n/\w2n base+n<=w2n hp).
{ intros r In;destruct(proj1(proj1 Group r In))as(Base&_&Wide&Contents).
exact(Yh1 s hp _ _ _ _ Contents Base Wide). }
exists stop,moved;split;[exact Top|split;[exact Al'|split;[exact Span|split;[exact Addr|split;[exact Row|split]]]]].
- apply(YyO s t hp stop _ pair Group(proj1 Span)Dom Byte).
intros r base n cell In Seg Inside;destruct(Bounds r In _ _ Seg)as(L&Size&Hi).
apply(Keep _ _ _ L Size Hi);[intros c k x m(-> & ->)Part;exact(Peers r In _ _ _ _ Seg Part)|exact Inside].
- intros r In;apply Move;[exact(Peers r In)|intros c k Seg;exact(proj2(proj2(Bounds r In c k Seg)))].
Qed.
End QbK8.
Module QbK9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qav Qlc.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qav.
Import alignment.
Import QbW.
Import panLang.
Import Qack QhA Qab Qdk.
Definition warm_body_mark(p:prog 64):=match p with Seq a _=>Yd85 a|_=>false end.
Definition Yfle(f:funname):=bool_decide(f=strlit "warm_address").
Definition Yflf(p:prog 64):=match p with DecCall _ _ f _ _=>Yfle f|_=>false end.
Local Abbreviation warm_body:=(Yh guestFn_warm_address).
Example warm_entry_origins:Yq5 Yd85 warm_body/\YBi warm_body_mark Ymx Yfle/\ forallb(YaD Yflf(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QbK9.
Module QbKA.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyN QQs Qae Qad QnC QG QY Qaf QJ Qaq SiteTracker Qe0 QU QF4 Qb1Z QQ QT Qac.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QKD QbJ9 Qmv Qat Qa9.
Import QbJX Qdx Qab QHK QpI QRD QZ QbK9 QbW QcT QaW QhA Qam Qpl QbJ2 QnC Qr8 QaJ QcK.
Definition Yflg {F}(en:state 64 F):=forall site u xs b ls rt,reached YcL en site u ->YJ site(strlit "warm_address")xs ->QJ.entry_call u(strlit "warm_address")xs b ls rt ->let e:=set_locals ls(dec_clock u)in exists hp child warm,Yn e hp/\w2n hp<=w2n Yy/\ FLOOKUP(globals e)(strlit "ev")=Some(ValWord child) /\Yl e child 168=Word(Yo warm) /\ Ybl e hp warm/\ (forall gate written second a d,lreach YcL en YkE gate ->lreach YkE gate site u ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->Yeq u hp(Yur YnM written)[auth_row written a;auth_row second d] ->forall row,List.In row[auth_row written a;auth_row second d] ->Yau(YV row)warm).
  Definition Yflh(p:prog 64):=match p with|panLang.Call _ f(panLang.Load One(Op asm.Add[Var Global g;Const off])::_) |DecCall _ _ f(panLang.Load One(Op asm.Add[Var Global g;Const off])::_)_=>bool_decide(f=strlit "htab_set")&&bool_decide(g=strlit "ev")&&bool_decide(off=n2w 168) |_=>false end.
Example warm_setter_parent:Yq5 Yflh(Yh guestFn_warm_address).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yfli {F}(start en st:state 64 F)site key value b ls rt:mapped start ->reached QG.entry_call start YcL en ->Yflg en ->reached YcL en site st ->YJ site(strlit "htab_set")[Ybc(strlit "ev")168;key;value] ->QJ.entry_call st(strlit "htab_set")[Ybc(strlit "ev")168;key;value]b ls rt ->exists hp row,YGP(set_locals ls(dec_clock st))hp row.
Proof.
intros M Root Rows At Here Enter;pose proof(YN _ _(proj1 M)_ _ Root)as Ce.
assert(Mark:Yflh site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
destruct warm_setter_parent as((D&P) &Only&_).
destruct(Ygm _ _ _ D P YcL en st site Ce eq_refl eq_refl At Mark)as(q&s&R&Edge& [Match|(f&args&loc&sh&Bad&_)]);[|discriminate Bad].
pose proof(Yc7 _ _ _ _ _(proj1 M) (reached_trans _ _ _ _ _ _ Root R)Match)as Member.
rewrite Only in Member;destruct Member as[<-|[]].
change(child_run(Seq(panLang.Call(Some(None,None))(strlit "htab_set")(table_arguments warm_addresses))(panLang.Return(Const(n2w 0))))s site st)in Edge.
inversion Edge;subst;try discriminate Mark.
destruct warm_entry_origins as(_& (Db&Pb) &_).
destruct(Ygm _ _ _ Db Pb YcL en st(Yh guestFn_warm_address)Ce eq_refl eq_refl R eq_refl)as(caller&u&Visit&_& [Bad|(f&args&loc&sh&Name&Call&In&Est)]);[discriminate Bad|].
unfold Yfle in Name;apply bool_decide_spec in Name;subst f.
destruct(Rows _ _ _ _ _ _ Visit Call In)as(hp&child&row&H&Max&Ev&Slot&Ready&_).
subst st;set(x:=set_locals loc(dec_clock u))in*.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root R))as Mx.
destruct(YdG x _ _ b ls rt _ _ _ 0%nat(strlit "t")(Ybc(strlit "ev")168)(proj1 Mx)Enter Yfhs eq_refl eq_refl)as(tab&_&Rd&T).
pose proof(Yecr x _ child 168 tab Ev Rd)as WordAt;rewrite Slot in WordAt;injection WordAt as<-.
exists hp,row;split;[exact Mx|split;[exact T|split;[exact H|split;[exact Max|]]]].
destruct Ready as(Base&Width&Wide&Contents);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ymt x(set_locals ls(dec_clock x))hp hp _ _ _(table_lanes row)_ Contents ltac:(lia)Width eq_refl eq_refl eq_refl);reflexivity.
Qed.
Import QaT.
End QbKA.
Module QbKB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ Qaq Qad QcI QG SiteTracker Qae QeS Qca QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import lemmas.
Import extra.
Import QF4 QFr Qjy Qe0 QFt Qkm Qap QJf QeS Qax QdC Qc0 Qfm Qdc QaS QamF Qav Q9z.
Inductive recovery_buffer:=signing_buffer|hash_buffer|point_buffer|address_buffer.
Definition Yflj which:=strlit(match which with signing_buffer=>"buf"|hash_buffer=>"h"|point_buffer=>"pt"|address_buffer=>"addr" end).
Definition Yflk which:N:=match which with signing_buffer=>128|hash_buffer=>32|point_buffer=>64|address_buffer=>24 end.
Definition Yfll(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "alloc")|_=>false end.
Definition Yflm which(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=Yflj which)&&bool_decide(f=strlit "alloc")|_=>false end.
Definition Yfln which(p:prog 64):=match p with|StoreByte _ _=>match which with signing_buffer=>true|_=>false end|Call _ f _|DecCall _ _ f _ _=>match which with|signing_buffer=>existsb(fun n=>bool_decide(f=strlit n))["rlp_put_u256";"rlp_encode_bytes";"rlp_encode_word";"rlp_encode_list_header"] |hash_buffer=>bool_decide(f=strlit "keccak256") |point_buffer=>bool_decide(f=strlit "secp256k1_recover") |address_buffer=>bool_decide(f=strlit "memcpy")end|_=>false end.
Definition buffer_tail which:=match List.find(Yflm which)(subs Ylz)with Some(DecCall _ _ _ _ tail)=>tail|_=>Skip end.
Definition Yflo which:=DecCall(Yflj which)One(strlit "alloc")[panLang.Const(n2w(Yflk which))](buffer_tail which).
Example buffer_checks which:inside_mark(Yflm which)(Yfln which)Ylz=true/\ filter(Yflm which)(subs Ylz)=[Yflo which] /\ keeps_local(Yflj which)(buffer_tail which)&&nobind(Yflj which)(buffer_tail which)=true/\ Yfln which(Yflo which)=false.
Proof. destruct which;vm_compute;repeat split;reflexivity. Qed.
Example alloc_floor_checks:YFd Ylz=true/\ forallb(YaD Yfll Qdc.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yflp {F} which(en u:state 64 F)q low:code en=Yi ->YaJ low(globals en) ->lreach Ylz en q u ->Yfln which q=true ->exists buf,Ya u(Yflj which)buf/\ low<=w2n buf/\ w2n buf+Yflk which<=w2n Yy.
Proof.
intros C Floor Lex Use;destruct(buffer_checks which)as(Inside&Sites&Safe&Off).
destruct(Y5H _ _ _ _ _ _ Inside Lex Use)as(bind&pre&Mark&Visit&Tail).
assert(I:In bind(filter(Yflm which)(subs Ylz)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Mark]).
rewrite Sites in I;destruct I as[<-|[]].
destruct(tdec _ _ _ _ _ _ _ _ _ _ Visit Tail)as[[->_]|(b&ls&rt&val&z&Entry&Run&_&_&Rest)];[change(Yfln which(Yflo which)=true)in Use;congruence|].
destruct(Yqf Yfll Ylz en pre _ low(proj2 alloc_floor_checks)C(proj1 alloc_floor_checks)Floor(Y8 _ _ _ _ Visit)eq_refl)as(hp&H&Low&Cap).
pose proof(Ydb _ _ _ _ C Visit)as Cp.
destruct(Yo1 pre _ _ b ls rt _ _ _[ValWord(n2w(Yflk which))]Cp Yey Entry eq_refl)as(-> & ->).
lazymatch type of Run with evaluate(_,?st)=_=>destruct(Yd8 st z(n2w(Yflk which))val Cp eq_refl Run)as(base&V&Room&Limit& -> &_)end.
change(Yn pre base)in V;unfold Yn in V;rewrite H in V;injection V as<-.
exists hp;split;[unfold Ya;rewrite(YjI _ _ _ _ _ Safe Rest);apply Ypo|].
specialize(Room Cap);assert(Fit:Yflk which<dimword 64)by(destruct which;vm_compute;reflexivity).
rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.
Import Q6D Qr8 QcI.
Theorem Yflq {F}(en u:state 64 F)q xs b ls rt cell:code en=Yi ->YaJ(w2n cell+8)(globals en) ->lreach Ylz en q u ->YJ q(strlit "memcpy")xs ->QJ.entry_call u(strlit "memcpy")xs b ls rt ->YfJ b(set_locals ls(dec_clock u))cell.
Proof.
intros C Floor Lex Here Entry.
assert(Use:Yfln address_buffer q=true)by(destruct q;try contradiction;destruct Here as[->_];reflexivity).
destruct(Yflp address_buffer en u q _ C Floor Lex Use)as(dst&D&Low&Cap).
pose proof(Ygi _ _ _ _ _ _ Lex Here)as I.
change(In xs[[Var Local(strlit "addr");Op asm.Add[Var Local(strlit "h");Const(n2w 12)];Const(n2w 20)]])in I.
destruct I as[<-|[]].
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof(Ydb _ _ _ _ C Lex)as Cu.
destruct(YdG u _ _ _ _ _ _ _ _ 0%nat _ _ Cu Entry Fn eq_refl eq_refl)as(w& -> &Ew&W).
destruct(YdG u _ _ _ _ _ _ _ _ 2%nat _ _ Cu Entry Fn eq_refl eq_refl)as(n&_&Ev&Nw).
change(Ya u(strlit "addr")w)in Ew;change(Ya u(strlit "addr")dst)in D.
unfold Ya in D,Ew;rewrite D in Ew;injection Ew as<-.
change(Some(ValWord(n2w 20))=Some(ValWord n))in Ev;injection Ev as<-.
apply(YdN5 _ dst 20 cell W Nw);[vm_compute;reflexivity| |now left].
change(w2n dst+24<=w2n Yy)in Cap;pose proof(w2n_lt Yy);lia.
Qed.
End QbKB.
Module QbKC.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ Qaf Qaq QY Qad QQ QG SiteTracker QeS QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import lemmas.
Import extra.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf QbEy QeS Qdc QaS Qav Qbs Q9z Qmo Qu3 QG Qan QmQ QcB Qqp Qfd.
Definition Yflr(p:prog 64):=match p with|Call _ f _=>bool_decide(f=strlit "keccak256") |DecCall k _ f _ _=>bool_decide(f=strlit "keccak256")||(bool_decide(k=strlit "written")&&bool_decide(f=strlit "htab_new")) |_=>false end.
Lemma Yfls:forallb(YaD Yflr YL6)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yflt:forallb(YaD Yflr Qlc.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yflu {F} a b(s dest:state 64 F)p:code s=Yi ->excludes_site Yflr YL6 a=true ->Yflr p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya3 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaR _ _ Yfls _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem Yflv {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->Yflr p=true ->reached QG.entry_call s p u ->YaJ(w2n YG)(globals u) /\Yb5 u YcZ YcY YG.
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(Yflu YgO _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(Yflu YnI _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(Yflu Yn3 _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
pose proof(Ybxj entry a b c M Base Mem Sha Sponge)as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed&Early&Marks&Pure).
split;[|exact(YbLQ entry a b c M Base Mem Sha Sponge p u T3)].
refine(Yom YGs c(w2n YG)Cc _ Yflr Yflt Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(YaR _ _ Closed _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
Qed.
Import QbKB Qr8 QDB QgF Qfe QaQ QaV Qmx QaEq.
Definition Yflw(xs:list(exp 64)):=match nth_error xs 2 with|Some(Var Local k)=>bool_decide(k=strlit "h")|_=>false end.
Example recovery_hash_output_check:forallb Yflw(allcalls(strlit "keccak256")Ylz)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yflx {F}(start en u t:state 64 F)q xs b ls rt out cell:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ylz en ->YaJ(w2n cell+8)(globals en) ->w2n YG<=w2n cell ->lreach Ylz en q u ->YJ q(strlit "keccak256")xs ->QJ.entry_call u(strlit "keccak256")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(out,t) ->Yah out ->memory t cell=memory u cell.
Proof.
intros M Base Root Floor Above Lex Here Entry Run Flow.
pose proof(YN _ _(proj1 M)_ _ Root)as Ce.
pose proof(Ydb _ _ _ _ Ce Lex)as C.
assert(Use:Yfln hash_buffer q=true)by(destruct q;try contradiction;destruct Here as[->_];reflexivity).
assert(Mark:Yflr q=true)by(destruct q;try contradiction;destruct Here as[->_];reflexivity).
destruct(Yflp hash_buffer en u q _ Ce Floor Lex Use)as(dst&D&Low&Cap).
destruct(proj2(Yflv start u q M Base Mark(reached_trans _ _ _ _ _ _ Root(Y8 _ _ _ _ Lex))))as(St&Pad&Al&Ap&Sr&Pr).
pose proof(proj1(forallb_forall _ _)recovery_hash_output_check xs(Ygi _ _ _ _ _ _ Lex Here))as Arg.
assert(Third:nth_error xs 2=Some(Var Local(strlit "h"))).
{ clear -Arg;unfold Yflw in Arg;destruct(nth_error xs 2)as[e|];try discriminate Arg;destruct e;try discriminate Arg.
lazymatch goal with|- Some(Var ?sc _)=_=>destruct sc end;try discriminate Arg;apply bool_decide_spec in Arg;congruence. }
pose proof Entry as(vs&Av&Look&_).
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;rewrite C in Look;exfalso.
exact(Yn9 6 _ QaEq.hash_avoids_evm_error _ _ _ _ Look(set_locals ls(dec_clock u))t err C Run). }
destruct(YdG u _ _ _ _ _ _ _ _ 2%nat _ _ C Entry k_decls eq_refl Third)as(w& -> &Ew&W).
change(Ya u(strlit "h")w)in Ew;change(Ya u(strlit "h")dst)in D.
unfold Ya in D,Ew;rewrite D in Ew;injection Ew as<-.
destruct(QbEy.entry3 u _ _ _ _ _ _ _ _ _ _ C k_decls Av Entry)as(ptr&nw&hash&_&_&Loc).
set(e:=set_locals ls(dec_clock u))in*.
assert(Nw:Ya e(strlit "n")(n2w(w2n nw)))by(unfold e;rewrite n2w_w2n,Loc;reflexivity).
change(w2n dst+32<=w2n Yy)in Cap.
refine(Ybnf e t YcZ YcY dst(w2n nw)rv C St Pad W Nw(w2n_lt _)Al Ap ltac:(pose proof(w2n_lt YG);lia)ltac:(pose proof(w2n_lt YG);lia)ltac:(pose proof(w2n_lt Yy);lia)Run(Yjx cell(memory u cell))_ eq_refl).
unfold YzR,YiR,Yok;repeat split;intros x Cell Over;change(x=cell)in Cell;subst x;lia.
Qed.
End QbKC.
Module QbKD.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qav Qrv QaW QT QU QG QJ Qk2 Qv3 QBx Qf9 QQ Qac Qaq QzW QbCT QGy SiteTracker Qap.
Open Scope N_scope.
Definition Yfly:=Yh guestFn_u256_mulmod.
Definition division_boundary(f:funname):=bool_decide(f=strlit "divmnu").
Definition Yflz:=map strlit["u256_to_digits";"u256_mul_full";"u256_mod";"udivmod";"u256_divmod";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"mul64x64";"nlz32";"trap_with";"u256_lt";"u256_limb";"u256_is_zero";"u256_sub"].
Definition Yfm0 f:=existsb(fun k=>bool_decide(k=f))Yflz.
Definition Yfm1:=fcheck division_boundary wreq1 spT Yfm0 statT.
Definition Yfm2 f:=division_boundary f||Yfm0 f.
Definition Yfm3(p:prog 64):=match p with|Store de _=>match Ykr de with Some _=>true|_=>false end|StoreByte _ _=>true|DecCall _ _ f _ _=>bool_decide(f=strlit "alloc") |_=>false end.
Example product_checked:chk division_boundary wreq1 spT Yfm0 statT[] [] []Yfly=true/\ forallb Yfm1 Yflz=true/\ root_keeps Yfly=true/\ excludes_site Yfm3 Yfm2 Yfly=true/\ forallb(YaD Yfm3 Yfm2)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example product_division_route:route_root_ok Yfly YdyF YdyG QGy.scan_body=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfm4 {F}(start en s:state 64 F)p xs:mapped start ->reached QG.entry_call start Yfly en ->okG scratchStart statT en ->reached Yfly en p s ->YJ p(strlit "divmnu")xs ->p=Y1q/\xs=division_args/\exists mm n,Ya s(strlit "mm")mm/\Ya s(strlit "n")n/\1<=w2n n<=8/\w2n n<=w2n mm/\w2n mm<=16.
Proof.
intros M Origin Rooms At Here.
pose proof(path_mapped _ _ _ _ M Origin)as Me;pose proof(proj1 Me)as C.
assert(Sel:YdyG p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];cbn[YdyG];apply bool_decide_spec;reflexivity).
pose proof(Yc7 YdyG _ _ _ _ C At Sel)as I.
assert(G:Ye1 YdyG Yfly=[Y1q])by(exact(proj1 dv_sites_eq)).
rewrite G in I;destruct I as[<-|[]];split;[reflexivity|split;[destruct Here as[_<-];reflexivity|]].
destruct(recover_route_at _ _ _ _ _ _ _(proj1 div_route_ok)product_division_route C At)as(scan&R&Route).
destruct(YfHx true en scan C R)as(buf&k&_&K&K16).
pose proof(YfHz true start en scan(proj1 M)Origin R)as Nz.
refine(YdyL Yfly en scan s k C(path_mapped _ _ _ _ Me R)R _ K K16 Nz Route).
intros ws W;pose proof(okG_reached scratchStart Yfly en C ltac:(vm_compute;reflexivity)Rooms _ _ R(strlit "u256_ws")640 ws(or_introl eq_refl)W);change scratchStart with 2952790016 in*;change(dimword 64)with 18446744073709551616;lia.
Qed.
End QbKD.
Module QbKE.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import list.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QM6 Qca QGy QzW QU QN QT QJ Qk2 Qv3 QEw Qrv Qy9.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Yfm5 {F}(s u:state 64 F)bd ls rt de dv dst v mm n:code s=Yi ->okG scratchStart statT s ->Ya s(strlit "mm")mm ->Ya s(strlit "n")n ->1<=w2n n<=8 ->w2n n<=w2n mm ->w2n mm<=16 -> (forall x span a,In(x,span)[(local_arg "q",128);(local_arg "r",64)] ->eval s x=Some(ValWord a) ->w2n a+span<=scratchStart) ->QJ.entry_call s(strlit "divmnu")division_args bd ls rt ->reached bd(set_locals ls(dec_clock s))(Store de dv)u ->Ykr de=None ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->w2n dst+8*LENGTH(flatten v)<=scratchStart.
Proof.
intros Cs G Hmm Hn N18 Nm M16 Rooms En Rs K D V.
pose proof(entry_sok _ _ _ _ _ _ Cs En)as So.
destruct En as(vs&Args&L&Cl).
unfold division_args in Args;cbn[List.map QGy.local_arg extra.OPT_MMAP eval]in Args.
unfold Ya in Hmm,Hn;rewrite Hmm,Hn in Args.
destruct(FLOOKUP(locals s)(strlit "q"))as[vq|]eqn:Q;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "r"))as[vr|]eqn:Rr;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "u"))as[vu|]eqn:Uu;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "v"))as[vv|]eqn:Vv;[|discriminate Args].
injection Args as<-.
assert(Dd:FLOOKUP Yi(strlit "divmnu")=Some(Yb0B,(Yh guestFn_divmnu,One)))by(vm_compute;reflexivity).
rewrite Cs in L;destruct(Ycrk _ _ _ _ Dd _ _ _ _ L)as(-> & ->).
lazymatch type of Rs with reached _ ?st _ _=>set(e:=st)in*end.
assert(Le:forall x,FLOOKUP(locals e)x=FLOOKUP(FEMPTY|++ZIP(MAP fst Yb0B,[vq;vr;vu;ValWord mm;vv;ValWord n]))x)by reflexivity.
assert(O:okH scratchStart dv_env e).
{ intros x c p0[Eq|[Eq|[]]]Lx;injection Eq as<- <-;rewrite Le in Lx;cbn[Yb0B List.map list.MAP list.ZIP]in Lx;rewrite FLOOKUP_FUPDATE_LIST in Lx;cbn in Lx.
- injection Lx as ->;exact(Rooms _ _ _(or_introl eq_refl)Q).
- injection Lx as ->;exact(Rooms _ _ _(or_intror(or_introl eq_refl))Rr). }
assert(Lm:FLOOKUP(locals e)(strlit "m")=Some(ValWord mm))by(rewrite Le;cbn[Yb0B List.map list.MAP list.ZIP];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ln:FLOOKUP(locals e)(strlit "n")=Some(ValWord n))by(rewrite Le;cbn[Yb0B List.map list.MAP list.ZIP];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Oi:iok dv_ie e).
{ intros x lo hi[Eq|[Eq|[]]];injection Eq as<- <- <-;[exists mm;split;[exact Lm|lia]|exists n;split;[exact Ln|lia]]. }
assert(Rl:rok dv_rl e).
{ intros a b wa wb[Eq|[]]La Lb;injection Eq as<- <-;rewrite Lm in La;rewrite Ln in Lb;injection La as<-;injection Lb as<-;exact Nm. }
exact(YdiW e u scratchStart de dv dst v Cs ltac:(vm_compute;reflexivity)O Oi Rl So G Rs K D V).
Qed.
End QbKE.
Module QbKF.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qta QOi Qv3 Qk2 QvK QG Qaw Qva Qav Qbs QJ QT QQ Qad Qah.
Open Scope N_scope.
Local Opaque evaluate.
Definition Yfm6(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "u256_mulmod")|_=>false end.
Example product_after_setup:forallb(YaD Yfm6 YSS)(functions guestAst)=true/\ init_spine Yfm6 YSS 14 YpZ=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yfm7 input ctxt s0 k p s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)p s ->Yfm6 p=true ->okG scratchStart statT s.
Proof.
intros D Site Mark.
set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yaa _ _ _ D).
pose proof(YeP2 _ _ D)as Init.
destruct(Ya3 _ _ _ _ Site)as[(<- & <-)|(body&main&Edge&Within)];[discriminate Mark|].
inversion Edge;subst.
lazymatch goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Lookup&Time);unfold lookup_code in Lookup;rewrite(proj1 M),entry_declaration in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup]end.
destruct product_after_setup as(Closed&Scan).
lazymatch type of Within with reached _ ?entry _ _=>set(main:=entry)in*end.
destruct(Ybdp Yfm6 YSS 14 YpZ main p s Closed(proj1 M)Scan Mark Within)as(ready&Boot&At).
pose proof(YeP0 main ready M Base Init Boot)as Rooms.
pose proof(YI _ _ _ _ Boot(M:mapped main))as Ready.
exact(okG_reached(w2n Yy)YEb ready(proj1 Ready)(proj2(proj2 portable_precompiles_after_startup))Rooms p s At).
Qed.
End QbKF.
Module QbKG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import list.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qak QbKD QbKE QbKF Qk2 QBx Qf9 QzW Qv3 Qav QG Qaq QJ Qaf QQ QN QT QaCr QcI Q9l Qrv QC9 Qah.
Open Scope N_scope.
Local Opaque evaluate Yi fcheck.
Theorem Yfm8 {F}(start en:state 64 F)addr:mapped start ->reached QG.entry_call start Yfly en ->okG scratchStart statT en ->scratchStart<=w2n addr ->YfJ Yfly en addr.
Proof.
intros M Origin Rooms High.
pose proof(YN _ _(proj1 M)_ _ Origin)as C.
destruct product_checked as(Root&All&Stable&Ex&Cl).
assert(HG:forall p s,reached Yfly en p s ->okG scratchStart statT s)by(exact(okG_reached scratchStart Yfly en C Stable Rooms)).
assert(Fall:forall f,Yfm0 f=true ->Yfm1 f=true).
{ intros f Good;unfold Yfm0 in Good;apply existsb_exists in Good as(k&K&Eq);apply bool_decide_spec in Eq;subst k;exact((proj1(forallb_forall Yfm1 Yflz))All f K). }
assert(Empty:okH scratchStart[]en)by(intros x c a[]).
assert(Shapes:sok[]en)by(intros x sh G;discriminate G).
assert(Stop:forall p s,reached Yfly en p s ->Yfm3 p=false)by(intros;eapply YaR;eassumption).
assert(Alloc:forall y sh args tl s,reached Yfly en(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart).
{ intros y sh args tl s At;pose proof(Stop _ _ At)as Bad;discriminate Bad. }
assert(Hd:scratchStart<dimword 64)by(vm_compute;reflexivity).
apply Ybf5;intros q u Visit;pose proof(Stop _ _ Visit)as No;destruct q;try exact Logic.I.
2:{ discriminate No. }
intros dst v Dest Value.
cbn[Yfm3]in No;destruct(Ykr e)eqn:Off;[discriminate No|].
assert(Bound:w2n dst+8*LENGTH(flatten v)<=scratchStart).
{ destruct(reached_split division_boundary Yfly en _ _ Visit)as[(b0&u0&A)|(b0&u0&p&st&f&xs&b&ls&rt&A&Here&W&Entry&Path)].
- exact(Ydi1 division_boundary wreq1 spT Yfm0 statT scratchStart Yfly en[] []C Hd(N.le_refl _)Alloc Root HG Empty Shapes Fall b0 u0 _ _ u dst v A Off Dest Value).
- unfold division_boundary in W;apply bool_decide_spec in W;subst f.
pose proof(Yk1 _ _ _ _ _ _ _ A)as At;pose proof(YN _ _ C _ _ At)as Cs.
destruct(Yfm4 start en st p xs M Origin Rooms At Here)as(-> & -> &mm&n&Hmm&Hn&N18&Nm&M16).
destruct(Ydi3 division_boundary wreq1 spT Yfm0 statT scratchStart Yfly en[] []C Hd(N.le_refl _)Alloc Root HG Empty Shapes Fall b0 u0 _ st _ _ A Here eq_refl)as(rs&Req&Ranges).
rewrite divmnu_req in Req;injection Req as<-.
exact(Yfm5 st u b ls rt _ _ dst v mm n Cs(HG _ _ At)Hmm Hn N18 Nm M16 Ranges Entry Path Off Dest Value). }
rewrite LENGTH_length in Bound;apply YdI9;[lia|right;lia].
Qed.
Local Transparent Yi.
Theorem Yfm9 input ctxt s0 k p st xs b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start p st ->YJ p(strlit "u256_mulmod")xs ->QJ.entry_call st(strlit "u256_mulmod")xs b ls rt ->scratchStart<=w2n addr ->YfJ b(set_locals ls(dec_clock st))addr.
Proof.
intros D start At Here Entry High.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Mark:Yfm6 p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(Yfm7 input ctxt s0 k p st D At Mark)as Rooms.
assert(Fn:FLOOKUP Yi(strlit "u256_mulmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yfly,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Entry as(vs&Av&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(YN _ _(proj1 M)_ _ At)Fn Look)as ->.
exact(Yfm8 start _ addr M(YVo _ _ _ _ _ _ _ _ _ At Here Entry _ _(reached_root _ _))Rooms High).
Qed.
End QbKG.
Module QbKH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qaf Qaq QN QT QU Qk2 QBx QbEs QN4 Qav Qrv QJ QcI QFt Qr8 SiteTracker.
Open Scope N_scope.
Definition YfmA:=["alloc";"bit_length64";"bswap64";"ec_add_affine";"ec_double";"ec_is_infinity";"ec_mul2";"ec_set_affine";"ec_set_infinity";"ec_to_affine";"fn_inv";"fn_mul";"fp_add";"fp_inv";"fp_mul";"fp_neg";"fp_pow";"fp_reduce";"fp_sqr";"fp_sqrt";"fp_sub";"heap_mark";"heap_release";"max";"mod_half";"mod_sub";"modinv_bin";"secp256k1_decompress_r";"trap_with";"u256_add";"u256_add_carry";"u256_bit";"u256_bit_length";"u256_eq";"u256_from_be";"u256_is_zero";"u256_limb";"u256_lt";"u256_sub"].
Definition YfmB:=map strlit YfmA.
Definition YfmC f:=existsb(fun k=>bool_decide(k=f))YfmB.
Definition YfmD f:=bool_decide(f=strlit "u256_mulmod") ||bool_decide(f=strlit "u256_to_be32").
Definition YfmE f(xs:list(exp 64)):=if bool_decide(f=strlit "u256_mulmod")then Some[]else wreq1 f xs.
Definition YfmF f:=gspec f.
Definition YfmG:=Yh guestFn_secp256k1_recover.
Definition YfmH:=fcheck YfmD YfmE YfmF YfmC[].
Definition YfmI:=YfmB++map strlit["u256_to_be32";"st_be32";"st_be64";"u256_mulmod";"u256_mul_full";"u256_to_digits";"digits_divmod";"digits_len";"digits_to_u256";"div64by32";"divmnu";"mul64x64";"nlz32";"u256_divmod";"u256_mod";"udivmod"].
Definition YfmJ f:=existsb(fun k=>bool_decide(k=f))YfmI.
Definition ev_store(p:prog 64):=match p with Store de _=>match Ykr de with Some _=>true|_=>false end|_=>false end.
Example curve_rooms_checked:chk YfmD YfmE YfmF YfmC[] [] [(strlit "out",64)] []YfmG=true/\ forallb YfmH YfmB=true/\ excludes_site ev_store YfmJ YfmG=true/\forallb(YaD ev_store YfmJ)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YfmK {F}(en:state 64 F)addr:=forall p s xs b ls rt,reached YfmG en p s ->YJ p(strlit "u256_mulmod")xs ->QJ.entry_call s(strlit "u256_mulmod")xs b ls rt ->YfJ b(set_locals ls(dec_clock s))addr.
Local Opaque fcheck Yi guestAst.
Theorem YfmL {F}(en:state 64 F)out addr:code en=Yi ->Ya en(strlit "out")out ->w2n out+64<=scratchStart ->scratchStart<=w2n addr -> (forall y sh xs tl s,reached YfmG en(DecCall y sh(strlit "alloc")xs tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->YfmK en addr ->YfJ YfmG en addr.
Proof.
intros C O Room High Alloc Mul;destruct curve_rooms_checked as(Root&All&Ex&Cl).
apply(YfUm YfmD YfmE YfmF YfmC YfmG en[(strlit "out",64)]addr C Root).
- intros f Good. unfold YfmC in Good. apply existsb_exists in Good as(k&K&Eq). apply bool_decide_spec in Eq;subst k. exact((proj1(forallb_forall YfmH YfmB))All f K).
- intros x c p[Eq|[]]V;injection Eq as<- <-;unfold Ya in O;rewrite O in V;injection V as<-;exact Room.
- exact Alloc.
- intros de dv u At;pose proof(YaR ev_store YfmJ Cl _ _ _ _ C Ex At)as No;cbn[ev_store]in No;destruct(Ykr de);[discriminate No|reflexivity].
- intros b0 u p s f xs b ls rt A Here W Enter(rs&Req&Ranges).
pose proof(Yk1 _ _ _ _ _ _ _ A)as At;pose proof(YN _ _ C _ _ At)as Cs.
apply orb_true_iff in W as[W|W];apply bool_decide_spec in W;subst f;[exact(Mul p s xs b ls rt At Here Enter)|].
destruct xs as[|a[|d[|extra tl]]];cbn[YfmE wreq1]in Req;try discriminate Req.
injection Req as<-.
assert(Fn:FLOOKUP Yi(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be32,One)))by(vm_compute;reflexivity).
destruct(YdG s _ _ b ls rt _ _ _ 1%nat _ _ Cs Enter Fn eq_refl eq_refl)as(w&_&Ew&_).
exact(YfUn s _ b ls rt addr Cs Enter d w eq_refl Ew(Ranges d 32 w(or_introl eq_refl)Ew)High).
- exact High.
Qed.
End QbKH.
Module QbKI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRz QN QT QJ Qaf QY Qad QG SiteTracker Qzu Qak Qae Qaa QeS Qca QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import lemmas.
Import extra.
Import QF4 QFr Qjy Qe0 QqD QFt Qkm Qap QJf Qayq QeS Qax.
Definition no_byte p:=match p:prog 64 with StoreByte _ _=>false|_=>true end.
Lemma YfmM {F}(en u:state 64 F)root de dv:lreach root en(StoreByte de dv)u ->forallb no_byte(subs root)=true ->False.
Proof. intros L Check;pose proof((proj1(forallb_forall _ _))Check _(lreach_sub _ _ _ _ L))as Bad;discriminate Bad. Qed.
Ltac byte_next P L:=let P' :=fresh "P" in let L':=fresh "L" in lazymatch type of L with|lreach(DecCall _ _ _ _ _)_ _ _=>destruct(tdec _ _ _ _ _ _ _ _ _ _ P L)as[[Bad _]|(? & ? & ? & ? & ? &_&_&_&P' &L')];[discriminate Bad|] |lreach(Dec _ _ _ _)_ _ _=>destruct(tdecl _ _ _ _ _ _ _ _ _ P L)as[[Bad _]|(? &_&P' &L')];[discriminate Bad|] |lreach(Seq _ _)_ _ _=>destruct(tseq _ _ _ _ _ _ _ P L)as[[Bad _]|[Left|(? &_&P' &L')]]; [discriminate Bad|exfalso;exact(YfmM _ _ _ _ _ Left eq_refl)|]end;clear P L;rename P' into P;rename L' into L.
Lemma YfmN {F}(s z:state 64 F)xs b ls rt val:code s=Yi ->QJ.entry_call s(strlit "rlp_list_header_len")xs b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->exists n,1<=n<=9/\val=ValWord(n2w n).
Proof.
intros C E Run;pose proof(Qzu.entry_sok s _ xs b ls rt C E)as Sh.
destruct(Sh(strlit "payload_len")One ltac:(vm_compute;reflexivity))as(v&Lv&Sv).
destruct(YeQn _ Sv)as[len ->].
assert(Fn:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
pose proof E as(vs&Av&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
exact(YbFK(set_locals ls(dec_clock s))z len val C Lv Run).
Qed.
Theorem YfmO input ctxt s0 k en u de dv dst addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YNm en ->lreach YNm en(StoreByte de dv)u ->eval u de=Some(ValWord dst) ->scratchStart<=w2n addr ->addr<>byte_align dst.
Proof.
intros D start Origin L Dest High.
assert(C:code en=Yi)by exact(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Origin).
pose proof(lreach_sub _ _ _ _ L)as Full.
pose proof(SiteTracker.lr0 YNm en)as P.
unfold YNm,Yh in L;cbn[guestFn_recover_authority body]in L.
match type of L with lreach ?bd _ _ _=>change(lreach YNm en bd en)in P end.
do 11 byte_next P L.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P L)as[[Bad _]|(b&ls&rt&val&z&Entry&Alloc&Sh&Got&Tail)];[discriminate Bad|].
lazymatch type of P with lreach _ _ _ ?st=>set(pre:=st)in*end.
pose proof(Ydb _ _ _ _ C P)as Cp.
destruct(YdbO input ctxt s0 k _ _ _ _ pre D(reached_trans _ _ _ _ _ _ Origin(Y8 _ _ _ _ P)))as(hp&Ptr&Low&Ceiling&Al).
destruct(Yo1 pre _ _ b ls rt _ _ _[ValWord(n2w 128)]Cp Yey Entry eq_refl)as(-> & ->).
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(Yd8 st z(n2w 128)val Cp eq_refl Alloc)as(base&Hp&Room&Limit& -> &_)end.
change(Yn pre base)in Hp;unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-.
specialize(Room Ceiling);change(w2n(n2w 128:word 64))with 128 in Room.
set(sbuf:=set_var(strlit "buf")_ _)in Got,Tail.
assert(Buf:Ya sbuf(strlit "buf")hp)by(unfold Ya;apply Ypo).
clear P L;rename Tail into L.
lazymatch type of L with lreach ?rest _ _ _=>pose proof(SiteTracker.lr0 rest sbuf)as P end.
repeat lazymatch type of L with|lreach(DecCall _ _(strlit "rlp_list_header_len")_ _)_ _ _=>fail|_=>byte_next P L end.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P L)as[[Bad _]|(hd&env&sh&v&last&E&Run&_&Ph&Lh)];[discriminate Bad|].
lazymatch type of P with lreach _ _ _ ?st=>set(prior:=st)in*end.
assert(B:Ya prior(strlit "buf")hp)by(unfold Ya;lazymatch type of P with lreach ?root ?e _ _=>rewrite(YjI(strlit "buf")root e _ _ eq_refl P)end;exact Buf).
pose proof(Ydb _ _ _ _(Ydb _ _ _ _ C Got)P)as Ch.
destruct(YfmN prior last _ hd env sh v Ch E Run)as(n&Bound& ->).
set(after:=set_var(strlit "hl")_ _)in Ph,Lh.
destruct(tdecl _ _ _ _ _ _ _ _ _ Ph Lh)as[[Bad _]|(ptr&Eval&Ps&Rest)];[discriminate Bad|].
assert(Hb:Ya after(strlit "buf")hp)by(unfold Ya,after;rewrite YkJ by discriminate;exact B).
assert(Hn:Ya after(strlit "hl")(n2w n))by(unfold Ya;apply Ypo).
cbn[eval extra.OPT_MMAP]in Eval;rewrite Hb,Hn in Eval;cbn in Eval;injection Eval as<-.
lazymatch type of Rest with lreach _ ?st _ _=>set(at_start:=st)in*end.
lazymatch type of Rest with lreach ?root ?e _ _=>pose proof(YjI(strlit "start")root e _ _ eq_refl Rest)as Keep end.
assert(I:In(StoreByte de dv)(filter(fun p=>negb(no_byte p))(subs YNm)))by(apply filter_In;split;[exact Full|reflexivity]).
change(In(StoreByte de dv)[StoreByte(Op Galette.cakeml.compiler.encoders.asm.asm.Sub[Var Local(strlit "start");Const(n2w 1)])(Const(n2w 5))])in I.
destruct I as[Eq|[]];injection Eq as<- <-.
cbn[eval extra.OPT_MMAP]in Dest;rewrite Keep in Dest;unfold at_start in Dest;rewrite Ypo in Dest;cbn in Dest;injection Dest as<-.
intro Eq;subst addr.
match type of High with _<=w2n(byte_align ?x)=>pose proof(YeOk x)as Align end.
change(w2n Yy)with scratchStart in Limit.
change(dimword 64)with 18446744073709551616 in*.
change scratchStart with 2952790016 in*.
assert(Nval:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(Add:w2n(hp+n2w 10)%w=w2n hp+10)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(A:w2n(hp+n2w 10-n2w n)%w=w2n hp+10-n)by(rewrite YeTr by(rewrite Add,Nval;lia);rewrite Add,Nval;reflexivity).
assert(Bv:w2n(hp+n2w 10-n2w n-n2w 1)%w=w2n hp+10-n-1).
{ rewrite YeTr by(change(w2n(n2w 1:word 64))with 1;lia);rewrite A;reflexivity. }
replace(n2w 10+n2w 0:word 64)%w with(n2w 10:word 64)in Align,High by reflexivity.
rewrite Bv in Align;lia.
Qed.
End QbKI.
Module QbKJ.
Import alist.
Import Qk2 QbX.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qda QU QN QT Q1N Q1M QRl Qgh QFS QbC QeS Qe0.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YfmP {F} (s z t:state 64 F)buf p k:Ya s(strlit "buf")buf ->Ya s(strlit "p")p ->evaluate(cursor_advance,set_var(strlit "w")(ValWord(n2w k))(set_locals(locals s)z))=(None,t) ->Ya t(strlit "buf")buf/\Ya t(strlit "p")(p+n2w k)%w.
Proof.
intros B P A;split;[|exact(proj1(YbFE s z t p k P A))].
destruct(Yc5 _ _ _ _ A)as(v&_& ->).
unfold Ya;rewrite YuO,YkJ by discriminate;exact B.
Qed.
Lemma YfmQ {F} (s u t:state 64 F)buf p src:code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "p")p ->w2n p+56<=dimword 64 ->evaluate(YQj(strlit "rlp_encode_bytes")[loc "p";src;panLang.Const(n2w 20)],s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->exists k,1<=k<=21/\Ya t(strlit "buf")buf/\Ya t(strlit "p")(p+n2w k)%w.
Proof.
intros C B P Fit E A.
destruct(YbFD _ _ _ _ E)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s src)as[sv|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YOL,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(N:Ya entry(strlit "n")(n2w 20))by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbEs entry z p(n2w 20)val C D N ltac:(change(20<=55);lia)Fit Run)as(k&Bound& -> &_).
exists k;split;[exact Bound|eapply YfmP;eassumption].
Qed.
Lemma YfmR {F} (s u t:state 64 F)buf p src:code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "p")p ->w2n p+9<=dimword 64 ->evaluate(YQj(strlit "rlp_encode_word")[loc "p";src],s)=(None,u) ->evaluate(cursor_advance,u)=(None,t) ->exists k,1<=k<=9/\Ya t(strlit "buf")buf/\Ya t(strlit "p")(p+n2w k)%w.
Proof.
intros C B P Fit E A.
destruct(YbFD _ _ _ _ E)as(vs&pc&ls&sh&val&z&Args&Look&Run& ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s src)as[sv|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y01,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool eqn:Acc in Look;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in Acc as(_&Rel);apply bool_decide_spec in Rel.
assert(Sh:shape_of sv=One)by(exact(eq_sym(Ydhx _ _ 1%nat _ _ Rel eq_refl eq_refl))).
destruct(YfI _ Sh)as(w& ->).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(W:Ya entry(strlit "w")w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbEM entry z p w val C D W Fit Run)as(k&Bound& -> &_).
exists k;split;[exact Bound|eapply YfmP;eassumption].
Qed.
End QbKJ.
Module QbKK.
Import lemmas.
Import extra.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QbKI QFr Qaq QF4 QbKJ SiteTracker QeS Qda QU Qjy Qaa QJf Qe0 QN QT QFt.
Import finite_map.
Open Scope N_scope.
Local Opaque evaluate Yi.
Ltac next_hash_seq P R Here result:=let Left:=fresh "Left" in let P':=fresh "P" in let R':=fresh "R" in destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Left|(? &result&P' &R')]]; [notsite Here|exfalso;pose proof(Ygi _ _ _ _ _ _ Left Here)as Impossible;exact Impossible|];clear P R;rename P' into P;rename R' into R.
Theorem YfmS {F}(en u:state 64 F)q args:code en=Yi -> (forall y sh xs tl s,lreach YNm en(DecCall y sh(strlit "alloc")xs tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->lreach YNm en q u ->YJ q(strlit "keccak256")args -> (exists payload,Ya u(strlit "payload")payload/\w2n payload<=63) /\ (exists h,Ya u(strlit "hl")(n2w h) /\1<=h<=9).
Proof.
intros C HA R Here.
pose proof(SiteTracker.lr0 YNm en)as P.
unfold YNm,Yh in R;cbn[guestFn_recover_authority body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach YNm en bd en)in P end.
do 14 adv P R Here.
next_hash_seq P R Here Init.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Bytes.
destruct(YfVZ en _ _ _ C HA Bytes(conj eq_refl eq_refl))as(_&buf&p&off&B&Pc&Fit&Offset&Small).
pose proof(Ydb _ _ _ _ C P)as Cb.
next_hash_seq P R Here CallB.
next_hash_seq P R Here AdvB.
change scratchStart with 2952790016 in Fit.
destruct(YfmQ _ _ _ buf p _ Cb B Pc ltac:(change(dimword 64)with 18446744073709551616;lia)CallB AdvB)as(k&K&B1&P1).
pose proof(Ydb _ _ _ _ C P)as Cw.
next_hash_seq P R Here CallW.
next_hash_seq P R Here AdvW.
assert(S1:w2n(p+n2w k)%w=w2n p+k)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
destruct(YfmR _ _ _ buf _ _ Cw B1 P1 ltac:(change(dimword 64)with 18446744073709551616;lia)CallW AdvW)as(j&J&B2&P2).
destruct(tdecl _ _ _ _ _ _ _ _ _ P R)as[(-> &_)|(payloadv&V&PP&RR)];[notsite Here|].
destruct(YdHP _ _ _ _ V)as(p2&b10&Ep&Eb& ->).
destruct(YKX _ _ _ _ Eb)as(bufv&ten&Ebuf&Eten&Sum);injection Sum as ->.
cbn[eval]in Ep,Ebuf,Eten;rewrite P2 in Ep;rewrite B2 in Ebuf;injection Ep as<-;injection Ebuf as<-;injection Eten as<-.
split.
2:{ destruct(tdec _ _ _ _ _ _ _ _ _ _ PP RR)as[(-> &_)|(hdr&hls&hrt&hv&hz&He&Hr&_&HP&HR)];[notsite Here|].
destruct(YfmN _ hz _ hdr hls hrt hv(Ydb _ _ _ _ C PP)He Hr)as(h&Bound& ->).
exists h;split;[|exact Bound]. unfold Ya.
lazymatch type of HR with lreach ?root ?s _ _=>rewrite(YjI(strlit "hl")root s _ _ eq_refl HR)end;apply Yrf. }
eexists;split.
- unfold Ya;lazymatch type of RR with lreach ?root ?s _ _=>rewrite(YjI(strlit "payload")root s _ _ eq_refl RR)end;apply Ypo.
- assert(S2:w2n(p+n2w k+n2w j)%w=w2n(p+n2w k)%w+j)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(B10:w2n(buf+n2w 10)%w=w2n buf+10)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
rewrite YeTr by lia;lia.
Qed.
Theorem YfmT {F}(en u:state 64 F)q args a n out:code en=Yi -> (forall y sh xs tl s,lreach YNm en(DecCall y sh(strlit "alloc")xs tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->lreach YNm en q u ->YJ q(strlit "keccak256")args ->extra.OPT_MMAP(eval u)args=Some[ValWord a;ValWord n;ValWord out] ->w2n n<=73.
Proof.
intros C HA R Here Av.
destruct(YfmS en u q args C HA R Here)as[(pay&Pay&S) (h&Hl&H)].
pose proof(Ygi _ _ _ _ _ _ R Here)as I.
change(In args[[Op asm.Sub[loc "start";panLang.Const(n2w 1)];Op asm.Add[loc "payload";loc "hl";panLang.Const(n2w 1)];loc "h"]; [loc "pt";panLang.Const(n2w 64);loc "h"]])in I.
destruct I as[<-|[<-|[]]];destruct(mmap3 _ _ _ _ _ _ _ Av)as(_&Len&_).
- cbn[eval loc extra.OPT_MMAP]in Len;rewrite Pay,Hl in Len;injection Len as<-.
change(w2n(pay+(n2w h+(n2w 1+n2w 0)))%w<=73).
rewrite(proj1 WORD_ADD_0).
assert(B:w2n(n2w h:word 64)=h)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite wadd,Yq;change(dimword 64)with 18446744073709551616 in*;rewrite ?Yq,?B;try lia;change(dimword 64)with 18446744073709551616;lia.
- cbn[eval]in Len;injection Len as<-;vm_compute;discriminate.
Qed.
End QbKK.
Module QbKL.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QbKK QbKI QbKJ QF4 QFr Qaq SiteTracker QeS QU Qjy Qaa QJf Qe0 QN QT QFt.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YfmU {F}(en:state 64 F):=forall y sh xs tl s,lreach YNm en(DecCall y sh(strlit "alloc")xs tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Ltac to_address C HA R Here P buf p off B Pc Fit Offset OffBound:=lazymatch type of R with lreach YNm ?en _ _=>pose proof(SiteTracker.lr0 YNm en)as P end;unfold YNm,Yh in R;cbn[guestFn_recover_authority body]in R;lazymatch type of R with lreach ?bd ?en _ _=>change(lreach YNm en bd en)in P end;do 14 adv P R Here;let Init:=fresh in next_hash_seq P R Here Init;let Bytes:=fresh in pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Bytes;destruct(YfVZ _ _ _ _ C HA Bytes(conj eq_refl eq_refl))as(_&buf&p&off&B&Pc&Fit&Offset&Small).
Theorem nonce_destination {F}(en st:state 64 F)q xs dst nonce:code en=Yi ->YfmU en ->lreach YNm en q st ->YJ q(strlit "rlp_encode_word")xs ->OPT_MMAP(eval st)xs=Some[ValWord dst;ValWord nonce] ->w2n dst+9<=scratchStart.
Proof.
intros C HA R Here Av;to_address C HA R Here P buf p off B Pc Fit Offset OffBound.
pose proof(Ydb _ _ _ _ C P)as Cb;next_hash_seq P R Here CallB;next_hash_seq P R Here AdvB.
change scratchStart with 2952790016 in Fit|-*.
destruct(YfmQ _ _ _ buf p _ Cb B Pc ltac:(change(dimword 64)with 18446744073709551616;lia)CallB AdvB)as(k&K&_&P1).
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Left|(after_run&_&_&Right)]];[notsite Here| |].
2:{ pose proof(Ygi _ _ _ _ _ _ Right Here)as Bad;exact(False_ind _ Bad). }
apply YGb in Left;destruct Left as(-> & ->);destruct Here as[_<-].
cbn[OPT_MMAP]in Av;lazymatch type of P1 with Ya ?s0 _ _=>change(eval s0(Var Local(strlit "p"))=Some(ValWord(p+n2w k)%w))in P1 end;rewrite P1 in Av;destruct(eval _ _)in Av;[injection Av as<- _|discriminate Av].
rewrite Yq;change(dimword 64)with 18446744073709551616;lia.
Qed.
Theorem YfmV {F}(en st:state 64 F)q xs dst payload:code en=Yi ->YfmU en ->lreach YNm en q st ->YJ q(strlit "rlp_encode_list_header")xs ->OPT_MMAP(eval st)xs=Some[ValWord dst;ValWord payload] ->w2n dst+9<=scratchStart.
Proof.
intros C HA R Here Av;to_address C HA R Here P buf p off B Pc Fit Offset OffBound.
lazymatch type of R with lreach ?root ?e _ _=>pose proof(SiteTracker.lr0 root e)as Loc end.
do 4(let I:=fresh in next_hash_seq Loc R Here I).
destruct(tdecl _ _ _ _ _ _ _ _ _ Loc R)as[(-> &_)|(pay&_&Pp&Rp)];[notsite Here|].
destruct(tdec _ _ _ _ _ _ _ _ _ _ Pp Rp)as[(-> &_)|(hd&env&sh&hv&hz&Entry&Run&_&Ph&Rh)];[notsite Here|].
destruct(YfmN _ hz _ hd env sh hv(Ydb _ _ _ _(Ydb _ _ _ _ C P)Pp)Entry Run)as(h&Bound& ->).
destruct(tdecl _ _ _ _ _ _ _ _ _ Ph Rh)as[(-> &_)|(ptr&Value&Ps&Rest)];[notsite Here|].
lazymatch type of Ph with lreach ?root ?e _ ?prior=>assert(Bh:Ya prior(strlit "buf")buf)by(unfold Ya;rewrite(YjI(strlit "buf")root e _ _ eq_refl Ph);exact B)end.
destruct(YdHP _ _ _ _ Value)as(b10&hword&E10&Eh& ->).
destruct(YKX _ _ _ _ E10)as(bv&ten&Eb&Et&Sum);injection Sum as ->.
cbn[eval]in Eb,Et,Eh;rewrite Bh in Eb;rewrite Yrf in Eh;injection Eb as<-;injection Et as<-;injection Eh as<-.
destruct(tseq _ _ _ _ _ _ _ Ps Rest)as[(-> &_)|[Left|(after_run&_&_&Right)]];[notsite Here| |].
2:{ pose proof(Ygi _ _ _ _ _ _ Right Here)as Bad;exact(False_ind _ Bad). }
apply YGb in Left;destruct Left as(-> & ->);destruct Here as[_<-].
cbn[OPT_MMAP eval]in Av;rewrite Ypo in Av;destruct(FLOOKUP _ _)in Av;[injection Av as<- _|discriminate Av].
change scratchStart with 2952790016 in Fit|-*.
assert(HeaderWidth:w2n(n2w h:word 64)=h)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(BufferOffset:w2n(buf+n2w 10)%w=w2n buf+10)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
rewrite YeTr by lia;lia.
Qed.
End QbKL.
Module QbKM.
Import Base Classical.
Import words.
Import string.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import QbKG QbKH QbKK QbKL QG QRz QN QT QJ QY Qaq Qad SiteTracker QF4 QFr Qe0 QeS QU QC9 Qr8 QcI Qax.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YfmW {F}(en st:state 64 F)q xs b ls rt:code en=Yi ->YfmU en ->lreach YNm en q st ->YJ q(strlit "secp256k1_recover")xs ->QJ.entry_call st(strlit "secp256k1_recover")xs b ls rt ->b=YfmG/\exists out,Ya(set_locals ls(dec_clock st))(strlit "out")out/\w2n out+64<=scratchStart.
Proof.
intros C HA R Here Entry;pose proof(Ydb _ _ _ _ C R)as Cs.
pose proof(SiteTracker.lr0 YNm en)as P.
unfold YNm,Yh in R;cbn[guestFn_recover_authority body]in R.
lazymatch type of R with lreach ?bd _ _ _=>change(lreach YNm en bd en)in P end.
repeat lazymatch type of R with|lreach(DecCall(strlit "pt")_ _ _ _)_ _ _=>fail|lreach(Seq _ _)_ _ _=>let E:=fresh in next_hash_seq P R Here E|_=>adv P R Here end.
destruct(HA _ _ _ _ _ P)as(hp&Ptr&Ceiling).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P R)as[(-> &_)|(ba&la&ra&av&az&Ea&Alloc&_&P1&R1)];[notsite Here|].
pose proof(Ydb _ _ _ _ C P)as Ca.
destruct(Yo1 _ _ _ ba la ra _ _ _[ValWord(n2w 64)]Ca Yey Ea eq_refl)as(-> & ->).
lazymatch type of Alloc with evaluate(_,?s0)=_=>destruct(Yd8 s0 az(n2w 64)av Ca ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Alloc)as(base&Hp&Room&Limit& -> &_)end.
change(w2n Yy)with scratchStart in Room,Limit;lazymatch type of Ptr with ?p=Some _=>change(p=Some(ValWord base))in Hp end;rewrite Ptr in Hp;injection Hp as<-.
specialize(Room Ceiling);change(w2n(n2w 64:word 64))with 64 in Room.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P1 R1)as[(-> & ->)|(bb&lb&rb&vb&zb&_&_&_&_&Rest)].
2:{ pose proof(Ygi _ _ _ _ _ _ Rest Here)as Bad;exact(False_ind _ Bad). }
destruct Here as[_<-].
assert(Fn:FLOOKUP Yi(strlit "secp256k1_recover")=Some([(strlit "msg_hash",One);(strlit "r",Comb[One;One;One;One]);(strlit "s",Comb[One;One;One;One]);(strlit "recid",One);(strlit "out",One)],(YfmG,One)))by(vm_compute;reflexivity).
destruct(YdG _ _ _ b ls rt _ _ _ 4%nat _ _ Cs Entry Fn eq_refl eq_refl)as(out& -> &E&Out).
cbn[eval]in E;rewrite Yrf in E;injection E as<-;split;[reflexivity|exists hp;split;[exact Out|lia]].
Qed.
Theorem YfmX input ctxt s0 k en st p xs b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YNm en ->code en=Yi ->YfmU en ->lreach YNm en p st ->YJ p(strlit "secp256k1_recover")xs ->QJ.entry_call st(strlit "secp256k1_recover")xs b ls rt ->scratchStart<=w2n addr ->YfJ b(set_locals ls(dec_clock st))addr.
Proof.
intros D start Origin C HA Lex Here Entry High.
destruct(YfmW en st p xs b ls rt C HA Lex Here Entry)as(-> &out&O&Room).
refine(YfmL _ out addr _ O Room High _ _).
- exact(Ydb _ _ _ _ C Lex).
- intros y sh args tl u Alloc.
pose proof(reached_trans _ _ _ _ _ _ Origin(Y8 _ _ _ _ Lex))as At.
pose proof(YVo _ _ _ _ _ _ _ _ _ At Here Entry _ _ Alloc)as Site.
destruct(YdbO input ctxt s0 k _ _ _ _ u D Site)as(hp&Ptr&_&Low&_);exists hp;auto.
- intros mp ms mx mb ml mr Within Call Enter.
pose proof(reached_trans _ _ _ _ _ _ Origin(Y8 _ _ _ _ Lex))as At.
exact(Yfm9 input ctxt s0 k mp ms mx mb ml mr addr D(YVo _ _ _ _ _ _ _ _ _ At Here Entry _ _ Within)Call Enter High).
Qed.
End QbKM.
Module QbKN.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qak Qsq QN QT QU QbF8 QaCr QcI Qca QFr QF4 SiteTracker QjJ QJf QJ QeS Qe0 Qjy Q1q.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma scalar_store {F}(en st:state 64 F)out de dv d:code en=Yi ->Ya en(strlit "out")out ->lreach YbEd en(StoreByte de dv)st ->eval st de=Some(ValWord d) ->w2n out+32<=dimword 64 ->w2n d<w2n out+32.
Proof.
intros C O L Dest Fit.
assert(Os:Ya st(strlit "out")out)by(unfold Ya;rewrite(YjI(strlit "out")YbEd en _ _ eq_refl L);exact O).
pose proof(SiteTracker.lr0 YbEd en)as P.
unfold YbEd,Yh in L;cbn[guestFn_u256_to_be_min body]in L.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P L)as[[Bad _]|(b&ls&rt&val&z&Entry&Run&_&P1&R1)];[discriminate Bad|].
assert(Fn:FLOOKUP Yi(strlit "u256_byte_length")=Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_byte_length,One)))by(vm_compute;reflexivity).
pose proof Entry as(vs&Av&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
destruct(YbEc(set_locals ls(dec_clock en))z val C Run)as(n& -> &Small).
destruct(tdecl _ _ _ _ _ _ _ _ _ P1 R1)as[[Bad _]|(i0&_&P2&R2)];[discriminate Bad|].
destruct(tseq _ _ _ _ _ _ _ P2 R2)as[[Bad _]|[Left|(w&_&_&Right)]];[discriminate Bad| |].
2:{ pose proof(Qca.lreach_sub _ _ _ _ Right)as[Bad|[]];discriminate Bad. }
destruct(YeOZ _ _ _ _ _ Left)as(head&Wi& [[Bad _]|(g&G&Nz&_&Body)]);[discriminate Bad|].
assert(Ln:Ya head(strlit "len")n).
{ unfold Ya;rewrite(YeTs _ YbEe _ _(strlit "len")eq_refl Wi);rewrite YuO by discriminate;apply Yrf. }
cbn[eval]in G;rewrite Ln in G;destruct(FLOOKUP(locals head)(strlit "i"))as[[[idx]| |]|]eqn:I in G;try discriminate G.
injection G as<-;cbn[asm.word_cmp]in Nz;destruct(word_lo idx n)eqn:Less;[|contradiction Nz;reflexivity].
apply WORD_LO in Less.
lazymatch type of Body with lreach ?p ?s _ _=>pose proof(SiteTracker.lr0 p s)as B end.
destruct(tdecl _ _ _ _ _ _ _ _ _ B Body)as[[Bad _]|(pos&_&B1&L1)];[discriminate Bad|].
destruct(tdec _ _ _ _ _ _ _ _ _ _ B1 L1)as[[Bad _]|(hd&env&sh&v&last&_&_&_&B2&L2)];[discriminate Bad|].
destruct(tseq _ _ _ _ _ _ _ B2 L2)as[[Bad _]|[Leaf|(s3&_&_&Right)]];[discriminate Bad| |].
2:{ pose proof(Qca.lreach_sub _ _ _ _ Right)as[Bad|[]];discriminate Bad. }
destruct(lreach_first _ _ _ _ Leaf)as[(Eq& ->)|(p&s&Edge&_)];[injection Eq as -> ->|inversion Edge].
destruct(YKX _ _ _ _ Dest)as(a&j&Ea&Ej&Sum);injection Sum as ->.
cbn[eval]in Ea,Ej;rewrite Os in Ea;injection Ea as<-;rewrite YkJ,YuO in Ej by discriminate;change(FLOOKUP(locals head)(strlit "i")=Some(ValWord j))in Ej;rewrite I in Ej;injection Ej as<-.
rewrite wadd;lia.
Qed.
Theorem YbXH {F}(en:state 64 F)out addr:code en=Yi ->Ya en(strlit "out")out ->w2n out+32<=w2n addr ->YfJ YbEd en addr.
Proof.
intros C O After;apply Ybf5;intros q st Visit.
destruct(YfVk _ _ _ _ Visit)as[L|(p&s&f&xs&b&ls&rt&Lex&Here&Entry&Path)].
- destruct q;try exact Logic.I.
+assert(Check:forallb(fun x=>match x with Store _ _=>false|_=>true end)(subs YbEd)=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))Check _(Qca.lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
+intros d Dest;pose proof(scalar_store en st out _ _ d C O L Dest ltac:(pose proof(w2n_lt addr);lia)).
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n d/8*8)in Eq;lia.
- assert(Check:forallb(checked_writer_sites(fun _=>false)(fun _ _=>true)5 p)(callees YbEd)=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))Check f(YK4 _ _ _ _(Qca.lreach_sub _ _ _ _ Lex)Here))as Read.
pose proof(YfW6(fun _=>false)(fun _ _=>true)YbEd en addr C ltac:(intros;discriminate)5 p s f xs b ls rt(Y8 _ _ _ _ Lex)Here Read Entry)as S.
destruct q;try exact Logic.I;[exact(fun d v=>proj1 S _ _ _ d v Path)|exact(fun d=>proj2 S _ _ _ d Path)].
Qed.
End QbKN.
Module QbKO.
Import Base Classical.
Import words alignment.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QaCr QaZ QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YfmY {F}(en:state 64 F)dst len addr:Ya en(strlit "dst")dst ->Ya en(strlit "n")len ->w2n len<=55 ->w2n dst<w2n addr ->YOv addr(Yh guestFn_rlp_write_header)en.
Proof.
intros D Len Small After.
unfold Yh;cbn[guestFn_rlp_write_header body];apply Ybf6.
- apply Ybf7.
+apply Ybf6.
*apply Y4k;[|intros q t Step;inversion Step].
intros actual Dest;cbn[eval]in Dest;rewrite D in Dest;injection Dest as<-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n dst/8*8)in Eq;lia.
*intros;apply Y4k;[exact Logic.I|intros q t Step;inversion Step].
+apply Y4k;[exact Logic.I|intros q t Step;inversion Step].
- intros u E;exfalso.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E;rewrite Len in E;cbn[ValWord asm.word_cmp]in E;rewrite word_lo_w2n in E;change(w2n(n2w 55:word 64))with 55 in E.
assert(No:(55<? w2n len)=false)by(apply N.ltb_ge;lia);rewrite No in E;cbn[negb]in E.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(Ya5 _ _ _ _ E)as(z&_&Ret);rewrite evaluate_eqn in Ret;discriminate Ret.
Qed.
End QbKO.
Module QbKP.
Import Base Classical.
Import words alignment.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qca Qda QRl QbKO QN QT QU QJ SiteTracker QeS Qjy QFr Qe0 Qaa QbEy QcI QaCr QAe QbF8.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YfmZ {F}(s:state 64 F)dst len b ls rt:code s=Yi ->Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->entry_call s(strlit "rlp_write_header")[loc "dst";panLang.Const(n2w 128);loc "n"]b ls rt ->b=Yh guestFn_rlp_write_header/\Ya(set_locals ls(dec_clock s))(strlit "dst")dst/\ Ya(set_locals ls(dec_clock s))(strlit "n")len.
Proof.
intros C D N Entry.
assert(Fn:FLOOKUP Yi(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(Yh guestFn_rlp_write_header,One)))by(vm_compute;reflexivity).
destruct(Yo1 s _ _ b ls rt _ _ _[ValWord dst;ValWord(n2w 128);ValWord len]C Fn Entry ltac:(cbn[OPT_MMAP eval loc];rewrite D,N;reflexivity))as(-> & ->).
split;[reflexivity|split];unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem Yfma {F}(en:state 64 F)dst len addr:code en=Yi ->Ya en(strlit "dst")dst ->Ya en(strlit "n")len ->w2n len<=55 ->w2n dst+1+w2n len<=w2n addr ->YfJ YOL en addr.
Proof.
intros C D N Small Room.
assert(Keep:forall p s,lreach YOL en p s ->Ya s(strlit "dst")dst/\Ya s(strlit "n")len).
{ intros p s R;split;unfold Ya;[rewrite(YjI(strlit "dst")YOL en p s eq_refl R);exact D|rewrite(YjI(strlit "n")YOL en p s eq_refl R);exact N]. }
apply Ybf5;intros q u Visit.
destruct(YfVk _ _ _ _ Visit)as[L|(p&s&f&xs&b&ls&rt&Lex&Here&Entry&Path)].
- pose proof(lreach_sub _ _ _ _ L)as Sub;destruct q;try exact Logic.I.
+assert(Check:forallb(fun x=>match x with Store _ _=>false|_=>true end)(subs YOL)=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))Check _ Sub)as Bad;discriminate Bad.
+assert(I:In(StoreByte e e0)(filter(fun x=>match x with StoreByte _ _=>true|_=>false end)(subs YOL)))by(apply filter_In;auto).
change(In(StoreByte e e0)[StoreByte(loc "dst")(loc "b")])in I;destruct I as[Eq|[]];injection Eq as<- <-.
intros d E;cbn[eval loc]in E;rewrite(proj1(Keep _ _ L))in E;injection E as<-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n dst/8*8)in Eq;lia.
- pose proof(SiteTracker.lr0 YOL en)as P.
unfold YOL,Yh in Lex;cbn[guestFn_rlp_encode_bytes body]in Lex.
destruct(tseq _ _ _ _ _ _ _ P Lex)as[(-> &_)|[Left|(m&_&Pm&Rm)]];[notsite Here| |].
{ pose proof(YK4 _ _ _ _(lreach_sub _ _ _ _ Left)Here)as Bad;exact(False_ind _ Bad). }
destruct(Keep _ _ Pm)as(Dm&Nm);pose proof(Ydb _ _ _ _ C Pm)as Cm.
destruct(tdec _ _ _ _ _ _ _ _ _ _ Pm Rm)as[(-> & ->)|(hd&env&sh&v&z&He&Run&_&Pb&Rb)].
+destruct Here as[<- <-];destruct(YfmZ m dst len b ls rt Cm Dm Nm Entry)as(-> &Db&Nb).
exact(YfmY _ dst len addr Db Nb Small ltac:(lia)_ _ Path).
+destruct(YfmZ m dst len hd env sh Cm Dm Nm He)as(-> &Dh&Nh).
destruct(YbEm _ z dst len v Dh Nh Small Run)as(-> &_).
destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|[Left|(w&_&_&Right)]];[notsite Here| |].
2:{ pose proof(YK4 _ _ _ _(lreach_sub _ _ _ _ Right)Here)as Bad;exact(False_ind _ Bad). }
apply YGb in Left;destruct Left as(-> & ->);destruct Here as[<- <-].
pose proof Entry as(vs&Av&_).
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
destruct(QbEy.entry3 _ _ _ _ _ _ _ vs b ls rt(Ydb _ _ _ _ C Pb)Fn Av Entry)as(d&src&n& -> & -> & ->).
destruct(mmap3 _ _ _ _ _ _ _ Av)as(Ad&_&An).
destruct(YKX _ _ _ _ Ad)as(a&h&Ea&Eh&Sum);injection Sum as ->.
cbn[eval]in Ea,Eh,An;rewrite YkJ in Ea,An by discriminate;rewrite Dm in Ea;rewrite Nm in An;rewrite Yrf in Eh;injection Ea as<-;injection An as<-;injection Eh as<-.
lazymatch type of Path with reached _ ?s0 _ _=>set(copy:=s0)in*end.
assert(Dc:Ya copy(strlit "dst")(dst+n2w 1)%w)by(unfold copy,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nc:Ya copy(strlit "n")(n2w(w2n len)))by(rewrite n2w_w2n;unfold copy,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(w2n_lt addr)as Limit.
pose proof(YbfE copy _(w2n len)addr Dc Nc ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite Yq by lia;lia))as S.
destruct q;try exact Logic.I;[exact(fun d v=>proj1 S _ _ _ d v Path)|exact(fun d=>proj2 S _ _ _ d Path)].
Qed.
End QbKP.
Module QbKQ.
Import Base Classical.
Import words.
Import string.
Import finite_map alist.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QF4 QbKN QbKP QRl Qsq Qr8 QN QT QU QbF8 QaCr QcI Qca QFr SiteTracker Qaq QJ QeS Qe0 Qad Qax Qak Q1q QbEy.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yfmb:=Yh guestFn_rlp_put_u256.
Definition Yfmc {F}(en:state 64 F):=forall y sh xs tl s,lreach Yfmb en(DecCall y sh(strlit "alloc")xs tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Lemma Yfmd {F}(en st:state 64 F)dst addr q f xs b ls rt:code en=Yi ->Ya en(strlit "dst")dst ->w2n dst+41<=scratchStart ->scratchStart<=w2n addr ->Yfmc en ->lreach Yfmb en q st ->YJ q f xs ->QJ.entry_call st f xs b ls rt -> (f=strlit "u256_to_be_min" \/f=strlit "rlp_encode_bytes") ->YfJ b(set_locals ls(dec_clock st))addr.
Proof.
intros C D Fit High HA L Here Enter Kind.
pose proof(Ydb _ _ _ _ C L)as Cs.
assert(Ds:Ya st(strlit "dst")dst)by(unfold Ya;rewrite(YjI(strlit "dst")Yfmb en _ _ eq_refl L);exact D).
pose proof(SiteTracker.lr0 Yfmb en)as P.
unfold Yfmb,Yh in L;cbn[guestFn_rlp_put_u256 body]in L.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P L)as[(-> &_)|(bm&lm&rm&mv&mz&_&_&_&P1&R1)]; [destruct Here as[Eq _];destruct Kind as[->| ->];discriminate Eq|].
destruct(HA _ _ _ _ _ P1)as(hp&Ptr&Ceiling).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P1 R1)as[(-> &_)|(ba&la&ra&av&az&Ea&Alloc&_&P2&R2)]; [destruct Here as[Eq _];destruct Kind as[->| ->];discriminate Eq|].
pose proof(Ydb _ _ _ _ C P1)as Ca.
destruct(Yo1 _ _ _ ba la ra _ _ _[ValWord(n2w 32)]Ca Yey Ea eq_refl)as(-> & ->).
lazymatch type of Alloc with evaluate(_,?s0)=_=>destruct(Yd8 s0 az(n2w 32)av Ca ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Alloc)as(base&Hp&Room&Limit& -> &_)end.
change(w2n Yy)with scratchStart in Room,Limit;lazymatch type of Ptr with ?p=Some _=>change(p=Some(ValWord base))in Hp end;rewrite Ptr in Hp;injection Hp as<-.
specialize(Room Ceiling);change(w2n(n2w 32:word 64))with 32 in Room.
assert(Fn:FLOOKUP Yi(strlit "u256_to_be_min")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(YbEd,One)))by(vm_compute;reflexivity).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P2 R2)as[(-> & ->)|(bt&lt0&rt0&nv&nz&Et&Run&_&P3&R3)].
- destruct Here as[<- <-];destruct(YdG _ _ _ b ls rt _ _ _ 1%nat _ _ Cs Enter Fn eq_refl eq_refl)as(out& -> &E&Out).
cbn[eval]in E;rewrite Yrf in E;injection E as<-.
apply(YbXH _ hp addr);[exact Cs|exact Out|lia].
- pose proof(Ydb _ _ _ _ C P2)as Ct;pose proof Et as(vs&Av&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Ct Fn Look)as ->.
lazymatch type of Run with evaluate(_,?s0)=_=>destruct(YfVT s0 nz nv Ct Run)as(n& -> &Small)end.
destruct(tdec _ _ _ _ _ _ _ _ _ _ P3 R3)as[(-> & ->)|(bb&lb&rb&vb&zb&_&_&_&_&Rest)].
2:{ pose proof(YK4 _ _ _ _(Qca.lreach_sub _ _ _ _ Rest)Here)as Bad;destruct Kind as[->| ->];cbn in Bad;destruct Bad as[Bad|[]];discriminate Bad. }
destruct Here as[<- <-];pose proof Enter as(vs2&Av2&_).
assert(Fb:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YOL,One)))by(vm_compute;reflexivity).
destruct(QbEy.entry3 _ _ _ _ _ _ _ vs2 b ls rt Cs Fb Av2 Enter)as(d&src&k& -> & -> & ->).
destruct(mmap3 _ _ _ _ _ _ _ Av2)as(Ed&_&Ek).
cbn[eval]in Ed,Ek;rewrite Ds in Ed;rewrite Yrf in Ek;injection Ed as<-;injection Ek as<-.
apply(Yfma _ dst n addr);[exact Cs| | |lia|lia];unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Theorem Yfme {F}(en:state 64 F)dst addr:code en=Yi ->Ya en(strlit "dst")dst ->w2n dst+41<=scratchStart ->scratchStart<=w2n addr ->Yfmc en ->YfJ Yfmb en addr.
Proof.
intros C D Fit High HA;apply Ybf5;intros q u Visit.
destruct(YfVk _ _ _ _ Visit)as[L|(p&s&f&xs&b&ls&rt&Lex&Here&Entry&Path)].
- assert(Check:forallb(fun x=>match x with Store _ _|StoreByte _ _=>false|_=>true end)(subs Yfmb)=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))Check _(Qca.lreach_sub _ _ _ _ L))as Ok;destruct q;try exact Logic.I;discriminate Ok.
- assert(Check:forallb(fun f=>bool_decide(f=strlit "u256_to_be_min") ||bool_decide(f=strlit "rlp_encode_bytes") ||checked_writer_sites(fun _=>false)(fun _ _=>true)6 p f)(callees Yfmb)=true)by(vm_compute;reflexivity).
pose proof((proj1(forallb_forall _ _))Check f(YK4 _ _ _ _(Qca.lreach_sub _ _ _ _ Lex)Here))as Mark.
repeat rewrite Bool.orb_true_iff in Mark.
assert(S:YfJ b(set_locals ls(dec_clock s))addr).
{ destruct Mark as[Kind|Read].
- apply(Yfmd en s dst addr p f xs b ls rt C D Fit High HA Lex Here Entry);destruct Kind as[K|K];apply bool_decide_spec in K;auto.
- exact(YfW6(fun _=>false)(fun _ _=>true)Yfmb en addr C ltac:(intros;discriminate)6 p s f xs b ls rt(Y8 _ _ _ _ Lex)Here Read Entry). }
destruct q;try exact Logic.I;[exact(fun d v=>proj1 S _ _ _ d v Path)|exact(fun d=>proj2 S _ _ _ d Path)].
Qed.
End QbKQ.
Module QbKR.
Import Base Classical.
Import words alignment.
Import lemmas.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qa7b QaCr QJ Qbs QU QT QN QFw QbC QvV QeS Qjy QJf.
Open Scope N_scope.
Local Opaque evaluate Yi.
Ltac plain:=apply Y4k;[exact Logic.I|intros child child_state Edge0;inversion Edge0].
Lemma Yfmf {F}(s:state 64 F)dst i size addr:Ya s(strlit "dst")dst ->Ya s YbDv i ->0<w2n i<=size ->w2n dst+size<=w2n addr ->YOv addr YbDw s.
Proof.
intros D I Range After;apply Ybf6;[plain|];intros mid Down.
destruct(Yc5 _ _ _ _ Down)as(v&V& ->).
cbn[eval OPT_MMAP]in V;rewrite I in V;injection V as<-.
apply Ybf6;[|intros;plain].
apply Y4k;[|intros child child_state Edge0;inversion Edge0];intros d E.
destruct(YKX _ _ _ _ E)as(a&j&Ea&Ej&Sum);injection Sum as ->.
cbn[eval]in Ea,Ej;rewrite YuO in Ea by discriminate;rewrite D in Ea;rewrite Ypo in Ej;injection Ea as<-;injection Ej as<-.
assert(Pred:w2n(i-n2w 1)%w=w2n i-1)by(rewrite YeTr;change(w2n(n2w 1:word 64))with 1;lia).
assert(B:w2n(dst+(i-n2w 1))%w<w2n addr)by(rewrite wadd;pose proof(w2n_lt addr);lia).
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(dst+(i-n2w 1))%w/8*8)in Eq;lia.
Qed.
Lemma loop_writes {F} dst size addr:w2n dst+size<=w2n addr ->forall(s:state 64 F)i,Ya s(strlit "dst")dst ->Ya s YbDv i ->w2n i<=size ->YOv addr(While(positive_guard YbDv)YbDw)s.
Proof.
intros After s i;remember(w2n i)as rank eqn:Rank;revert s i Rank.
induction rank as[rank IH]using(well_founded_induction N.lt_wf_0).
intros s i ->D I Bound q t At;destruct(Ya3 _ _ _ _ At)as[(<- & <-)|(a&u&Edge&More)];[exact Logic.I|].
assert(Go:forall w,eval s(positive_guard YbDv)=Some(ValWord w) ->w<>n2w 0 ->0<w2n i).
{ intros w G NZ;destruct(Ya7Z _ _ _ G NZ)as(j&J&Pos);unfold Ya in J;rewrite I in J;injection J as<-;exact Pos. }
inversion Edge;subst.
- exact(Yfmf(dec_clock s)dst i size addr D I(conj(Go _ ltac:(eassumption)ltac:(eassumption))Bound)After _ _ More).
- assert(Pos:0<w2n i)by(eapply Go;eassumption).
match goal with Run:evaluate(YbDw,dec_clock s)=(?r,?mid),Allowed:?r=None \/ ?r=Some Continue|- _=>assert(Done:evaluate(YbDw,dec_clock s)=(None,mid))by(destruct Allowed as[->| ->];[exact Run|pose proof(Y40 YbDw eq_refl _ _ _ Run);contradiction])end.
destruct(YbDx(dec_clock s)u dst i size D I(conj Pos Bound)ltac:(pose proof(w2n_lt addr);lia)Done)as(Du&Iu&_).
assert(Pred:w2n(i-n2w 1)%w=w2n i-1)by(rewrite YeTr;change(w2n(n2w 1:word 64))with 1;lia).
exact(IH(w2n(i-n2w 1)%w)ltac:(rewrite Pred;lia)_ _ eq_refl Du Iu ltac:(lia)_ _ More).
Qed.
Theorem Yfmg {F}(s:state 64 F)dst len addr:Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->w2n dst+w2n len<=w2n addr ->YOv addr(Yh guestFn_rlp_put_be)s.
Proof.
intros D N After q t At;destruct(Ya3 _ _ _ _ At)as[(<- & <-)|(a&u&Edge&More)];[exact Logic.I|].
unfold Yh in Edge;cbn[guestFn_rlp_put_be body]in Edge;inversion Edge;subst.
match goal with V:eval s _=Some _|- _=>cbn[eval]in V;rewrite N in V;injection V as<- end.
lazymatch type of More with reached(Seq ?l ?r) ?st _ _=>refine(Ybf6 addr l r st _ _ q t More)end.
apply(loop_writes dst(w2n len)addr After _ len);[unfold Ya;rewrite YuO by discriminate;exact D|apply Ypo|lia].
intros;plain.
Qed.
End QbKR.
Module QbKS.
Import Base Classical.
Import words alignment.
Import lemmas.
Import string.
Import finite_map alist.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qda QbKR Qgh Qa7b QFS QaCr QJ Qbs QN QT QU Qaa QaZ QcI QbEy Qe0 Qep Q1q.
Open Scope N_scope.
Local Opaque evaluate Yi.
Ltac plain_leaf:=apply Y4k;[exact Logic.I|intros edge_p edge_s edge;inversion edge].
Lemma Yfmh {F}(s:state 64 F)dst addr val:Ya s(strlit "dst")dst ->w2n dst<w2n addr ->YOv addr(StoreByte(loc "dst")val)s.
Proof.
intros D After;apply Y4k;[|intros q t Edge;inversion Edge].
intros d E;cbn[eval loc]in E;rewrite D in E;injection E as<-;intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n dst/8*8)in Eq;lia.
Qed.
Lemma Yfmi {F}(s:state 64 F)dst addr guard v tail:Ya s(strlit "dst")dst ->w2n dst<w2n addr ->YOv addr tail s ->YOv addr(Seq(If guard(Seq(StoreByte(loc "dst")v)(panLang.Return(panLang.Const(n2w 1))))Skip)tail)s.
Proof.
intros D After Rest;apply Ybf6.
- apply Ybf7;[apply Ybf6;[exact(Yfmh s dst addr v D After)|intros;plain_leaf]|plain_leaf].
- intros u E;rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;destruct(eval s guard)as[[[w]| |]|];try discriminate E;destruct(negb _).
+destruct(Ya5 _ _ _ _ E)as(z&_&Ret);rewrite evaluate_eqn in Ret;discriminate Ret.
+rewrite evaluate_eqn in E;injection E as<-;exact Rest.
Qed.
Lemma Yfmj {F} prefix key(s:state 64 F)dst len addr:code s=Yi ->Ya s(strlit "dst")dst ->Ya s(strlit "ll")(n2w len) ->len<=8 ->w2n dst+9<=w2n addr ->YOv addr(YbEH prefix key)s.
Proof.
intros C D Ll Bound After;apply Ybf6;[apply(Yfmh _ dst _ _ D);lia|].
intros u Write;pose proof(Yb9Z _ _ _ _ Write)as Lu.
assert(Du:Ya u(strlit "dst")dst)by(unfold Ya;rewrite Lu;exact D).
assert(Lu':Ya u(strlit "ll")(n2w len))by(unfold Ya;rewrite Lu;exact Ll).
apply Ybf6;[|intros;plain_leaf].
intros q t At;destruct(Ya3 _ _ _ _ At)as[(<- & <-)|(body&state0&Edge&More)];[exact Logic.I|].
unfold YbEG in Edge;inversion Edge;subst.
match goal with Entry:entry_call u _ _ _ _ _|- _=>pose proof Entry as(vs&Av&_);assert(Fn:FLOOKUP Yi(strlit "rlp_put_be")=Some([(strlit "dst",One);(strlit "v",One);(strlit "n",One)],(Yh guestFn_rlp_put_be,One)))by(vm_compute;reflexivity);destruct(QbEy.entry3 u _ _ _ _ _ _ vs _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ Write)C)Fn Av Entry)as(d&v&n& -> & -> & ->)end.
destruct(mmap3 _ _ _ _ _ _ _ Av)as(Ed&_&En);rewrite(Ybj _ _ _ _ Du)in Ed;injection Ed as<-.
change(eval u(loc "ll")=Some(ValWord(n2w len)))in Lu';rewrite Lu' in En;injection En as<-.
lazymatch type of More with reached _ ?s0 _ _=>set(en:=s0)in*end.
refine(Yfmg en(dst+n2w 1)%w(n2w len)addr _ _ _ _ _ More).
- unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- unfold Ya,en;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- pose proof(w2n_lt addr);rewrite Yq by lia;rewrite w2n_n2w,N.mod_small;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
Lemma Yfmk {F} prefix key(s:state 64 F)dst w addr:code s=Yi ->Ya s(strlit "dst")dst ->Ya s key w ->w2n dst+9<=w2n addr ->YOv addr(YbEI prefix key)s.
Proof.
intros C D W After q t At;destruct(Ya3 _ _ _ _ At)as[(<- & <-)|(body&state0&Edge&More)];[exact Logic.I|].
unfold YbEI in Edge;inversion Edge;subst.
- match goal with Entry:entry_call s _ _ ?pc ?ls ?rt|- _=>pose proof(YfW6(fun _=>false)(fun _ _=>true) (YbEI prefix key)s addr C ltac:(intros;discriminate)2(YbEI prefix key)s _ _ pc ls rt(reached_root _ _)(conj eq_refl eq_refl)eq_refl Entry)as Safe end.
destruct q;try exact Logic.I;[exact(fun d v=>proj1 Safe _ _ _ d v More)|exact(fun d=>proj2 Safe _ _ _ d More)].
- assert(Fn:FLOOKUP Yi(strlit "rlp_be_len")=Some([(strlit "v",One)],(Yh guestFn_rlp_be_len,One)))by(vm_compute;reflexivity).
match goal with Entry:entry_call s _ _ ?pc ?ls ?rt,Run:evaluate(?pc,_)=(Some(panSem.Return ?v),?z) |- _=>destruct(Yo1 s _ _ pc ls rt _ _ _[ValWord w]C Fn Entry ltac:(cbn[OPT_MMAP eval];rewrite W;reflexivity))as(-> & ->);lazymatch type of Run with evaluate(_,?en)=_=>destruct(YbE1 en z w v ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Run)as(n& -> &Small)end;assert(Cz:code z=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Run);exact C)end.
lazymatch type of More with reached _ ?st _ _=>refine(Yfmj prefix key st dst n addr Cz _ _ Small After q t More)end.
+unfold Ya;rewrite YkJ by discriminate;exact D.
+unfold Ya;apply Yrf.
Qed.
Theorem Yfml {F}(en:state 64 F)dst w addr:code en=Yi ->Ya en(strlit "dst")dst ->Ya en(strlit "w")w ->w2n dst+9<=w2n addr ->YfJ Y01 en addr.
Proof.
intros C D W After;apply Ybf5;do 2(apply(Yfmi en dst addr);[exact D|lia|]).
exact(Yfmk(Op asm.Add[panLang.Const(n2w 128);loc "ll"])(strlit "w")en dst w addr C D W After).
Qed.
Theorem header_writes {F}(en:state 64 F)dst n addr:code en=Yi ->Ya en(strlit "dst")dst ->Ya en(strlit "n")n ->w2n dst+9<=w2n addr ->YfJ(Yh guestFn_rlp_write_header)en addr.
Proof.
intros C D N After;apply Ybf5;apply(Yfmi en dst addr);[exact D|lia|].
exact(Yfmk(Op asm.Add[loc "base";panLang.Const(n2w 55);loc "ll"])(strlit "n")en dst n addr C D N After).
Qed.
End QbKS.
Module QbKT.
Import Base Classical.
Import words.
Import string.
Import finite_map alist.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QbKS QbKL QFS QF4 SiteTracker Qaq QJ Qbs QaCr QcI QFt Qe0 QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Ltac param_word:=unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Lemma Yfmm {F}(en:state 64 F)dst n addr:code en=Yi ->Ya en(strlit "dst")dst ->Ya en(strlit "payload_len")n ->w2n dst+9<=w2n addr ->YfJ(Yh guestFn_rlp_encode_list_header)en addr.
Proof.
intros C D N Room;apply Ybf5;intros q t At.
destruct(Ya3 _ _ _ _ At)as[(<- & <-)|(body&x&Edge&More)];[exact Logic.I|].
unfold Yh in Edge;cbn[guestFn_rlp_encode_list_header panLang.body]in Edge;inversion Edge;subst.
assert(Fn:FLOOKUP Yi(strlit "rlp_write_header")=Some([(strlit "dst",One);(strlit "base",One);(strlit "n",One)],(Yh guestFn_rlp_write_header,One)))by(vm_compute;reflexivity).
match goal with Entry:entry_call en _ _ ?pc ?ls ?rt|- _=>destruct(Yo1 en _ _ pc ls rt _ _ _[ValWord dst;ValWord(n2w 192);ValWord n]C Fn Entry ltac:(cbn[OPT_MMAP eval];rewrite D,N;reflexivity))as(-> & ->)end.
lazymatch type of More with reached _ ?s0 _ _=>pose proof(header_writes s0 dst n addr C ltac:(param_word)ltac:(param_word)Room)as S end.
destruct q;try exact Logic.I;[exact(fun d v=>proj1 S _ _ _ d v More)|exact(fun d=>proj2 S _ _ _ d More)].
Qed.
Theorem Yfmn {F}(en st:state 64 F)p f xs b ls rt addr:code en=Yi ->YfmU en ->lreach YNm en p st ->YJ p f xs ->QJ.entry_call st f xs b ls rt ->(f=strlit "rlp_encode_word" \/f=strlit "rlp_encode_list_header") ->scratchStart<=w2n addr ->YfJ b(set_locals ls(dec_clock st))addr.
Proof.
intros C HA Lex Here Entry Kind High;pose proof(Ydb _ _ _ _ C Lex)as Cs;pose proof Entry as(vs&Av&_).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y01,One)))by(vm_compute;reflexivity).
destruct(QFt.entry2 st _ _ _ _ xs vs b ls rt Cs Fn Av Entry)as(dst&w& -> & -> & ->).
pose proof(nonce_destination en st p xs dst w C HA Lex Here Av).
apply(Yfml _ dst w addr);[exact Cs|param_word|param_word|lia].
- assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
destruct(QFt.entry2 st _ _ _ _ xs vs b ls rt Cs Fn Av Entry)as(dst&n& -> & -> & ->).
pose proof(YfmV en st p xs dst n C HA Lex Here Av).
apply(Yfmm _ dst n addr);[exact Cs|param_word|param_word|lia].
Qed.
End QbKT.
Module QbKU.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QRz QN QT QJ Qaf Qaq QY QcI QG QbF8 QaCr SiteTracker QbFF Q1q QeS Qca QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import lemmas.
Import extra.
Import QF4 Qjy Qe0 QFt Qkm Qap QJf QbEy Qf9 QeS.
Import alist.
Import QbKM QC9 QbKQ Qr8 QbKT QbKP QRl QbKI QbKK QbFH QbEv QbFE.
Example recovery_calls_checked:forall p,forallb(fun f=>bool_decide(f=strlit "secp256k1_recover") ||bool_decide(f=strlit "rlp_put_u256") || (bool_decide(f=strlit "rlp_encode_word") ||bool_decide(f=strlit "rlp_encode_list_header")) ||bool_decide(f=strlit "rlp_encode_bytes") ||bool_decide(f=strlit "keccak256") ||bool_decide(f=strlit "memcpy") ||checked_writer_sites(fun _=>false)(fun _ _=>true)12 p f)(callees YNm)=true.
Proof. intro p;vm_compute;reflexivity. Qed.
Lemma Yfmo {F}(en st:state 64 F)p xs b ls rt addr:code en=Yi ->lreach YNm en p st ->YJ p(strlit "rlp_encode_bytes")xs ->QJ.entry_call st(strlit "rlp_encode_bytes")xs b ls rt ->rlp_only st(strlit "rlp_encode_bytes")xs ->scratchStart<=w2n addr ->YfJ b(set_locals ls(dec_clock st))addr.
Proof.
intros C Lex Here Entry Room High.
pose proof(Ygi _ _ _ _ _ _ Lex Here)as I.
change(In xs[[Var Local(strlit "p");panLang.Load One(Op asm.Add[Var Local(strlit "auth");panLang.Const(n2w 32)]);panLang.Const(n2w 20)]])in I.
destruct I as[<-|[]];pose proof Entry as(vs&Av&_).
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YOL,One)))by(vm_compute;reflexivity).
pose proof(Ydb _ _ _ _ C Lex)as Cs.
destruct(QbEy.entry3 st _ _ _ _ _ _ vs b ls rt Cs Fn Av Entry)as(dst&src&n& -> & -> & ->).
pose proof(Room eq_refl dst src n Av)as Bound.
destruct(mmap3 _ _ _ _ _ _ _ Av)as(_&_&Len);cbn[eval]in Len;injection Len as<-.
apply(Yfma _ dst(n2w 20)addr);[exact Cs| | | |].
- unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- change(20<=55);lia.
- lia.
Qed.
Lemma Yfmp input ctxt s0 k en st p xs b ls rt addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YNm en ->code en=Yi ->lreach YNm en p st ->YJ p(strlit "rlp_put_u256")xs ->QJ.entry_call st(strlit "rlp_put_u256")xs b ls rt ->YfVX st(strlit "rlp_put_u256")xs ->scratchStart<=w2n addr ->YfJ b(set_locals ls(dec_clock st))addr.
Proof.
intros D start Origin C Lex Here Entry Room High.
pose proof(Ygi _ _ _ _ _ _ Lex Here)as I.
change(In xs[[Var Local(strlit "p");panLang.Load(Comb[One;One;One;One])(Op asm.Add[Var Local(strlit "auth");panLang.Const(n2w 0)])]])in I.
destruct I as[<-|[]];pose proof(Ydb _ _ _ _ C Lex)as Cs.
assert(Fn:FLOOKUP Yi(strlit "rlp_put_u256")=Some([(strlit "dst",One);(strlit "v",Comb[One;One;One;One])],(Yfmb,One)))by(vm_compute;reflexivity).
destruct(YdG st _ _ b ls rt _ _ _ 0%nat _ _ Cs Entry Fn eq_refl eq_refl)as(dst& -> &E&Dst).
pose proof Entry as(vs&Av&_);cbn[OPT_MMAP]in Av;rewrite E in Av;destruct(eval st _)as[v|]eqn:V in Av;[injection Av as<-|discriminate Av].
assert(Bound:w2n dst+41<=scratchStart)by(apply(Room eq_refl dst v);cbn[OPT_MMAP];rewrite E,V;reflexivity).
apply(Yfme _ dst addr);[exact Cs|exact Dst|exact Bound|exact High|].
intros y sh args tl u Alloc.
assert(At:reached QG.entry_call start p st)by(exact(reached_trans _ _ _ _ _ _ Origin(Y8 _ _ _ _ Lex))).
pose proof(YVo _ _ _ _ _ _ _ _ _ At Here Entry _ _(Y8 _ _ _ _ Alloc))as Site.
destruct(YdbO input ctxt s0 k _ _ _ _ u D Site)as(hp&Ptr&_&Low&_);exists hp;auto.
Qed.
Theorem Yfmq input ctxt s0 k en addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YNm en ->scratchStart<=w2n addr ->YfJ YNm en addr.
Proof.
intros D start Origin High.
assert(C:code en=Yi)by exact(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Origin).
assert(HA:forall y sh args tl u,lreach YNm en(DecCall y sh(strlit "alloc")args tl)u ->exists hp,FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp) /\ w2n hp<=scratchStart).
{ intros y sh args tl at_alloc Alloc.
destruct(YdbO input ctxt s0 k y sh args tl at_alloc D(reached_trans _ _ _ _ _ _ Origin(Y8 _ _ _ _ Alloc)))as(hp&Ptr&_&Bound&_).
exists hp;auto. }
apply Ybf5;intros q u Visit.
destruct(YfVk _ _ _ _ Visit)as[L|(p&st&f&xs&b&ls&rt&Lex&Here&Entry&Path)].
- destruct q;try exact Logic.I.
+assert(Check:forallb(fun x=>match x with Store _ _=>false|_=>true end)(subs YNm)=true)by reflexivity.
pose proof((proj1(forallb_forall _ _))Check _(lreach_sub _ _ _ _ L))as Bad;discriminate Bad.
+intros dst Dest;exact(YfmO input ctxt s0 k en u _ _ dst addr D Origin L Dest High).
- pose proof((proj1(forallb_forall _ _))(recovery_calls_checked p)f(YK4 _ _ _ _(lreach_sub _ _ _ _ Lex)Here))as Mark.
repeat rewrite Bool.orb_true_iff in Mark.
assert(S:YfJ b(set_locals ls(dec_clock st))addr).
{ destruct Mark as[[[[[[Writer|Put]|Measured]|Bytes]|Hash]|Copy]|Read].
- apply bool_decide_spec in Writer;subst f;exact(YfmX input ctxt s0 k en st p xs b ls rt addr D Origin C HA Lex Here Entry High).
- apply bool_decide_spec in Put;subst f;exact(Yfmp input ctxt s0 k en st p xs b ls rt addr D Origin C Lex Here Entry(proj2(proj2(YfVc en p st _ xs C HA Lex Here)))High).
- apply(Yfmn en st p f xs b ls rt addr C HA Lex Here Entry);[destruct Measured as[M|M];apply bool_decide_spec in M;auto|exact High].
- apply bool_decide_spec in Bytes;subst f;exact(Yfmo en st p xs b ls rt addr C Lex Here Entry(YfVa en st p xs C HA Lex Here)High).
- apply bool_decide_spec in Hash;subst f;pose proof Entry as(vs&Av&_).
destruct(QbEy.entry3 st _ _ _ _ _ xs vs b ls rt(Ydb _ _ _ _ C Lex)k_decls Av Entry)as(a&n&out& -> &_&_).
refine(YfWN input ctxt s0 k p st xs b ls rt addr D(reached_trans _ _ _ _ _ _ Origin(Y8 _ _ _ _ Lex))Entry _ n out Av eq_refl eq_refl _ _ High).
+pose proof(YfmT en st p xs a n out C HA Lex Here Av);change(dimword 64)with 18446744073709551616;lia.
+destruct(YfVc en p st _ xs C HA Lex Here)as(_& (Hash&_) &_);exact(Hash eq_refl _ _ _ Av).
- apply bool_decide_spec in Copy;subst f.
destruct(YfVc en p st _ xs C HA Lex Here)as(Bulk&_).
exact(YfWE st xs b ls rt addr(Ydb _ _ _ _ C Lex)Entry Bulk High).
- exact(YfW6(fun _=>false)(fun _ _=>true)YNm en addr C ltac:(intros;discriminate)12 p st f xs b ls rt(Y8 _ _ _ _ Lex)Here Read Entry). }
destruct q;try exact Logic.I;[exact(fun dst v=>proj1 S _ _ _ dst v Path)|exact(fun dst=>proj2 S _ _ _ dst Path)].
Qed.
End QbKU.
Module QbKV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ Qad SiteTracker Qaa QeS Qca QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import lemmas.
Import extra.
Import QF4 QFr Qjy Qe0 QFt Qkm Qap QJf QeS Qc0 Qdc QaS QamF Q9z.
Import QbKB QbKI.
Definition Yfmr(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(k=strlit "hl")&&bool_decide(f=strlit "rlp_list_header_len")|_=>false end.
Definition Yfms(p:prog 64):=match p with StoreByte _ _=>true|Call _ f _=>bool_decide(f=strlit "rlp_encode_list_header")|_=>false end.
Definition Yfmt:=match List.find Yfmr(subs Ylz)with|Some(DecCall _ _ _ _(Dec _ _ _ tail))=>tail|_=>Skip end.
Definition Yfmu:exp 64:=Op asm.Sub[Op asm.Add[Var Local(strlit "buf");Const(n2w 10)];Var Local(strlit "hl")].
Definition Yb6l:=Dec(strlit "start")One Yfmu Yfmt.
Definition YcV6:=DecCall(strlit "hl")One(strlit "rlp_list_header_len")[Var Local(strlit "payload")]Yb6l.
Example header_position_checks:inside_mark Yfmr Yfms Ylz=true/\ filter Yfmr(subs Ylz)=[YcV6] /\ keeps_local(strlit "buf")Yfmt&&nobind(strlit "buf")Yfmt=true/\ keeps_local(strlit "start")Yfmt&&nobind(strlit "start")Yfmt=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yfmv {F}(en u:state 64 F)q low:code en=Yi ->YaJ low(globals en) ->lreach Ylz en q u ->Yfms q=true ->exists ptr,Ya u(strlit "start")ptr/\ low+1<=w2n ptr/\ w2n ptr+9<=w2n Yy.
Proof.
intros C Floor Lex Use.
assert(Sign:Yfln signing_buffer q=true).
{ clear -Use;destruct q;try discriminate Use;try reflexivity.
cbn[Yfms]in Use;apply bool_decide_spec in Use;subst;reflexivity. }
destruct(Yflp signing_buffer en u q low C Floor Lex Sign)as(buf&Buf&Lo&Hi).
destruct header_position_checks as(Inside&Sites&SafeBuf&SafePtr).
destruct(Y5H _ _ _ _ _ _ Inside Lex Use)as(bind&pre&Mark&Visit&Tail).
assert(I:In bind(filter Yfmr(subs Ylz)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Mark]).
rewrite Sites in I;destruct I as[<-|[]].
destruct(tdec _ _ _ _ _ _ _ _ _ _ Visit Tail)as[[->_]|(b&ls&rt&val&z&Entry&Run&_&P&Rest)];[discriminate Use|].
destruct(YfmN pre z _ b ls rt val(Ydb _ _ _ _ C Visit)Entry Run)as(n&Size& ->).
destruct(tdecl _ _ _ _ _ _ _ _ _ P Rest)as[[->_]|(ptr&Value&_&Body)];[discriminate Use|].
pose proof(YjI _ _ _ _ _ SafeBuf Body)as Bk.
change(Ya u(strlit "buf")buf)in Buf;unfold Ya in Buf;rewrite Bk in Buf.
cbn[set_var set_locals locals]in Buf;rewrite !FLOOKUP_UPDATE in Buf.
change(FLOOKUP(locals pre)(strlit "buf")=Some(ValWord buf))in Buf.
cbn[Yfmu eval extra.OPT_MMAP set_var set_locals locals]in Value;rewrite !FLOOKUP_UPDATE in Value.
cbn in Value;rewrite Buf in Value;injection Value as<-.
eexists;split;[unfold Ya;rewrite(YjI _ _ _ _ _ SafePtr Body);apply Ypo|].
change(w2n buf+128<=w2n Yy)in Hi.
assert(Nval:w2n(n2w n:word 64)=n)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(A:w2n(buf+n2w 10)%w=w2n buf+10)by(apply Yq;pose proof(w2n_lt Yy);lia).
replace(n2w 10+n2w 0:word 64)%w with(n2w 10:word 64)by reflexivity.
rewrite YeTr by lia;lia.
Qed.
Theorem Yfmw {F}(en u:state 64 F)de dv dst cell:code en=Yi ->YaJ(w2n cell+8)(globals en) ->lreach Ylz en(StoreByte de dv)u ->eval u de=Some(ValWord dst) ->cell<>byte_align dst.
Proof.
intros C Floor Lex Dest.
destruct(Yfmv en u _ _ C Floor Lex eq_refl)as(ptr&Start&Low&High).
assert(I:In(StoreByte de dv)(filter(fun p=>negb(no_byte p))(subs Ylz)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Lex)|reflexivity]).
change(In(StoreByte de dv)[StoreByte(Op asm.Sub[Var Local(strlit "start");Const(n2w 1)])(Const(n2w 5))])in I.
destruct I as[Eq|[]];injection Eq as<- <-.
cbn[eval extra.OPT_MMAP]in Dest;rewrite Start in Dest;injection Dest as<-.
intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq.
change(w2n cell=w2n(ptr-n2w 1)%w/8*8)in Eq;rewrite YeTr in Eq by(change(w2n(n2w 1:word 64))with 1;lia).
change(w2n(n2w 1:word 64))with 1 in Eq;lia.
Qed.
End QbKV.
Module QbKW.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ Qaf Qaq QcI QQ QG SiteTracker Q1q Qca.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import lemmas.
Import extra.
Import QF4 Qjy Qe0 QFt QQ Qkm Qap QJf Qdc QaS Qbs Q9z QG Qan Qdx Qfz QpI Qaj QaV Qbo QbKU QbKV QbKB QbKC QEM QbI.
Definition Yfmx(q:prog 64):=Yqe q||match q with StoreByte _ _=>true|_=>false end.
Definition Yfmy f:=bool_decide(f=strlit "secp256k1_recover") ||bool_decide(f=strlit "rlp_put_u256") || (bool_decide(f=strlit "rlp_encode_word") ||bool_decide(f=strlit "rlp_encode_list_header")) ||bool_decide(f=strlit "rlp_encode_bytes").
Example recovery_control_checked:Yfm Yfmx(fun _=>true)Ylz=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfmz {F}(start en:state 64 F)cell:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ylz en ->YaJ(w2n cell+8)(globals en) ->w2n YG<=w2n cell -> (forall q f xs u b ls rt out t,Yfmy f=true ->lreach Ylz en q u ->YJ q f xs ->QJ.entry_call u f xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(out,t) ->Yah out ->memory t cell=memory u cell) ->forall out t,evaluate(Ylz,en)=(out,t) ->YaX out ->memory t cell=memory en cell.
Proof.
intros M Base Root Floor Above Pending out t Run Flow.
pose proof(YN _ _(proj1 M)_ _ Root)as C.
set(P:=fun u:state 64 F=>memory u cell=memory en cell).
assert(Move:forall x y:state 64 F,Yx y=Yx x ->P x ->P y).
{ intros x y Eq H;injection Eq as Mem _;unfold P in*;now rewrite Mem. }
refine(Yeu5 Ylz en P Move Yfmx(fun _=>true)_ _ _ recovery_control_checked en out t ltac:(constructor)eq_refl Run Flow).
- intros q Leaf;unfold Yfmx in Leaf;apply Bool.orb_true_iff in Leaf as[N|B].
+exact(ProofBatch0063.Qfz.Ydgi _ _ P Move C q N).
+destruct q;try discriminate B;intros u result v Lex Old Eval _.
assert(S:YfJ(StoreByte e e0)u cell).
{ split;intros a val s dst;intro H.
- intros R;exfalso;destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(? & ? &Bad&_)];inversion Bad.
- destruct(Ya3 _ _ _ _ H)as[(Eq& ->)|(p&st&Bad&_)];[injection Eq as<- <-|inversion Bad].
exact(Yfmw en _ _ _ dst cell C Floor Lex). }
exact(eq_trans(proj1(YaxI _ _ _ S) (StoreByte e e0)eq_refl _ _ _(reached_root _ _)Eval)Old).
- intros q f xs _ Here u b ls rt result v Lex Old Enter Ev Good.
refine(eq_trans _ Old).
pose proof((proj1(forallb_forall _ _))(recovery_calls_checked q)f(YK4 _ _ _ _(lreach_sub _ _ _ _ Lex)Here))as Mark.
change(Yfmy f||bool_decide(f=strlit "keccak256") ||bool_decide(f=strlit "memcpy") ||checked_writer_sites(fun _=>false)(fun _ _=>true)12 q f=true)in Mark.
repeat rewrite Bool.orb_true_iff in Mark.
assert(Cu:code u=Yi)by exact(Ydb _ _ _ _ C Lex).
assert(Cell:YfJ b(set_locals ls(dec_clock u))cell ->memory v cell=memory u cell).
{ intros[Ws Bs];refine(YcMR b(set_locals ls(dec_clock u))cell 0 Cu _(b,_) (reached_root _ _) (QbI.checked_callee _ _ _ _ _ _ Cu Enter)_ v Ev(N.le_0_l _)).
split;[intros a val st dst vv R _;exact(Ws _ _ _ _ _ R)|intros a val st dst R _;exact(Bs _ _ _ _ R)]. }
destruct Mark as[[[Rest|Hash]|Copy]|Read].
+exact(Pending _ _ _ _ _ _ _ _ _ Rest Lex Here Enter Ev Good).
+apply bool_decide_spec in Hash;subst f;exact(Yflx _ _ _ _ _ _ _ _ _ _ _ M Base Root Floor Above Lex Here Enter Ev Good).
+apply bool_decide_spec in Copy;subst f;apply Cell;exact(Yflq _ _ _ _ _ _ _ _ C Floor Lex Here Enter).
+apply Cell;exact(YfW6(fun _=>false)(fun _ _=>true)Ylz en cell C ltac:(intros;discriminate)12 q u f xs b ls rt(Y8 _ _ _ _ Lex)Here Read Enter).
Qed.
End QbKW.
Module QbKX.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ Qaq Qad QG SiteTracker QeS Qca.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import lemmas.
Import extra.
Import QF4 Qjy Qe0 QFt Qkm Qap QJf QeS Qdc QaS Q9z.
Import QbKB QbKI.
Import alist.
Import QbKV Qb1S Qmx QaV Qbe QbKT.
Definition Yfn0(p:prog 64):=match p with DecCall _ _ f _ _=>negb(bool_decide(f=strlit "rlp_encode_list_header"))|_=>true end.
Example header_site_forms:forallb Yfn0(subs Ylz)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yfn1 {F}(en u t:state 64 F)q xs b ls rt out cell:code en=Yi ->YaJ(w2n cell+8)(globals en) ->lreach Ylz en q u ->YJ q(strlit "rlp_encode_list_header")xs ->QJ.entry_call u(strlit "rlp_encode_list_header")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(out,t) ->Yah out ->memory t cell=memory u cell.
Proof.
intros C Floor Lex Here Enter Run Flow.
pose proof(Ydb _ _ _ _ C Lex)as Cu.
pose proof Enter as(vs&Av&Look&_).
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;rewrite Cu in Look;exfalso.
exact(Yn9 6(strlit "rlp_encode_list_header")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock u))t err Cu Run). }
assert(Use:Yfms q=true).
{ pose proof(proj1(forallb_forall _ _)header_site_forms q(lreach_sub _ _ _ _ Lex))as Form.
clear -Here Form;destruct q;try contradiction;destruct Here as[->_];[reflexivity|discriminate Form]. }
destruct(Yfmv en u q _ C Floor Lex Use)as(ptr&Start&Low&High).
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_list_header")=Some([(strlit "dst",One);(strlit "payload_len",One)],(Yh guestFn_rlp_encode_list_header,One)))by(vm_compute;reflexivity).
destruct(QFt.entry2 u _ _ _ _ xs vs b ls rt Cu Fn Av Enter)as(dst&n& -> & -> & ->).
pose proof(Ygi _ _ _ _ _ _ Lex Here)as I.
change(In xs[[Var Local(strlit "start");Var Local(strlit "payload")]])in I.
destruct I as[<-|[]];cbn[OPT_MMAP eval]in Av;rewrite Start in Av;destruct(FLOOKUP _ _)in Av;[injection Av as<- _|discriminate Av].
lazymatch type of Run with evaluate(_,?s)=_=>destruct(Yeet s t ptr n rv Cu ltac:(param_word)ltac:(param_word)ltac:(pose proof(w2n_lt Yy);lia)Run)as(k&_&_&_&Cells)end.
apply(Cells cell);left;lia.
Qed.
End QbKX.
Module QbKY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ Qaq QG SiteTracker QeS QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import lemmas.
Import extra.
Import QF4 Qjy Qe0 QFt Qkm Qap QJf QbEy QeS QdC Qdc QaS Q9z.
Import QbKB QbKI.
Import alist.
Import Qmx QaV Qbe QbKT QbKL QRl QbEy.
Lemma Yfn2 {F}(en:state 64 F)low:code en=Yi ->YaJ low(globals en) ->YfmU en.
Proof.
intros C Floor y sh xs tl s At.
destruct(Yqf Yfll Ylz en s(DecCall y sh(strlit "alloc")xs tl)low(proj2 alloc_floor_checks)C(proj1 alloc_floor_checks)Floor(Y8 _ _ _ _ At)eq_refl)as(h&H&_&Cap).
exists h;split;assumption.
Qed.
Theorem Yfn3 {F}(en u t:state 64 F)q xs b ls rt out cell:code en=Yi ->YaJ(w2n cell+8)(globals en) ->lreach Ylz en q u ->YJ q(strlit "rlp_encode_bytes")xs ->QJ.entry_call u(strlit "rlp_encode_bytes")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(out,t) ->Yah out ->memory t cell=memory u cell.
Proof.
intros C Floor Lex Here Enter Run Flow.
pose proof(Ydb _ _ _ _ C Lex)as Cu;pose proof Enter as(vs&Av&Look&_).
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;rewrite Cu in Look;exfalso.
exact(Yn9 8(strlit "rlp_encode_bytes")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock u))t err Cu Run). }
assert(Use:Yfln signing_buffer q=true)by(clear -Here;destruct q;try contradiction;destruct Here as[->_];reflexivity).
destruct(Yflp signing_buffer en u q _ C Floor Lex Use)as(base&Buf&Low&High).
destruct(YfVZ en u q xs C(Yfn2 _ _ C Floor)Lex Here)as(_&buf&p&off&B&Pc&Fit&Offset&Small).
change(Ya u(strlit "buf")base)in Buf;unfold Ya in Buf,B;rewrite B in Buf;injection Buf as<-.
pose proof(Ygi _ _ _ _ _ _ Lex Here)as I.
change(In xs[[Var Local(strlit "p");panLang.Load One(Op asm.Add[Var Local(strlit "auth");panLang.Const(n2w 32)]);panLang.Const(n2w 20)]])in I.
destruct I as[<-|[]].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YOL,One)))by(vm_compute;reflexivity).
destruct(QbEy.entry3 u _ _ _ _ _ _ vs b ls rt Cu Fn Av Enter)as(dst&src&n& -> & -> & ->).
destruct(mmap3 _ _ _ _ _ _ _ Av)as(Ed&_&Len);cbn[eval]in Len,Ed;rewrite Pc in Ed;injection Ed as<-;injection Len as<-.
lazymatch type of Run with evaluate(_,?s)=_=>destruct(YbEs s t p(n2w 20)rv Cu ltac:(param_word)ltac:(param_word)ltac:(change(20<=55);lia)ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run)as(k&_&_&_&Cells)end.
apply(Cells cell);left;lia.
Qed.
End QbKY.
Module QbKZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ Qaq QG SiteTracker Qaa QeS QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import lemmas.
Import extra.
Import QF4 QFr Qjy Qe0 QFt Qkm Qap QJf QeS Qdc QaS Q9z.
Import QbKB QbKI.
Import alist.
Import Qmx QaV Qbe QbKT QFS QbKY QbKJ QbKL QbKK Qgh.
Theorem Yfn4 {F}(en st:state 64 F)q xs dst nonce low:code en=Yi ->YaJ low(globals en) ->lreach YNm en q st ->YJ q(strlit "rlp_encode_word")xs ->OPT_MMAP(eval st)xs=Some[ValWord dst;ValWord nonce] ->low<=w2n dst/\ w2n dst+9<=scratchStart.
Proof.
intros C Floor R Here Av;pose proof(Yfn2 _ _ C Floor)as HA;to_address C HA R Here P buf p off B Pc Fit Offset OffBound.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as AtBytes.
destruct(Yflp signing_buffer en _ _ low C Floor AtBytes eq_refl)as(base&Buf&Lo&_).
change(Yflj signing_buffer)with(strlit "buf")in Buf;unfold Ya in B,Buf;rewrite B in Buf;injection Buf as<-.
pose proof(Ydb _ _ _ _ C P)as Cb;next_hash_seq P R Here CallB;next_hash_seq P R Here AdvB.
change scratchStart with 2952790016 in Fit|-*.
destruct(YfmQ _ _ _ buf p _ Cb B Pc ltac:(change(dimword 64)with 18446744073709551616;lia)CallB AdvB)as(k&K&_&P1).
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Left|(after_run&_&_&Right)]];[notsite Here| |].
2:{ pose proof(Ygi _ _ _ _ _ _ Right Here)as Bad;exact(False_ind _ Bad). }
apply YGb in Left;destruct Left as(-> & ->);destruct Here as[_<-].
cbn[OPT_MMAP]in Av;lazymatch type of P1 with Ya ?s0 _ _=>change(eval s0(Var Local(strlit "p"))=Some(ValWord(p+n2w k)%w))in P1 end;rewrite P1 in Av;destruct(eval _ _)in Av;[injection Av as<- _|discriminate Av].
rewrite Yq;change(dimword 64)with 18446744073709551616;lia.
Qed.
Theorem Yfn5 {F}(en u t:state 64 F)q xs b ls rt out cell:code en=Yi ->YaJ(w2n cell+8)(globals en) ->lreach Ylz en q u ->YJ q(strlit "rlp_encode_word")xs ->QJ.entry_call u(strlit "rlp_encode_word")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(out,t) ->Yah out ->memory t cell=memory u cell.
Proof.
intros C Floor Lex Here Enter Run Flow.
pose proof(Ydb _ _ _ _ C Lex)as Cu;pose proof Enter as(vs&Av&Look&_).
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;rewrite Cu in Look;exfalso.
exact(Yn9 6(strlit "rlp_encode_word")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock u))t err Cu Run). }
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y01,One)))by(vm_compute;reflexivity).
destruct(QFt.entry2 u _ _ _ _ xs vs b ls rt Cu Fn Av Enter)as(dst&w& -> & -> & ->).
destruct(Yfn4 en u _ _ _ _ _ C Floor Lex Here Av)as(Lo&Hi).
lazymatch type of Run with evaluate(_,?s)=_=>destruct(YbEM s t dst w rv Cu ltac:(param_word)ltac:(param_word)ltac:(change scratchStart with 2952790016 in Hi;change(dimword 64)with 18446744073709551616;lia)Run)as(k&_&_&_&Cells)end.
apply(Cells cell);now left.
Qed.
End QbKZ.
Module QbKa.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ Qad SiteTracker QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import lemmas.
Import extra.
Import QF4 Qjy Qe0 QFt Qkm Qap QJf Qax Qdc.
Import QbKB QbKI.
Import alist.
Import Qbe QbKT QbKL QRl.
Import list.
Import QU8 QaQ QRl Qsq Qgh QaB.
Lemma Yfn6 {F}(s t:state 64 F)(d hp cell:word 64)ret:code s=Yi ->Ya s(strlit "dst")d ->w2n d+56<=dimword 64 ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n cell+8<=w2n hp ->w2n cell+8<=w2n d ->evaluate(Yh guestFn_rlp_put_u256,s)=(Some(panSem.Return ret),t) ->memory t cell=memory s cell.
Proof.
intros C D Fit Hp Hl HpLo DLo E;unfold Yh in E;cbn[guestFn_rlp_put_u256 body]in E.
change(w2n Yy)with 2952790016 in Hl.
  destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs1&pc1&ls1&sh1&mk&z1&u1&Args1&Look1&B1&E1& ->).
cbn[extra.OPT_MMAP]in Args1;injection Args1 as<-.
assert(Fm:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look1;rewrite C,Fm in Look1;destruct(_&&_)%bool in Look1;[injection Look1 as<- <- <-|discriminate Look1].
unfold Yh in B1;cbn[guestFn_heap_mark body]in B1.
lazymatch type of B1 with evaluate(_,?st)=_=>assert(V1:eval st(Var Global(strlit "heap_ptr"))=Some(ValWord hp))by(cbn[eval];exact Hp)end.
destruct(YmR _ _ _ _ _ V1 B1)as(-> & ->).
set(s1:=set_var(strlit "mark")_ _)in E1.
assert(C1:code s1=Yi)by exact C.
  destruct(Ybd _ _ _ _ _ _ _ _ E1)as(vs2&pc2&ls2&sh2&tv&z2&u2&Args2&Look2&B2&E2& ->).
cbn[extra.OPT_MMAP eval]in Args2;injection Args2 as<-.
unfold lookup_code in Look2;rewrite C1,Yey in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
lazymatch type of B2 with evaluate(_,?st)=_=>destruct(Yd8 st z2(n2w 32)tv C1 ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)B2)as(p0&Hp0&_&_& -> &AllocMem&_)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p0))in Hp0;rewrite Hp in Hp0;injection Hp0 as<-.
set(s2:=set_var(strlit "tmp")_ _)in E2.
assert(C2:code s2=Yi)by(unfold s2;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ B2);exact C1).
  destruct(Ybd _ _ _ _ _ _ _ _ E2)as(vs3&pc3&ls3&sh3&nv&z3&u3&Args3&Look3&B3&E3& ->).
assert(Lt2:FLOOKUP(locals s2)(strlit "tmp")=Some(ValWord hp))by(unfold s2;exact(Yrf _ _ _ _)).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Lt2 in Args3.
destruct(FLOOKUP(locals s2)(strlit "v"))as[vv|]in Args3;[|discriminate Args3];injection Args3 as<-.
assert(Ftb:FLOOKUP Yi(strlit "u256_to_be_min")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be_min,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look3;rewrite C2,Ftb in Look3;destruct(_&&_)%bool in Look3;[injection Look3 as<- <- <-|discriminate Look3].
lazymatch type of B3 with evaluate(_,?st)=_=>destruct(YbEj st z3 hp nv C2 ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(change(dimword 64)with 18446744073709551616;lia)B3)as(len& -> &Len&_&ScalarMem)end.
set(s3:=set_var(strlit "n")_ _)in E3.
assert(C3:code s3=Yi)by(unfold s3;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ B3);exact C2).
  destruct(Ybd _ _ _ _ _ _ _ _ E3)as(vs4&pc4&ls4&sh4&wv&z4&u4&Args4&Look4&B4&E4& ->).
assert(Ld3:FLOOKUP(locals s3)(strlit "dst")=Some(ValWord d))by(unfold s3,s2,s1;rewrite !YkJ by discriminate;exact D).
assert(Lt3:FLOOKUP(locals s3)(strlit "tmp")=Some(ValWord hp))by(unfold s3;rewrite YkJ by discriminate;exact Lt2).
assert(Ln3:FLOOKUP(locals s3)(strlit "n")=Some(ValWord len))by(unfold s3;exact(Yrf _ _ _ _)).
cbn[extra.OPT_MMAP eval]in Args4;rewrite Ld3,Lt3,Ln3 in Args4;injection Args4 as<-.
assert(Frb:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_rlp_encode_bytes,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look4;rewrite C3,Frb in Look4;destruct(_&&_)%bool in Look4;[injection Look4 as<- <- <-|discriminate Look4].
lazymatch type of B4 with evaluate(_,?st)=_=>destruct(YbEs st z4 d len wv C3 ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)ltac:(lia)Fit B4)as(k&Kb& -> &_&BytesMem)end.
  set(s4:=set_var(strlit "w")_ _)in E4.
pose proof(fun H=>QaB.YaG _ _ _ _ _ H E4)as RS;destruct(RS eq_refl)as(u5&Rel&Ret).
destruct(call_none _ _ _ _ Rel)as(b5&ls5&rt5&v5&z5&En5&Eb5& ->).
pose proof En5 as(vals&_&Lookup&_).
assert(C4:code s4=Yi)by(unfold s4;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ B4);exact C3).
rewrite C4 in Lookup.
assert(Rm:memory z5 cell=memory s4 cell)by exact(YdWK b5(set_locals ls5(dec_clock s4)) (Yjx cell(memory s4 cell))3 C4(strlit "heap_release")vals b5 ls5 rt5 ltac:(vm_compute;reflexivity)Lookup _ _ _(reached_root _ _)Eb5 eq_refl).
rewrite evaluate_eqn in Ret;cbn[evaluate_body]in Ret;destruct(eval _ _)in Ret;[destruct(_<=?_)in Ret|];try discriminate Ret;injection Ret as _<-.
change(memory z5 cell=memory s cell);rewrite Rm.
change(memory z4 cell=memory s cell);rewrite(BytesMem cell(or_introl DLo)).
change(memory z3 cell=memory s cell);rewrite(ScalarMem cell(or_introl HpLo)).
change(memory z2 cell=memory s cell);rewrite AllocMem;reflexivity.
Qed.
End QbKa.
Module QbKb.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QN QT QJ Qaq Qad QG SiteTracker QeS QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import lemmas.
Import extra.
Import QF4 QFr Qjy Qe0 QFt Qkm Qap QJf QeS Qax QdC Qdc QaS Q9z.
Import QbKB QbKI.
Import alist.
Import Qmx QaV Qbe QbKT QbKL Qr8.
Import list.
Import QaQ QbKa QbKQ QbKB.
Theorem Yfn7 {F}(e u t:state 64 F)q args b ls rt out cell:code e=Yi ->YaJ(w2n cell+8)(globals e) ->lreach Ylz e q u ->YJ q(strlit "rlp_put_u256")args ->QJ.entry_call u(strlit "rlp_put_u256")args b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(out,t) ->Yah out ->memory t cell=memory u cell.
Proof.
intros Ce Floor R Here Entry Run Flow;pose proof(Ydb _ _ _ _ Ce R)as Cu.
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;pose proof Entry as(vs&_&Look&_);rewrite Cu in Look;exfalso.
exact(Yn9 9(strlit "rlp_put_u256")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock u))t err Cu Run). }
unfold Ylz in R.
pose proof(SiteTracker.lr0(Yh guestFn_recover_authority)e)as P.
unfold Yh in R;cbn[guestFn_recover_authority body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_recover_authority)e bd e)in P end.
do 11 adv P R Here.
  destruct(tdec _ _ _ _ _ _ _ _ _ _ P R)as[(-> &_)|(b12&ls12&rt12&v12&z12&En12&E12&Sh12&P12&R12)];[notsite Here|].
lazymatch type of P with lreach _ _ _ ?st=>set(s11:=st)in*end.
destruct(Yqf Yfll Ylz e s11 _(w2n cell+8) (proj2 alloc_floor_checks)Ce(proj1 alloc_floor_checks)Floor(Y8 _ _ _ _ P)eq_refl)as(hp&Hp&Earlier&Hle).
assert(C11:code s11=Yi)by exact(Ydb _ _ _ _ Ce P).
destruct(Yo1 s11 _ _ b12 ls12 rt12 _ _ _[ValWord(n2w 128)]C11 Yey En12 eq_refl)as(-> & ->).
lazymatch type of E12 with evaluate(_,?st)=_=>destruct(Yd8 st z12(n2w 128)v12 C11 ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)E12)as(p0&Hp0&Room&Lim& -> &_&Glob)end.
change(FLOOKUP(globals s11)(strlit "heap_ptr")=Some(ValWord p0))in Hp0;rewrite Hp in Hp0;injection Hp0 as<-.
change(w2n Yy)with 2952790016 in Room,Lim;change(w2n Yy)with 2952790016 in Hle.
specialize(Room ltac:(lia));change(w2n(n2w 128:word 64))with 128 in Room.
set(q0:=Yac hp(n2w 128))in Room,Lim,Glob.
set(s12:=set_var(strlit "buf")_ _)in P12,R12.
  destruct(tdecl _ _ _ _ _ _ _ _ _ P12 R12)as[(-> &_)|(vp&Evp&P13&R13)];[notsite Here|].
destruct(YKX _ _ _ _ Evp)as(aa&bb&La&Lb& ->).
cbn[eval]in La;unfold s12 in La;rewrite Yrf in La;injection La as<-;cbn[eval]in Lb;injection Lb as<-.
set(s13:=set_var(strlit "p")_ _)in P13,R13.
assert(C13:code s13=Yi)by exact(Ydb _ _ _ _ Ce P13).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P13 R13)as[(-> & ->)|(subbody&sublocals&subshape&subvalue&substate&_&_&_&_&Tail)].
2:{ pose proof(Ygi _ _ _ _ _ _ Tail Here)as Bad;exact(False_ind _ Bad). }
destruct Here as[_<-].
assert(Fn:FLOOKUP Yi(strlit "rlp_put_u256")=Some([(strlit "dst",One);(strlit "v",Comb[One;One;One;One])],(Yfmb,One)))by(vm_compute;reflexivity).
destruct(YdG s13 _ _ b ls rt _ _ _ 0%nat _ _ C13 Entry Fn eq_refl eq_refl)as(dst& -> &E&D).
cbn[eval]in E;unfold s13 in E;rewrite Ypo in E;injection E as<-.
assert(Off:w2n(hp+n2w 10)%w=w2n hp+10)by(rewrite wadd;[reflexivity|change(dimword 64)with 18446744073709551616;change(w2n(n2w 10:word 64))with 10;lia]).
refine(Yfn6(set_locals ls(dec_clock s13))t _ q0 cell rv C13 D _ _ _ _ _ Run).
- change(dimword 64)with 18446744073709551616;lia.
- unfold s13,s12;cbn[set_var set_locals dec_clock set_clock globals];rewrite Glob,FLOOKUP_UPDATE;reflexivity.
- exact Lim.
- lia.
- lia.
Qed.
End QbKb.
Module QbKc.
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
Import QG QJ Qav Qbs QQ QmQ Qmo QaX QN QT Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaY QeI Qmf Qd4 QaS Qfd Qaq Qqp QY.
Definition before_digit_output_calls(f:funname):=YI1 f||bool_decide(f=strlit "u256_ws_init").
Definition Yfn8(p:prog 64):=match p with|DecCall k _ f _ _=>bool_decide(k=strlit "written" /\ f=strlit "htab_new")|_=>false end.
Example written_workspace_exclusion:forallb(YaD Yfn8 before_digit_output_calls)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example workspace_floor_writers:forallb(YaD Yfn8 Qlc.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yfn9 {F} a b(s dest:state 64 F)p:code s=Yi ->Yfn8(Seq a b)=false ->excludes_site Yfn8 before_digit_output_calls a=true ->Yfn8 p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(Ya3 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst;[pose proof(YaR _ _ written_workspace_exclusion _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Theorem YfnA {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->FLOOKUP(globals s)Yiu=Some(ValWord(n2w 0)) ->Yfn8 p=true ->reached QG.entry_call s p u ->exists ws,(forall q t,reached p u q t ->FLOOKUP(globals t)Yiu=Some(ValWord ws)) /\YaJ(w2n ws+640)(globals u).
Proof.
intros M Base Zero Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(Yfn9 YgO _ entry u p C eq_refl eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(Yfn9 YnI _ a u p Ca eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(Yfn9 Yn3 _ b u p Cb eq_refl eq_refl Mark T2)as(c&Sponge&T3).
rewrite workspace_path in T3.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct(Yfn9(discard "ssz_init" [])_ c u p Cc eq_refl eq_refl Mark T3)as(d&Ssz&T4).
pose proof(evaluate_code_invariant _ _ _ _ Ssz)as CodeAtCall;rewrite Cc in CodeAtCall.
destruct(Yfn9(discard "mpt_init" [])_ d u p CodeAtCall eq_refl eq_refl Mark T4)as(e&Mpt&T5).
pose proof(evaluate_code_invariant _ _ _ _ Mpt)as Ce;rewrite CodeAtCall in Ce.
destruct(Yfn9 YbfS _ e u p Ce eq_refl eq_refl Mark T5)as(f&Init&T6).
assert(Before:evaluate(Y2M,a)=(None,e))by(unfold Y2M;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
pose proof(YI _ _ _ _ Mem M)as Ma.
destruct(YbfW _ _ None Ma(Yzy entry a M Base Mem)Before Logic.I)as(ws&fp&sp& (H&_) &_&Hi&_).
assert(Ze:FLOOKUP(globals e)Yiu=Some(ValWord(n2w 0))).
{ rewrite(YbfX Y2M _ _(proj1 Ma)eq_refl Before), (YbfX YgO entry a(proj1 M)eq_refl Mem);exact Zero. }
destruct(YbfU e f ws Ce H Hi Ze Init)as(Lo&Fit&Hp&Stable).
exists ws;split;[intros q t R;exact(Stable q t(reached_trans _ _ _ _ _ _ T6 R))|].
pose proof(evaluate_code_invariant _ _ _ _ Init)as Cf;rewrite Ce in Cf.
destruct permanent_sponge_checks as(Closed&_).
refine(Yom after_workspace f(w2n ws+640)Cf _ Yfn8 workspace_floor_writers ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(exists(Yac ws(n2w 640));auto)p u T6 Mark).
intros q y args Visit Here;pose proof(YaR _ _ Closed after_workspace f _ _ Cf ltac:(vm_compute;reflexivity)Visit)as Ex.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
Qed.
End QbKc.
Module QbKd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbJ3 QbIi Q4I QyN Qcq Qae QnC QeS QG QY QJ SiteTracker Qe0 QU QF4 QFr Qb1Z QQ QT Qac.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbJ9 Qmv Qat Qa9.
Import QbJX Qdx Qab QHK QpI QRz.
Definition YfnB:=DecCall(strlit "written")One(strlit "htab_new")Yfgw Yfhx.
Theorem YfnC {F}(start en gate:state 64 F)written:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcL en ->lreach YcL en YkE gate ->Ya gate(strlit "written")written ->exists pre,reached QG.entry_call start YfnB pre/\Yn pre written/\reached YfnB pre YkE gate.
Proof.
intros M Base Root Path W;pose proof(lr0 YcL en)as P.
rewrite written_prefix_shape in Path;rewrite written_prefix_shape in P at 2.
do 3(let T:=fresh in let R:=fresh in destruct(tdecl _ _ _ _ _ _ _ _ _ P Path)as[(T&_)|(? &_&R&T)]; [discriminate T|clear Path P;rename R into P;rename T into Path]).
destruct(tdec _ _ _ _ _ _ _ _ _ _ P Path)as[(Bad&_)|(b&ls&rt&val&z&Entry&Run&_&_&Tail)];[discriminate Bad|].
pose proof(reached_trans _ _ _ _ _ _ Root(Y8 _ _ _ _ P))as At.
lazymatch type of At with reached _ _ _ ?u=>set(pre:=u)in*end.
set(binding:=DecCall(strlit "written")One(strlit "htab_new")Yfgw Yfhx).
destruct constructor_heap_checks as(Wr&Init&End).
destruct(YdbN start pre Yfht binding M Base Wr Init eq_refl eq_refl End eq_refl At)as(tab&Ptr&Low&High&Align).
pose proof(path_mapped _ _ _ _ M At)as Mp.
destruct(Yfgx _ _ _ _(proj1 Mp)Entry)as(-> &K&Cap).
destruct(Y6v(set_locals ls(dec_clock pre))z tab 20 24 4 val Mp Ptr Low High Align ltac:(vm_compute;reflexivity)K Cap Run)as(-> &_).
unfold Ya in W;rewrite(YjI(strlit "written")Yfhx _ _ _ ltac:(vm_compute;reflexivity)Tail)in W.
rewrite Ypo in W;injection W as<-.
exists pre;split;[exact At|split;[exact Ptr|exact(Y8 _ _ _ _ Path)]].
Qed.
End QbKd.
Module QbKe.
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
Import QT QN Qae QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ Qag QmQ Qav Qqp Qdc QaS Qaq Qak ProtectedGlobal QaM QaA.
Import extra.
Import Parameters.
Import QkH Qmo QzR QG Qak Qd4 Qc1 Qjp Qeq QdD Qar QQ Qbs Qbq QY.
Local Opaque guestAst.
Import QbKd QbKc.
Theorem YfnD {F}(start u:state 64 F)base:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YfnB u ->Yn u base ->exists buf,w2n buf+64<=w2n base/\forall p st,reached YfnB u p st ->FLOOKUP(globals st)YaF=Some(ValWord buf).
Proof.
intros M Base Path Hp.
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq YgO(Seq YnI(Seq Yn3(Seq mpt_ssz_start(Seq YD5 YGr)))))entry YfnB u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(Yfn9 YgO _ entry u YfnB(proj1 M0)eq_refl eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(Yzy entry a M0 Base Mem)as Aa.
destruct(Yfn9 YnI _ a u YfnB(proj1 Ma)eq_refl eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(Yfn9 Yn3 _ b u YfnB(proj1 Mb)eq_refl eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(Yfn9 mpt_ssz_start _ c u YfnB(proj1 Mc)eq_refl eq_refl eq_refl T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(Yfn9 YD5 _ d u YfnB(proj1 Md)eq_refl eq_refl eq_refl T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check YA8 ph=true ->mapped x ->YZ x ->evaluate(ph,x)=(None,y) ->YZ y).
{ intros ph x y Q Map A Run;exact(YwS _ YK5 ph Q x y None Map A Run Logic.I). }
pose proof(Arenas YnI a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas Yn3 b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))as Ce.
assert(Init:exists buf,FLOOKUP(globals e)YaF=Some(ValWord buf) /\YaJ(w2n buf+64)(globals e)).
{ destruct(YbP _ _ _ _ _ Mpt Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Eval&_& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_init")=Some([],(Yh guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Md)Fn Look)as ->.
exact(YcTu(set_locals ls(dec_clock d))z hp val(proj1 Md)Ptr Hi Eval). }
destruct Init as(buf&Word&Floor).
destruct nibble_key_checked as(Closed&After&_&_&_).
destruct mpt_scratch_checks as(_&_&Ex&Pure&Marks&Writes).
assert(End:YkB(YlB(w2n buf+64))u).
{ refine(Yom YGr e(w2n buf+64)Ce _ Yfn8 workspace_floor_writers Marks Writes Floor YfnB u T5 eq_refl).
intros q y args Visit Here;pose proof(YaR _ _ Ex _ _ _ _ Ce Pure Visit)as No.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate No. }
destruct End as(q&Q&Fit);unfold Yn in Hp;rewrite Hp in Q;injection Q as<-.
exists buf;split;[lia|intros p st Visit].
rewrite(proj2(Yaf _ _ Closed _ _ _ _ Ce After(reached_trans _ _ _ _ _ _ T5 Visit)));exact Word.
Qed.
End QbKe.
Module QbKf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyN Qae QnC QG QY QJ SiteTracker Qe0 QU QF4 Qb1Z QQ QT.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbJ9 Qmv Qat Qa9.
Import QbJX Qdx Qab QHK QpI.
Import QeI QbKc QbKd.
Theorem YfnE {F}(start en gate:state 64 F)written:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcL en ->FLOOKUP(globals start)Yiu=Some(ValWord(n2w 0)) ->lreach YcL en YkE gate ->Ya gate(strlit "written")written ->exists ws,w2n ws+640<=w2n written/\forall p u,reached YkE gate p u ->FLOOKUP(globals u)Yiu=Some(ValWord ws).
Proof.
intros M Base Root Zero Path W.
destruct(YfnC start en gate written M Base Root Path W)as(pre&At&Ptr&Rest).
destruct(YfnA start pre YfnB M Base Zero eq_refl At)as(ws&Keep&top&H&Bound).
change(Yn pre top)in H;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
exists ws;split;[exact(proj1 Bound)|intros p u R;exact(Keep p u(reached_trans _ _ _ _ _ _ Rest R))].
Qed.
End QbKf.
Module QbKg.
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
Import QG QJ Qaf QN QT Qad QU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX Qeq QdD Qdc QG Qb1q QcT Qaq QaW QJ7 Qb1t Qb1v Qqf Qb1y Q9z QbKB Qb1r Qb1s.
Theorem YfnF {F}(start s u:state 64 F)low:code start=Yi ->reached QG.entry_call start Ylz s ->YkB(YlB low)s ->reached Ylz s(Yh guestFn_secp256k1_decompress_r)u ->exists b,Ya u(strlit "out")b/\low<=w2n b/\w2n b+96<=w2n Yy.
Proof.
intros C Root Floor At;pose proof(YN _ _ C _ _ Root)as Cs.
destruct decompressor_sites as(U&Written&Decl&Parents&_).
destruct(Ygm Yeh8(fun _=>false)Yeh9 Decl Parents Ylz s u(Yh guestFn_secp256k1_decompress_r)Cs eq_refl eq_refl At eq_refl)as(p&st&Site&_& [Bad|(f&args&ls&rt&Name&Call&Ent& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(Mk:YehA p=true)by(destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[->_];reflexivity).
pose proof(Yc7 _ _ _ _ _ Cs Site Mk)as In;change(Ye1 YehA Ylz)with[Yeh5]in In;destruct In as[<-|[]].
destruct(Yegl Ylz[]Yeh6 Yeh7(strlit "pr")96 Yeh5 Yeh5 start s st low U eq_refl eq_refl eq_refl Written ltac:(vm_compute;reflexivity)eq_refl C Root Floor Site)as(b&Hb&L&H).
exists b;split;[exact(YehB st args ls rt b(YN _ _ Cs _ _ Site)Hb Call Ent)|auto].
Qed.
Theorem YfnG {F} k(start s u:state 64 F)low:code start=Yi ->reached QG.entry_call start Ylz s ->YkB(YlB low)s ->reached Ylz s(Yegu k)u ->exists b,Ya u(Yegm k)b/\low<=w2n b/\w2n b+96<=w2n Yy.
Proof.
intros C Root Floor At;destruct(point_use_routes k)as(U&Safe&Slot&Closed).
eapply(Yegl Ylz(Yegt k)(Yegr k)(Yegs k)(Yegm k)96(Yegq k)(Yegu k)start s u low U ltac:(destruct k;vm_compute;reflexivity)Slot);try eassumption;try reflexivity.
- destruct k;reflexivity.
Qed.
Theorem YfnH {F}wide(start s u:state 64 F)low:code start=Yi ->reached QG.entry_call start Ylz s ->YkB(YlB low)s ->reached Ylz s(point_body wide)u ->exists b,Ya u(Yegy wide)b/\low<=w2n b/\w2n b+96<=w2n Yy.
Proof.
intros C Root Floor At;pose proof(YN _ _ C _ _ Root)as Cs;destruct(point_body_origins wide)as(D&Parents&Sites).
destruct(Ygm(Yeh1 wide)(fun _=>false)(fun f=>bool_decide(f=Yegz wide))D Parents Ylz s u(point_body wide)Cs ltac:(destruct wide;reflexivity)ltac:(destruct wide;reflexivity)At ltac:(destruct wide;vm_compute;reflexivity))as(p&st&Site&_& [Bad|(f&args&ls&rt&Name&Call&Ent& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f;assert(Mk:Yeh2 wide p=true).
{ destruct p;cbn[YJ]in Call;try contradiction;destruct Call as[->_];cbn[Yeh2];apply bool_decide_spec;reflexivity. }
pose proof(Yc7 _ _ _ _ _ Cs Site Mk)as In;assert(SitesHere:Ye1(Yeh2 wide)Ylz=(if wide then[Yegu multiply_out]else[Yegu normalize_sum;Yegu normalize_out]))by(destruct wide;vm_compute;reflexivity);rewrite SitesHere in In;destruct wide;[destruct In as[<-|[]]|destruct In as[<-|[<-|[]]]].
all:lazymatch type of Site with reached _ _(Yegu ?k)_=>destruct(YfnG k start s st low C Root Floor Site)as(b&Hb&L&H);exists b;split;[exact(Yeh3 k st args ls rt b(YN _ _ Cs _ _ Site)Hb Call Ent)|auto]end.
Qed.
End QbKg.
Module QbKh.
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
Import QG QJ Qav Qaf QN QT Qad QU.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX Qdc QG QJW QJ7 Qb1v Qqf Qb1x Qb1y Qaa Qb1r.
Import QeS Ql1 QTR Qb1z QbKB SiteTracker Qc0.
Definition YfnI:=Eval vm_compute in grow_preparation 20(source_callees Y7m).
Definition YfnJ f:=existsb(fun k=>bool_decide(k=f))YfnI.
Definition YfnK q:=YehG emit_x q||YehG emit_y q.
Example curve_emission_checks:forallb(YaD YfnK YfnJ)(functions guestAst)=true/\ forallb(YaD(fun _=>false)YfnJ)(functions guestAst)=true/\ excludes_site(fun _=>false)YfnJ Y7m=true/\ keeps_local(strlit "out")Y7m&&nobind(strlit "out")Y7m=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfnL {F}(start e u:state 64 F)low:code start=Yi ->reached QG.entry_call start Y7m e ->Yehd e(strlit "out")low 64 ->reached Y7m e YdNl u ->Yehd u(strlit "out")low 32.
Proof.
intros C Root(b&B&Lo&Hi)At;pose proof(YN _ _ C _ _ Root)as Ce.
destruct(Yehc emitter_stage start e u C Root At)as(k&st&args&ls&rt&K&Site&Call&Ent& ->).
destruct curve_emission_checks as(Marks&Closed&Calls&Safe).
destruct K as[<-|[<-|[]]].
all:assert(L:lreach Y7m e _ st)by(exact(YMt YfnK YfnJ _ _ _ _ Marks Closed Calls Ce Site eq_refl)).
all:assert(H:Ya st(strlit "out")b)by(unfold Ya;rewrite(YjI _ _ _ _ _ Safe L);exact B).
- exists b;split;[exact(YehV emit_x st args ls rt b(YN _ _ Ce _ _ Site)H Call Ent)|lia].
- exists(b+n2w 32)%w;split;[exact(YehV emit_y st args ls rt b(YN _ _ Ce _ _ Site)H Call Ent)|rewrite Yq by(pose proof(w2n_lt Yy);lia);lia].
Qed.
End QbKh.
Module QbKi.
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
Import QG QJ Qaf QN QT Qad QU Qac.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaX QdC Qdc QQ QG QJW Qaq QY QJ7 Qb1v Qqf Qb1y Q9z QbKB Qb1r Qb1s.
Import QaS QbKg QbKh QKH Qb1u QeI Qef Qayx QC9 Qr8 QeS QrV QaV SiteTracker QF4.
Theorem YfnM {F}(start en u t:state 64 F)q xs b ls rt out cell ws:mapped start ->reached QG.entry_call start Ylz en ->YaJ(w2n cell+8)(globals en) ->w2n ws+640<=w2n cell ->(forall p z,reached Ylz en p z ->FLOOKUP(globals z)Yiu=Some(ValWord ws)) ->lreach Ylz en q u ->YJ q(strlit "secp256k1_recover")xs ->QJ.entry_call u(strlit "secp256k1_recover")xs b ls rt ->evaluate(b,set_locals ls(dec_clock u))=(out,t) ->Yah out ->memory t cell=memory u cell.
Proof.
intros M Root Floor Ws Keep Lex Here Enter Run Flow.
pose proof(YN _ _(proj1 M)_ _ Root)as Ce;pose proof(Ydb _ _ _ _ Ce Lex)as Cu.
destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;pose proof Enter as(vs&_&Look&_);rewrite Cu in Look;exfalso.
exact(YkU 24(strlit "secp256k1_recover")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock u))t err Cu Run). }
assert(Use:Yfln point_buffer q=true)by(clear -Here;destruct q;try contradiction;destruct Here as[->_];reflexivity).
destruct(Yflp point_buffer en u q _ Ce Floor Lex Use)as(dst&Pt&Low&High).
assert(Fn:FLOOKUP Yi(strlit "secp256k1_recover")=Some([(strlit "msg_hash",One);(strlit "r",Comb[One;One;One;One]);(strlit "s",Comb[One;One;One;One]);(strlit "recid",One);(strlit "out",One)],(Y7m,One)))by(vm_compute;reflexivity).
pose proof(in_map(fun es:list(exp 64)=>nth_error es 4)_ _(Ygi _ _ _ _ _ _ Lex Here))as Arg.
change(In(nth_error xs 4)[Some(Var Local(strlit "pt"))])in Arg;destruct Arg as[Arg|[]].
destruct(YdG u _ _ b ls rt _ _ _ 4%nat _ _ Cu Enter Fn eq_refl(eq_sym Arg))as(z& -> &Z&Out).
change(Ya u(strlit "pt")z)in Z;change(Ya u(strlit "pt")dst)in Pt.
unfold Ya in Pt,Z;rewrite Pt in Z;injection Z as<-.
set(e:=set_locals ls(dec_clock u))in*.
pose proof(YVo _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Lex)Here Enter _ _(reached_root _ _))as Curve.
pose proof(reached_trans _ _ _ _ _ _ Root Curve)as Full.
apply(YeSP e t cell rv(path_mapped _ _ _ _ M Full));[| |exact Run].
- intros f vs pc locals target_shape Ok Look v z res Site Body;apply bool_decide_spec in Ok;subst f.
lookup_merge_table_body Look(Yh guestFn_fn_mul).
exact(YeTO start v z ws cell res M(reached_trans _ _ _ _ _ _ Full Site) (Keep _ _(reached_trans _ _ _ _ _ _ Curve Site))Ws Body).
- pose proof(w2n_lt Yy)as Fit;split;[|split;[|split]];intros st At.
+destruct(YfnF start en st _(proj1 M)Root Floor(reached_trans _ _ _ _ _ _ Curve At))as(p&P&L&H);exists p;split;[exact P|lia].
+pose proof(reached_trans _ _ _ _ _ _ Curve At)as Path.
destruct(YfnH true start en st _(proj1 M)Root Floor Path)as(p&P&L&H).
destruct(Yqf(Yeh1 true)Ylz en st mul2(w2n cell+8)multiplication_entry_observed Ce(proj1 alloc_floor_checks)Floor Path ltac:(vm_compute;reflexivity))as(hp&Hp&Gap&Cap).
exists hp,p;repeat split;try assumption;lia.
+destruct(YfnH false start en st _(proj1 M)Root Floor(reached_trans _ _ _ _ _ _ Curve At))as(p&P&L&H);exists p;split;[exact P|lia].
+destruct(YfnL start e st(w2n cell+8)(proj1 M)Full(ex_intro _ dst(conj Out(conj Low High)))At)as(p&P&L&H).
exists p;split;[exact P|lia].
Qed.
End QbKi.
Module QbKj.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyN Qae QnC QG QY Qaf QJ Qaq SiteTracker Qe0 QU Qca QF4 Qb1Z QQ QN QT.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import QbJ9 Qmv Qat Qa9.
Import QbJX Qdx Qab QHK QpI QbJe QeI QbKf QbKi QbKC QbKW QbKX QbKY QbKZ QbKb Qan QaS QC9 Q9z.
Import QbKd.
Theorem YfnN {F}(start en gate:state 64 F)written:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcL en ->lreach YcL en YkE gate ->Ya gate(strlit "written")written ->w2n YG<=w2n written.
Proof.
intros M Base Root Path W.
destruct(YfnC start en gate written M Base Root Path W)as(pre&At&Ptr&_).
destruct(proj1(Yflv start pre YfnB M Base eq_refl At))as(top&H&Bound).
change(Yn pre top)in H;unfold Yn in Ptr,H;rewrite Ptr in H;now injection H as<-.
Qed.
Theorem YfnO {F}(start en gate:state 64 F)site xs written second:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcL en ->lreach YcL en YkE gate ->Ya gate(strlit "written")written ->FLOOKUP(globals start)Yiu=Some(ValWord(n2w 0)) ->YJ site(strlit "recover_authority")xs ->Yfjs YkE gate site xs written second.
Proof.
intros M Base Root Prefix W Zero Here u b ls rt out t hp Path Enter Pair H Run Good cell Low High.
pose proof(YfnN _ _ _ _ M Base Root Prefix W)as Above.
pose proof(reached_trans _ _ _ _ _ _ Root(Y8 _ _ _ _(Yqu _ _ _ _ _ _ Prefix Path)))as At.
destruct(YfnE start en gate written M Base Root Zero Prefix W)as(ws&Before&Keep).
pose proof(entry_body _ _ _ _ _ _(YN _ _(proj1 M)_ _ At)Enter)as Id.
change(b=Ylz)in Id;subst b.
set(e:=set_locals ls(dec_clock u))in*.
assert(C:code e=Yi)by exact(YN _ _(proj1 M)_ _ At).
assert(Floor:YaJ(w2n cell+8)(globals e)).
{ exists hp;split;[exact H|split;[exact High|]].
destruct Pair as(h&a&d&Ptr&_&Cap&_);unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr as<-. }
pose proof(YVo _ _ _ _ _ _ _ _ _ At Here Enter _ _(reached_root _ _))as Full.
eapply(Yfmz start e cell M Base Full Floor ltac:(lia)).
- intros q f args pre body loc ret rr fin Pending Lex Call Entry Eval Flow.
destruct(classic(f=strlit "rlp_encode_list_header"))as[->|Other].
+exact(Yfn1 e _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
+destruct(classic(f=strlit "rlp_encode_bytes"))as[->|OtherBytes].
*exact(Yfn3 e _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
*destruct(classic(f=strlit "rlp_encode_word"))as[->|OtherWord].
-- exact(Yfn5 e _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
-- destruct(classic(f=strlit "rlp_put_u256"))as[->|OtherScalar].
++exact(Yfn7 e _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
++assert(Id:f=strlit "secp256k1_recover").
{ unfold Yfmy in Pending;repeat rewrite Bool.orb_true_iff in Pending;repeat rewrite bool_decide_spec in Pending;tauto. }
subst f;refine(YfnM start e pre fin q args body loc ret rr cell ws M Full Floor ltac:(lia)_ Lex Call Entry Eval Flow).
intros p z R;apply(Keep p z);exact(YVo _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Path)Here Enter _ _ R).
- exact Run.
- destruct out as[r|];[exact Good|contradiction].
Qed.
End QbKj.
Module QbKk.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf Qaq QiB Qav QcT Qyy QG QY QQ QU Qbe QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QH5 QSL ProtectedGlobal QdD Qdc Qeq.
Local Abbreviation query:=(Yh guestFn_ws_get_account_optional).
Local Abbreviation nib:=(Yh guestFn_key_to_nibbles).
Import Qagw QbKe QbKd QbIk QoG Q8O Qfc Qael QaV.
Lemma YfnP {F}(en s:state 64 F)p args:code en=Yi ->reached query en p s ->YJ p(strlit "key_to_nibbles")args ->args=YbpJ.
Proof.
intros C At Here;pose proof(YaR YbpK YdUX(proj1 Qagw.lookup_nibble_arguments)query en p s C ltac:(vm_compute;reflexivity)At)as Good.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];cbn[YbpK]in Good.
all:change(negb(match args with[Var Local k;Const n;Var Global g]=>bool_decide(k=strlit "key_hash32")&&bool_decide(n=n2w 32)&&bool_decide(g=YRY)|_=>false end)=false)in Good;apply Bool.negb_false_iff in Good;solve_mark_match Good;repeat rewrite Bool.andb_true_iff in Good;destruct Good as((K&N) &G);apply bool_decide_spec in K,N,G;subst;reflexivity.
Qed.
Theorem YfnQ {F}(en u t:state 64 F)buf ret:code en=Yi ->w2n buf+64<=dimword 64 -> (forall p v,reached query en p v ->FLOOKUP(globals v)YRY=Some(ValWord buf)) ->reached query en nib u ->evaluate(nib,u)=(Some(panSem.Return ret),t) ->forall a,w2n buf+64<=w2n a ->memory t a=memory u a.
Proof.
intros C Fit Ready At Run.
destruct deploy_nibble_origin as(Decl&Parents&Mark).
destruct(Ygm YdJ5(fun _=>false)YdJ6 Decl Parents query en u nib C eq_refl eq_refl At Mark)as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn;pose proof(YfnP en caller site args C Visit Here)as ->.
pose proof(Ready _ _ Visit)as Buffer.
destruct Enter as(vs&A&L&Tick).
change(FLOOKUP(globals caller)YRY=Some(ValWord buf))in Buffer.
cbn[YbpJ extra.OPT_MMAP eval]in A;rewrite Buffer in A;destruct(FLOOKUP(locals caller)(strlit "key_hash32"))as[v|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(nib,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YN _ _ C _ _ Visit),Fn in L;destruct(_&&_)%bool in L;[injection L as<- _|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>destruct(YaGK entry t buf(n2w 32)ret eq_refl eq_refl ltac:(change(36<18446744073709551616);lia)ltac:(change(w2n buf+64<=dimword 64);lia)Run)as(_&Keep)end.
intros a Cell;apply Keep;right;exact Cell.
Qed.
Definition YfnR(f:funname):=bool_decide(f=strlit "decode_account_from_leaf")||bool_decide(f=strlit "keccak256").
Definition YfnS(f:funname):=YfnR f||YdJ6 f.
Example witness_mutations_checked:checked_frame_control YdJG(frame_call YfnS 10)YxB=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfnT {F}(en t:state 64 F)cell buf out:code en=Yi ->w2n buf+64<=w2n cell -> (forall p v,reached YxB en p v ->FLOOKUP(globals v)YRY=Some(ValWord buf)) ->Yyp YxB en(fun v=>holds(Yjx cell(memory en cell))(memory v))YfnR ->evaluate(YxB,en)=(out,t) ->Yah out ->memory t cell=memory en cell.
Proof.
intros C Bound Nib Writers Run Good;destruct out as[[| | | |rv|tag err|ev]|];try contradiction.
- refine(YdJJ YxB en(Yjx cell(memory en cell))YfnS 10 YxB C _ witness_mutations_checked en t rv(reached_root _ _)Run eq_refl).
intros f vs b ls rt Leaf L u z ret At E Live;apply Bool.orb_true_iff in Leaf as[W|N].
+exact(Writers f vs b ls rt W L u z ret At E Live).
+apply bool_decide_spec in N;subst f.
assert(Fn:FLOOKUP Yi(strlit "key_to_nibbles")=Some([(strlit "key",One);(strlit "n",One);(strlit "out",One)],(nib,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
change(memory z cell=memory en cell);rewrite(YfnQ en u z buf ret C ltac:(pose proof(w2n_lt cell);lia)Nib At E cell Bound);exact Live.
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcDn(strlit "EvmErr")err(YxB,en)t Run)as(label&e&u&At& -> &_).
pose proof(YaR YcMz YpA dispatch_nonfee_closed YxB en(Raise(strlit "EvmErr")e)u C ltac:(vm_compute;reflexivity)At)as Bad;discriminate Bad.
Qed.
Import QbJ1 QbKC QbKj QdD Qeq QaY SiteTracker QyN QbJ9.
Definition YfnU {F}(en:state 64 F)cell:=Yyp YxB en(fun v=>holds(Yjx cell(memory en cell))(memory v)) (fun f=>bool_decide(f=strlit "decode_account_from_leaf")).
Theorem initialized_witness_word {F}(start parent gate en t:state 64 F)written cell out:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcL parent ->lreach YcL parent YkE gate ->Ya gate(strlit "written")written ->reached YkE gate YxB en ->w2n written<=w2n cell ->YkB(YlB(w2n cell+8))en ->YfnU en cell ->evaluate(YxB,en)=(out,t) ->Yah out ->memory t cell=memory en cell.
Proof.
intros M Base Root Prefix W At Low Floor Decoder Run Flow.
destruct(YfnC start parent gate written M Base Root Prefix W)as(pre&Alloc&Ptr&Rest).
destruct(YfnD start pre written M Base Alloc Ptr)as(buf&Buf&Nib).
pose proof(reached_trans _ _ _ _ _ _ Rest At)as Query.
pose proof(reached_trans _ _ _ _ _ _ Alloc Query)as All.
pose proof(YN _ _(proj1 M)_ _ All)as C.
refine(YfnT en t cell buf out C ltac:(lia) (fun p u Visit=>Nib _ _(reached_trans _ _ _ _ _ _ Query Visit))_ Run Flow).
intros f vs b ls rt Leaf L u z ret Visit E Live;apply Bool.orb_true_iff in Leaf as[D|H].
- exact(Decoder f vs b ls rt D L u z ret Visit E Live).
- apply bool_decide_spec in H;subst f.
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
change(memory z cell=memory en cell);etransitivity;[eapply(Yfhc en u z(w2n cell+8)ret C Floor _ Visit E cell)|exact Live].
Unshelve.
all:first[exact(N.le_refl _)|pose proof(YfnN _ _ _ _ M Base Root Prefix W);lia|intros v P;exact(proj2(Yflv start v QDJ.YMO M Base eq_refl(reached_trans _ _ _ _ _ _ All P)))].
Qed.
End QbKk.
Module QbKl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qaf QG QQ QY QbW QaW QcT Qav QCr Qax Qae Qad QU Qdc QbG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QHp QdC QdD Qeq Qfm.
Lemma YfnV {F} root mark parent(start wrapper u:state 64 F)q:Yq5 mark parent ->excludes_site(Yiw mark(YjT mark))(fun _=>true)root=true ->mark root=false ->reached QG.entry_call start root wrapper ->code start=Yi ->reached root wrapper q u ->mark q=true ->exists x,reached root wrapper parent x/\child_run parent x q u.
Proof.
intros((D&P) &Only&_)Good Off Source C At Mark.
destruct(Ygm mark _ _ D P root wrapper u q(YN _ _ C _ _ Source)Good Off At Mark)as(b&x&Visit&Edge& [Here|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc7 _ _ _ _ _ C(reached_trans _ _ _ _ _ _ Source Visit)Here)as I.
rewrite Only in I;destruct I as[<-|[]];exists x;auto.
Qed.
Lemma YfnW {F} root(start wrapper caller:state 64 F)(floor:N)call tail name n mark seqmark allocmark:let seq:=Seq call tail in let bind:=YcvL name n seq in Yq5 mark seq ->Yq5 seqmark bind ->excludes_site(Yiw mark(YjT mark))(fun _=>true)root=true ->excludes_site(Yiw seqmark(YjT seqmark))(fun _=>true)root=true ->mark root=false ->seqmark root=false ->mark call=true ->seqmark seq=true ->allocmark bind=true ->(forallb(YaD allocmark Qdc.writer_family)(functions guestAst)=true) ->reached QG.entry_call start root wrapper ->YFd root=true ->tail<>call ->Yh guestFn_alloc<>seq ->n<dimword 64 ->code start=Yi ->YkB(YlB floor)wrapper ->reached root wrapper call caller ->exists dst,Ya caller name dst/\floor<=w2n dst/\w2n dst+n<=w2n Yy.
Proof.
intros seq bind Parent Grand Ex Gex Off Goff Hit Ghit Mark Table Source FloorCheck Neq Diff Fit Cs Floor At.
pose proof(YN _ _ Cs _ _ Source)as C.
destruct(YfnV root mark seq start wrapper caller call Parent Ex Off Source Cs At Hit)as(mid&Visit&Edge).
change(child_run(Seq call tail)mid call caller)in Edge.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[_ ->]|[Bad _]];[|congruence].
destruct(YfnV root seqmark bind start wrapper mid seq Grand Gex Goff Source Cs Visit Ghit)as(en&Alloc&Step).
destruct(Yqf allocmark root wrapper en bind floor Table C FloorCheck Floor Alloc Mark)as(hp&Pointer&Low&Hi).
pose proof(YN _ _ C _ _ Alloc)as Ce.
unfold bind,YcvL in Step;inversion Step;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&A&L&_);injection A as<- end.
all:unfold lookup_code in L;rewrite Ce,Yey in L;destruct(_&&_)%bool in L;[|discriminate L].
- injection L as E _ _;exfalso;apply Diff;exact E.
- injection L as E Loc _;subst.
lazymatch goal with Call:evaluate(_,?st)=(Some(panSem.Return ?rv),?z) |- _=>destruct(Yd8 st z(n2w n)rv Ce eq_refl Call)as(dst&Old&Room&End& -> &_)end.
change(Yn en dst)in Old;unfold Yn in Old,Pointer;rewrite Pointer in Old;injection Old as<-.
exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(name=name));congruence|].
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit;lia.
Qed.
Import QbIk Qah7 QHS QC8 QHL QaMx QbP QaQ QIE.
Theorem YfnX {F}(start en caller:state 64 F)low:code start=Yi ->reached QG.entry_call start YxB en ->YkB(YlB low)en ->reached YxB en Yw0 caller ->exists dst,Ya caller(strlit "a")dst/\ low<=w2n dst/\ w2n dst+56<=w2n Yy.
Proof.
intros C Source Floor Path;apply(YfnW YxB start en caller low Yw0 decode_tail(strlit "a")56 YJK YcOg YcOh);first[exact(proj1 decode_sources)|exact(proj2 decode_sources)|exact(proj1 decode_alloc_sources)|assumption|reflexivity|vm_compute;discriminate].
Qed.
Import QbKk Qar QAl QaMx QC8 QIE Qaq Qad Qzx.
Theorem YfnY {F}(start en:state 64 F)cell:mapped start ->base_addr start=n2w sourceBase -> (forall k,List.In k YBY ->YiN start k) ->reached QG.entry_call start YxB en ->YkB(YlB(w2n cell+8))en -> (forall v,reached YxB en Yw0 v ->YZ v) ->YfnU en cell.
Proof.
intros M B Constants Source Floor Arena f vs body loc sh Name L u t ret At E Live.
apply bool_decide_spec in Name;subst f.
unfold lookup_code in L;rewrite decoder_code in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
pose proof(YN _ _(proj1 M)_ _ Source)as C.
change(memory t cell=memory en cell);etransitivity;[|exact Live].
destruct checked_decoder_header as(Decl&Parents&Mark).
destruct(Ygm YdJ0(fun _=>false)YdJ1 Decl Parents YxB en u decoder_body C eq_refl eq_refl At Mark)as(site&v&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(reached_trans _ _ _ _ _ _ Source Visit)as All.
assert(Mat:YJK site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(Ybpp _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)All Mat)as ->.
destruct(YfnX start en v _(proj1 M)Source Floor Visit)as(out&A&Low&End).
pose proof(YdVP v args _ ls rt out(YN _ _ C _ _ Visit)A Here Enter)as Out.
pose proof(Arena v Visit)as Arenas.
destruct Arenas as(h&f&sc&P&O).
destruct(Yqf YJK YxB en v Yw0 _ decoder_call_allocations C ltac:(vm_compute;reflexivity)Floor Visit eq_refl)as(hp&Heap&Old&Hi).
pose proof(proj1 P)as Ph;rewrite Heap in Ph;injection Ph as<-.
refine(YcvZ start v t Yw0 args decoder_body ls rt ret cell out M B All Here Enter Constants Out ltac:(lia)ltac:(pose proof(w2n_lt Yy);lia)_ E).
exists hp,f,sc;split;[exact P|split;[exact O|lia]].
Qed.
End QbKl.
Module QbKm.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QiB Qyy Qbe QaQ.
Import QH5 ProtectedGlobal.
Import Qagw QbIk Q8O QaV.
Import QbJ1 QaY Qan SiteTracker QyN.
Import QT QN QJ QDJ Qdc QdD Qeq.
Import alignment.
Import QaY QcB Qan QiB QaQ QGc Qah7 Qagw QbKk QbJ1 QDJ.
Local Opaque evaluate Yi guestAst.
Local Abbreviation query:=(Yh guestFn_ws_get_account_optional).
Local Abbreviation nib:=(Yh guestFn_key_to_nibbles).
Open Scope N_scope.
  Theorem YfnZ {F}(en t:state 64 F)cell buf out:code en=Yi ->w2n buf+64<=w2n cell ->w2n YG<=w2n cell -> (forall p v,reached YxB en p v ->FLOOKUP(globals v)YRY=Some(ValWord buf)) ->YkB(YlB(w2n cell+8))en -> (forall v,reached query en YMO v ->Yb5 v YcZ YcY YG) ->YfnU en cell ->evaluate(YxB,en)=(out,t) ->Yah out ->memory t cell=memory en cell.
Proof.
intros C Lb Sp Nib Floor Lay Decoder Run Flow.
refine(YfnT en t cell buf out C Lb Nib _ Run Flow).
intros f vs b ls rt Leaf L u z ret Visit E Live;apply Bool.orb_true_iff in Leaf as[D|H].
- exact(Decoder f vs b ls rt D L u z ret Visit E Live).
- apply bool_decide_spec in H;subst f.
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
change(memory z cell=memory en cell);etransitivity;[eapply(Yfhc en u z(w2n cell+8)ret C Floor Lay Visit E cell)|exact Live].
Unshelve.
all:first[exact(N.le_refl _)|lia].
Qed.
End QbKm.
Module QbKn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf QY QmR QZz QcS Qdg Qav Qlc QiZ Qaq QZC QaEz Qgk Qaj.
Open Scope N_scope.
  Definition Yfna(p:prog 64):bool:=match p with|panLang.Call _ f _=>bool_decide(f=strlit "ws_get_account_optional") |DecCall _ _ f _ _=>bool_decide(f=strlit "ws_get_account_optional") |_=>false end.
Example witness_call_outside_arena_writers:forallb(YaD Yfna Ynx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem Yfnb {F}(en st:state 64 F)cap q:code en=Yi ->YeK cap(globals en) ->reached Ya4 en q st ->Yfna q=true ->YeK cap(globals st).
Proof.
intros Code Init To Mq.
assert(Prior:Ybr3 en cap 0).
{ intros u sh tail At _;exact(YbrA en u cap _ Code Init At eq_refl). }
assert(Walk:forall p s,reached Ya4 en p s -> (YrL p/\YeK cap(globals s)) \/excludes_site Yfna Ynx p=true).
{ intros p s Path;induction Path.
- left;exact(conj depth_locally_safe Init).
- pose proof(YN _ _ Code _ _ Path)as C.
destruct IHPath as[(Safe&Range)|Closed].
+destruct(YbM0 _ _ _ _ H C Safe)as[Child|Writer].
*left;split;[exact Child|exact(Ybr8 en cap 0 Code Prior _ _ _ _ Path Safe Range H(N.le_0_l _))].
*right;destruct Writer as(f&args&ls&sh&In&_&Enter&_).
exact(YeI Yfna Ynx witness_call_outside_arena_writers _ _ _ _ _ _ C Enter(YbM2 f In)).
+right;exact(Yy5 Yfna Ynx witness_call_outside_arena_writers _ _ _ _ C H Closed). }
destruct(Walk _ _ To)as[(_&Good)|Bad];[exact Good|].
pose proof(YaR _ _ witness_call_outside_arena_writers _ st _ st(YN _ _ Code _ _ To)Bad(reached_root _ _))as E.
rewrite Mq in E;discriminate E.
Qed.
  Theorem Yfnc {F}(start after depth st:state 64 F)frame q:code start=Yi ->reached QG.entry_call start Ya4 depth ->Yx depth=Yx after ->opened_child_layout after frame ->reached Ya4 depth q st ->Yfna q=true ->exists sp,FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n frame.
Proof.
intros C At Eq(_&_&r&Cr&Gap)To Mq.
destruct(YHk start depth C At)as(_&rec&Name&Order).
rewrite(f_equal snd Eq:globals depth=globals after),Cr in Name;injection Name as<-.
destruct(Yfnb depth st _ q(YN _ _ C _ _ At)Order To Mq)as(fp&sp&Fp&Sp&Range).
exists sp;split;[exact Sp|lia].
Qed.
Import Parameters.
Import QT QN QJ Qaf QG QQ QY QbW QaW QcT Qav QDJ QCr Qad QU Qdc QbG QdD Qeq.
Import alignment.
Import extra.
Import Qaq Qzx QaY QDB Qfe QgF QcB Qan QiB QaQ QHN QGc Qah7 Qagw QbJ1 QDJ.
Local Opaque evaluate Yi guestAst.
Local Opaque evaluate Yi guestAst.
Local Abbreviation query:=(Yh guestFn_ws_get_account_optional).
  Theorem Yfnd {F}(en u t:state 64 F)(low:N)ret:code en=Yi ->YkB(YlB low)en -> (forall v,reached query en YMO v ->Yb5 v YcZ YcY YG) ->reached query en hash_body u ->evaluate(hash_body,u)=(Some(panSem.Return ret),t) ->forall a,w2n YG<=w2n a ->w2n Yy<=w2n a ->memory t a=memory u a.
Proof.
intros C Initial Layout At Run.
destruct sponge_entry_checks as(Decl&Parents&Mark).
destruct(Ygm YdJ3(fun _=>false)YdJ4 Decl Parents query en u hash_body C eq_refl eq_refl At Mark)as(site&caller&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(witness_hash_site en caller site args C Visit Here)as Mat.
apply YdUd in Mat;subst site;cbn[YJ]in Here;destruct Here as[_<-].
destruct(Yfhb en caller _ C Initial Visit)as(dst&Out&Low&End).
destruct(Layout _ Visit)as(St&Pad&As_&Ap&Rs&Rp).
destruct Enter as(vs&A&L&Tick).
change(extra.OPT_MMAP(eval caller)Ybq9=Some vs)in A;cbn[Ybq9 extra.OPT_MMAP eval]in A;unfold Ya in Out;rewrite Out in A.
destruct(FLOOKUP(locals caller)(strlit "addr"))as[val|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YN _ _ C _ _ Visit),Fn in L;destruct(_&&_)%bool in L;[injection L as<- _|discriminate L].
intros a Floor Pos;pose proof(w2n_lt a)as HLa.
lazymatch type of Run with evaluate(_,?entry)=_=>apply(Ybnf entry t YcZ YcY dst 20 ret(YN _ _ C _ _ Visit)St Pad eq_refl eq_refl ltac:(change(20<18446744073709551616);lia)As_ Ap ltac:(pose proof(w2n_lt YG);lia)ltac:(pose proof(w2n_lt YG);lia)ltac:(pose proof(w2n_lt Yy);lia)Run(Yjx a(memory entry a)))end.
- unfold YzR,YiR,Yok;cbn[Yjx cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.
Import QT QN QJ Qaf QG QQ QY QbW QaW QcT Qav QDJ QCr Qad QU Qdc QbG QdD Qeq.
Import panSem.
Import Qad QN QU QQ QT QJ.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qaj Qa7 QgM QaM Qar Qwt QG.
Import Qlc.
Import QN QJ Qaf ProtectedGlobal.
Import Qaq Qav QY Qad Qan QcB QbW QaW Qzx QiB QDJ QDB Qfe QgF QaQ QaY QaV.
Import list.
Import QT QN QJ Qaf Qaq QiB Qav QcT Qyy QG QY QQ QU Qbe QaQ Qad QbP QCr QbG QC8 QAl QgV Qzx QZJ QaH Qar.
Import SourceSemantics.
Import Qar QaV QY.
Import QgV QN QT QJ QG QQ QaT Qad Qab QU QiP QhA QaX QZJ Qdx Qaq Qaf Qaj QaCs QiB QbX Qdc QaH Qyy.
Import Base.
Import Qav QQ QG QJ Qaf QN QT QY Qar Qad Qan QDJ.
Import ffi.
Import QAw QN QT QU.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qaj Qab QaH Qaf QG Qaq QaV QbW QiB Qdx Qap Qdg Qav QY QbP.
Import SourceSemantics Parameters.
Import Qyy QHK QyN QZJ QhA QaMx QAl QaN4 QaMy QaQ QbG QhI QaM QCr Qav.
Import words alignment.
Import QN Qad QQ QJ QG QY QaW Qzx QiB Qav Qaq Qaf QT QbW QU Qlc QarB QCr.
Lemma Yfne {F} mark parent(wrapper u:state 64 F)q:Yq5 mark parent ->excludes_site(Yiw mark(YjT mark))(fun _=>true)Ydyp=true ->mark Ydyp=false ->collect_sites(YjT mark)Ydyp=[parent] ->code wrapper=Yi ->reached Ydyp wrapper q u ->mark q=true ->exists x,reached Ydyp wrapper parent x/\child_run parent x q u.
Proof.
intros((D&P) &Only&_)Good Off Empty C At Mark.
destruct(Ygm mark _ _ D P Ydyp wrapper u q C Good Off At Mark)as(b&x&Visit&Edge& [Here|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc7 _ _ _ _ _ C Visit Here)as I.
unfold Ye1 in I,Only;rewrite Empty in I;cbn[List.app]in I;change(List.flat_map(YbNe(YjT mark))(functions guestAst)=[parent])in Only;rewrite Only in I;destruct I as[<-|[<-|[]]];exists x;auto.
Qed.
Example ws_decode_parent_checks:excludes_site(Yiw YJK(YjT YJK))(fun _=>true)Ydyp=true/\ YJK Ydyp=false/\collect_sites(YjT YJK)Ydyp=[YcOe].
Proof. vm_compute;repeat split;reflexivity. Qed.
  Lemma Yfnf {F}(e u:state 64 F):code e=Yi ->reached Ydyp e Yw0 u ->FLOOKUP(globals u)(strlit "scratch_ptr")=FLOOKUP(globals e)(strlit "scratch_ptr").
Proof.
intros C At.
destruct ws_decode_parent_checks as(Good&Off&Empty).
destruct(Yfne YJK YcOe e u Yw0(proj1 decode_sources)Good Off Empty C At eq_refl)as(m&Visit&Ed).
destruct(seq_child_cases _ _ _ _ _ Ed)as[[_ ->]|[Bad _]];[|discriminate Bad].
exact(Ydym _ _ _(proj1 predecode_key_checks)_ _ _ _(YX0 _ _(proj1 decoder_spine_checks)_(proj2 decoder_spine_checks)e m YcOe C Visit eq_refl)C(proj2 predecode_key_checks)).
Qed.
Import QbIk Qah7 QbP Q7A QbKk QC8 QIE QDJ QCr QaMx Qzx QaQ QQ QZJ QarB Qaf QgV Qaq QJ QY QN QaV QG QarC Qad QaMy QaN4 QAl Qar.
  Theorem witness_decoder_high {F}(start en:state 64 F)cell(sp:word 64):mapped start ->base_addr start=n2w sourceBase -> (forall k,List.In k YBY ->YiN start k) ->reached QG.entry_call start YxB en ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n cell ->scratchStart<=w2n cell -> (forall v,reached YxB en Yw0 v ->YZ v) ->YfnU en cell.
Proof.
intros M B Constants Source Sp Cap Start Arena f vs body loc sh Name L u t ret At E Live.
apply bool_decide_spec in Name;subst f.
unfold lookup_code in L;rewrite decoder_code in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
pose proof(YN _ _(proj1 M)_ _ Source)as C.
change(memory t cell=memory en cell);etransitivity;[|exact Live].
destruct checked_decoder_header as(Decl&Parents&Mark).
destruct(Ygm YdJ0(fun _=>false)YdJ1 Decl Parents YxB en u decoder_body C eq_refl eq_refl At Mark)as(site&v&Visit&_& [Bad|(fn&args&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(reached_trans _ _ _ _ _ _ Source Visit)as All.
assert(Mat:YJK site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(Ybpp _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)All Mat)as ->.
assert(Lane:=YcPv start v Yw0 args _ ls rt M B All Here Enter).
destruct(Arena v Visit)as(h&fp&sc&P&O).
assert(Room:YcPI(set_locals ls(dec_clock v))cell).
{ apply(YcPJ v);[reflexivity|].
exists h,fp,sc;split;[exact P|split;[exact O|]].
pose proof(proj2(proj2 P))as S;rewrite(Yfnf en v C Visit),Sp in S;injection S as<-;exact Cap. }
assert(Fields:YcPH(set_locals ls(dec_clock v))).
{ split;[|exact Lane];intros i e field_state val In Seen Read.
exact(YcPS start v field_state Yw0 args _ ls rt i e val(proj1 M)Constants All Here Enter Seen Read). }
exact(YcPK start v t Yw0 args decoder_body ls rt _ cell M B All Here Enter Start Room Fields E I).
Qed.
Import QbKm.
  Theorem Yfng {F}(en t:state 64 F)cell buf out(low:N):code en=Yi ->w2n buf+64<=w2n cell ->w2n YG<=w2n cell ->w2n Yy<=w2n cell -> (forall p v,reached YxB en p v ->FLOOKUP(globals v)YRY=Some(ValWord buf)) ->YkB(YlB low)en -> (forall v,reached query en YMO v ->Yb5 v YcZ YcY YG) ->YfnU en cell ->evaluate(YxB,en)=(out,t) ->Yah out ->memory t cell=memory en cell.
Proof.
intros C Lb Sp Hl Nib Floor Lay Decoder Run Flow.
refine(YfnT en t cell buf out C Lb Nib _ Run Flow).
intros f vs b ls rt Leaf L u z ret Visit E Live;apply Bool.orb_true_iff in Leaf as[D|H].
- exact(Decoder f vs b ls rt D L u z ret Visit E Live).
- apply bool_decide_spec in H;subst f.
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
change(memory z cell=memory en cell);etransitivity;[exact(Yfnd en u z low ret C Floor Lay Visit E cell Sp Hl)|exact Live].
Qed.
End QbKn.
Module QQa.
Import QbQ QcA Qib QZ Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QcG QkS Qby Qd8 QawY QawZ QaG Qck QaM Qji QY Qab QaU QJ QG QQ QN QT Qah Qae Qai QbP Qap QaH Qbk Qbb Qac Qg4 Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Yfnh {F}(en:state 64 F)child:=YF en child/\YH child/\empty_word en/\ exists rec,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+104<=w2n child.
Definition Yfni {F}(s t:state 64 F):=globals t=globals s/\forall rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->forall a,a<>(rec+n2w 24)%w ->memory t a=memory s a.
Theorem Yfnj input ctxt s0 k lower s t child bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start prepared s ->lower<=clock t ->YF s child ->let registered:=fun st=>YbK st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes in registered s ->owns packet bytes ->w2n msg+176<=w2n packet ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->exists launch en mid rv head last out,reached prepared s Ycj launch/\ reached Ycj launch(Yh guestFn_frame_start)en/\Yj en=Yj launch/\ evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\ reached Ycj launch driver head/\Yj head=Yj mid/\ evaluate(driver,head)=(Some(panSem.Return out),last) /\lower<=clock last/\Yj t=Yj last/\ (exists hp,table_heap_frame s launch hp hp/\Yfni s launch) /\registered en/\(forall b len a,owns b len ->YD b len a ->memory en a=memory s a) /\ Yl en child 112=Yl s child 112/\Yfnh en child/\ (YkC en child ->registered head/\forall b len a,owns b len ->YD b len a ->memory head a=memory s a).
Proof.
intros D start U P At Time Ev registered Init Owned Room Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yhh _ _ _ _ root_frame_launch_path _ _ _ _ _(reached_root prepared s)Run)as(launch&launched&Path&Visit&_&Actual).
destruct(Ykq _ _ _ _ _ Path _ _ Actual)as(z&Back&Frame);rewrite Run in Back;injection Back as<-.
pose proof(evaluate_clock _ _ _ _ Run)as STime.
pose proof(YaP _ _ _ _ Visit)as LTime;rewrite Run,Actual in LTime;cbn[snd]in LTime.
pose proof(evaluate_clock _ _ _ _ Actual)as Earlier.
destruct(YeFv input ctxt s0 k lower s launch D U P At ltac:(lia)Path)as(Names&Keep).
assert(Active:YF launch child)by(unfold YF;now rewrite Names).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Root.
destruct(YeFw input ctxt s0 k lower launch launched child D U P Root ltac:(lia)Active Actual)as(en&mid&rv&head&last&out&Entry&In&InitRun&Head&HeadFrame&Drive&End&_).
pose proof(YaP _ _ _ _ Head)as TDrive;rewrite Actual,Drive in TDrive;cbn[snd]in TDrive.
pose proof(proj1 Init)as(hp&old&fresh&warm&Ptr&Align&High&_&_&_&_&_&_&_&_&_&_&_&_&Fits).
assert(Hp:Yn launch hp)by(unfold Yn;now rewrite Names).
assert(HF:table_heap_frame s launch hp hp).
{ constructor;try assumption;try lia;try now rewrite Names.
- exact(YbH _ _ _ _ Visit).
- exact(Qbk.reached_byte_order _ _ _ _ Visit).
- intros a Bound;apply Keep;change(w2n hp<=scratchStart)in High;lia. }
assert(Reg:registered launch).
{ refine(YhJ s launch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms Init Owned Room HF _ _);now rewrite Names. }
assert(RegEn:registered en)by(exact(YgR launch en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ In Reg)).
assert(W:forall b len a,owns b len ->YD b len a ->memory en a=memory s a).
{ intros b len a Region[_ Small];pose proof(proj2(proj2(Fits b len Region)));transitivity(memory launch a);[exact(f_equal(fun z=>memory z a)In)|].
exact(table_older_words _ _ _ _ HF a ltac:(lia)). }
assert(Cells:Yfni s launch).
{ split;[exact Names|]. intros rec Cur a Away.
destruct(YfS _ _ _ _ _ Path)as(atmark&Prefix&Data).
destruct(YXY s atmark rec(proj1 Ms)Cur Prefix)as(_&Words).
rewrite<-(f_equal fst Data:memory atmark=memory launch);exact(Words a Away). }
exists launch,en,mid,rv,head,last,out;split;[exact Visit|split;[exact Entry|split;[exact In|split;[exact InitRun|split;[exact Head|split;[exact HeadFrame|split;[exact Drive|split;[lia|split;[exact(eq_trans Frame End)|split;[exact(ex_intro _ hp(conj HF Cells))|split;[exact RegEn|split;[exact W|]]]]]]]]]]]].
destruct(Y0a input ctxt s0 k lower launch child D U P Root ltac:(lia)Active)as(rec&Fr&Cur&Floor&Gap).
pose proof(reached_trans _ _ _ _ _ _ Root Entry)as RootEn.
pose proof(Ye8 input ctxt s0 k QG.entry_call _ en(strlit "evm_empty")D RootEn ltac:(cbn;auto))as Empty.
assert(EvEn:YF en child)by(change(YF(Yj en)child);now rewrite In).
assert(CurEn:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec)).
{ change(FLOOKUP(globals(Yj en))(strlit "cur_cont")=Some(ValWord rec));now rewrite In. }
assert(CurS:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite<-Names).
split.
{ destruct(YfS _ _ _ _ _ Path)as(atmark&Prefix&Data).
destruct(YXY _ _ _(proj1 Ms)CurS Prefix)as(_&Kept).
transitivity(Yl launch child 112);[exact(f_equal(fun z=>Yl z child 112)In)|].
pose proof(f_equal fst Data:memory atmark=memory launch)as Mem;unfold Yl;rewrite<-Mem;apply Kept.
intro Bad;apply(f_equal w2n)in Bad.
assert(Fit:w2n child+280<=dimword 64).
{ destruct Fr as(_&Hi&_);change scratchEnd with 2965299200 in Hi;change(dimword 64)with 18446744073709551616;lia. }
rewrite !Yq in Bad by lia;lia. }
split;[exact(conj EvEn(conj Fr(conj Empty(ex_intro _ rec(conj CurEn(conj Floor Gap))))))|intro Quiet].
destruct(Yen8 en mid child rec rv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(path_mapped _ _ _ _ M RootEn)Empty EvEn CurEn Fr Floor Gap Quiet RegEn Owned Room InitRun)as(RegMid&Words).
split;[exact(YgR mid head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HeadFrame RegMid)|].
intros b len a Region Small;transitivity(memory mid a);[exact(f_equal(fun z=>memory z a)HeadFrame)|].
exact(eq_trans(Words b len a Region Small)(W b len a Region Small)).
Qed.
End QQa.
Module QbL.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import Qak Qnx Qc4 QaB QaA Qdi Qai.
Open Scope N_scope.
Lemma Yfnk {F}(en t:state 64 F)rv:evaluate(Yae,en)=(Some(panSem.Return rv),t) ->clock t<clock en.
Proof.
intros Run;change Yae with(Seq Qc4.fresh_tx_call(Ydv false))in Run.
destruct(YaG Qc4.fresh_tx_call(Ydv false)en t rv eq_refl Run)as(mid&Fresh&Rest).
pose proof(evaluate_clock _ _ _ _ Rest)as Later.
pose proof(YkD _ _ _ _ Fresh)as Positive.
destruct(YbP _ _ _ _ _ Fresh Logic.I)as(vs&pc&ls&rt&val&z&_&_&Body&_& ->).
pose proof(evaluate_clock _ _ _ _ Body)as T;change(clock z<=clock en-1)in T;change(clock t<=clock z)in Later;lia.
Qed.
Lemma Ycd {F} root(start:state 64 F)lower:YC root start lower ->YB root start lower ->YC root start(lower+1) /\ YB root start(lower+1).
Proof.
intros U P;split.
- intros p s f args body ls sh Full R Call Entry Cut A;exact(U p s f args body ls sh Full R Call Entry ltac:(lia)A).
- intros tag s scratch frame R Cut X Y;exact(P tag s scratch frame R ltac:(lia)X Y).
Qed.
End QbL.
Module QbKo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ Qab QY QQ QfF Qez Qgk QaH Qavj QkY QkS QaR Qk3 QaD Qb3 Qas QhN Qae QZ Qac Qby Qai QbL Qah QT QU QaT Qat QbE Qbh Qm6 QcG.
Open Scope N_scope.
Lemma Yfnl {F}(s:state 64 F)bs tx msg fence first owns:Y7 s bs tx msg fence first owns ->forall i,i=152 \/i=160 ->exists tab,Yl s msg i=Word tab/\w2n tab+88<=scratchStart.
Proof.
intros(hp&old&fresh&warm&H&Al&Hi&_&_&_&_&_&_&_&_&_&Warm&Group&_)i I.
assert(Row:exists row,List.In row message_access_rows/\record_offset row=i).
{ destruct I as[->| ->];[exists(Build_record_table 152 20 24 4);split;[now left|reflexivity]|exists(Build_record_table 160 52 56 4);split;[right;now left|reflexivity]]. }
destruct Row as(row&R& <-);destruct(Ybv _ _ _ _ _ Warm R)as(pre&item&post&Eq& ((Dom&Field) &_)).
assert(Member:List.In item((old++fresh)++warm))by(apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group item Member)as((Base&Width&Stride&Live) &_).
pose proof(YcE s hp _ _ _ _ Live Base Stride(Yo item)88(or_introl(conj eq_refl eq_refl)))as(_&_&Fit).
exists(Yo item);split;[exact Field|change(w2n hp<=scratchStart)in Hi;lia].
Qed.
Section RegisteredTail.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation regions tx log buf fence first:= (fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/ (b=bo/\ len=Yds bo arr)).
End RegisteredTail.
Theorem Yfnm input ctxt s0 k lower bo arr pl rows n bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall en mid frame msg tx log buf dir floor fence first packet stop(base:word 64->N->Prop)(watch:word 64->Prop),let owns:=Yai base packet stop in let registered:=fun s=>Y7 s bs tx msg fence first owns/\ YnC s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in wrapper_packet_origin start lower Ycq en msg packet ->reached QG.entry_call start Ycq en ->evaluate(Ycq,en)=(Some(panSem.Return(ValWord frame)),mid) ->lower<=clock mid ->Ya en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop -> (forall hp,Yn en hp ->forall a,watch a ->w2n a+8<=w2n hp) ->registered en -> (forall after last hp,reached Ycq en YaA after ->table_heap_frame en after hp hp -> (forall key,List.In key YeEe ->FLOOKUP(globals after)key=FLOOKUP(globals en)key) ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last -> (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->Ynz after frame ->Yl after frame 112=panSem.Word msg ->YdH after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->registered last/\forall a,watch a ->memory last a=memory after a) ->registered mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros D start U P en mid frame msg tx log buf dir floor fence first packet stop base watch owns registered Origin Root Run Cut Name MsgEnd Span Before(Group&Catalog)Tail.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_&_&_&Room&First&_&_&_&_&_&_&_&Fits).
destruct(Ycd _ _ _ U P)as(U' &P').
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YeEf input ctxt s0 k lower en mid frame msg hp D U' P' Root Name ltac:(change(w2n hp<=scratchStart)in High;lia)Ptr Align High Run Cut)as(after&last&Visit&Exec&Time&Exit&Cur& (Child&Named) &Layout&Saved&Link&Low&Frame&Keys&Handles).
assert(OriginAfter:wrapper_packet_origin start lower YaA after msg packet).
{ destruct Origin as(site&ls&ret&R&E&V&T&Local&Heap&To).
exists site,ls,ret;exact(conj R(conj E(conj V(conj T(conj Local(conj Heap(reached_trans _ _ _ _ _ _ To Visit))))))). }
assert(PacketOwned:owns packet(w2n stop-w2n packet))by(right;auto).
assert(After:registered after).
{ refine(YhJ en after _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp(path_mapped _ _ _ _ M Root) (conj Group Catalog)PacketOwned MsgEnd Frame _ _);apply Keys;cbn;tauto. }
destruct(Tail after last hp Visit Frame Keys OriginAfter(reached_trans _ _ _ _ _ _ Root Visit)Exec Time Cur Child Named Layout Saved Link(Handles(Yfnl en bs tx msg fence first owns Group))MsgEnd Span After)as(Result&Keep).
split;[exact(YgR last mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Result)|].
intros a W;transitivity(memory last a);[exact(f_equal(fun z=>memory z a)Exit)|rewrite(Keep a W);apply(table_older_words _ _ _ _ Frame)].
exact(Before hp Ptr a W).
Qed.
Theorem Yfnn input ctxt s0 k lower bo arr pl rows n bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall en mid frame msg tx log buf dir floor fence first packet stop(base:word 64->N->Prop)(watch:word 64->Prop),let owns:=Yai base packet stop in let registered:=fun s=>Y7 s bs tx msg fence first owns/\ YnC s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in wrapper_packet_origin start lower Ycq en msg packet ->reached QG.entry_call start Ycq en ->evaluate(Ycq,en)=(Some(panSem.Return(ValWord frame)),mid) ->lower<=clock mid ->Ya en(strlit "msg")msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop -> (forall hp,Yn en hp ->forall a,watch a ->w2n a+8<=w2n hp) ->registered en -> (forall after last hp,table_heap_frame en after hp hp -> (forall key,List.In key YeEe ->FLOOKUP(globals after)key=FLOOKUP(globals en)key) ->wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last -> (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->Ynz after frame ->Yl after frame 112=panSem.Word msg ->YdH after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->registered last/\forall a,watch a ->memory last a=memory after a) ->registered mid/\forall a,watch a ->memory mid a=memory en a.
Proof.
intros D start U P en mid frame msg tx log buf dir floor fence first packet stop base watch owns registered Origin Root Run Cut Name End Span Before Init Tail.
refine(Yfnm input ctxt s0 k lower bo arr pl rows n bs ws D U P en mid frame msg tx log buf dir floor fence first packet stop base watch Origin Root Run Cut Name End Span Before Init _).
intros after last hp _;exact(Tail after last hp).
Qed.
End QbKo.
Module QbKp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QaM Q9S QN QT QaH Qgk.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa1.
Lemma Yfno {F} root(start:state 64 F)key sh e q(s t:state 64 F)v:reached root start(Dec key sh e q)s ->evaluate(Dec key sh e q,s)=(Some(panSem.Return v),t) ->exists x u,eval s e=Some x/\reached root start q(set_var key x s) /\evaluate(q,set_var key x s)=(Some(panSem.Return v),u) /\Yj t=Yj u.
Proof.
intros At E;destruct(returned_decl _ _ _ _ _ _ _ E)as(x&u&X&B&Exit).
destruct(YbO9 _ _ _ _ _ _ _ _ _ At E)as(y&z&Y&R&Call&_).
rewrite X in Y;injection Y as<-;rewrite B in Call;injection Call as<-.
exists x,u;split;[exact X|split;[exact R|split;[exact B|rewrite Exit;reflexivity]]].
Qed.
End QbKp.
Module QbKq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QaM QN QT Qdg QaH Qgk QG Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qgk QbX Qa9 Qat.
Lemma Yfnp {F}(s t:state 64 F)ret:code s=Yi ->evaluate(YLZ,s)=(Some(panSem.Return ret),t) ->exists en failed exn handler,Yj en=Yj s/\ reached YLZ s Ya4 en/\ evaluate(Ya4,en)=(Some(Exception(strlit "EvmErr")exn),failed) /\ Yj handler=Yj failed/\(forall key,key<>strlit "perr" ->FLOOKUP(locals handler)key=FLOOKUP(locals s)key) /\ reached YLZ s Yle handler/\ evaluate(Yle,handler)=(Some(panSem.Return ret),t).
Proof.
intros C Run;unfold YLZ in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run].
assert(Fn:FLOOKUP Yi(strlit "depth0_prepare")=Some([],(Ya4,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn L)as ->.
destruct(clock s=?0)eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call s(strlit "depth0_prepare")[]Ya4 ls rt)by(exists[];auto).
set(en:=set_locals ls(dec_clock s))in*;destruct(evaluate(Ya4,en))as[[res|]failed]eqn:E;[destruct res|];try discriminate Run.
all:try solve[destruct(negb _)in Run;discriminate Run].
destruct(bool_decide _)eqn:Tag in Run;[apply bool_decide_spec in Tag;subst|discriminate Run].
destruct(FLOOKUP _ _)as[sh|]eqn:Shape in Run;[|discriminate Run];destruct(_&&_)%bool eqn:Good in Run;[|discriminate Run].
apply andb_true_iff in Good as(S&V);apply bool_decide_spec in S.
lazymatch type of Run with evaluate(_,?h)=_=>exists en,failed,v,h end.
split;[reflexivity|split;[eapply reached_child;[apply reached_root|eapply called_run;exact Enter]|]].
split;[exact E|split;[reflexivity|split;[intros key Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|split;[eapply reached_child;[apply reached_root|eapply handler_run;eassumption]|exact Run]]]].
Qed.
End QbKq.
Module QS6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QaM QN QT Qdg QaH Qgk Qaj Qaf Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QY Qfv QbKp QH4 QZ Qgk QbX QU Qa9 Qat Qep QFz QfF Q0L Ql4.
Lemma Yfnq {F}(s t:state 64 F)ret msg:Ya s(strlit "msg")msg ->code s=Yi ->evaluate(preparation,s)=(Some(panSem.Return ret),t) ->exists caller last,reached preparation s YLZ caller/\Yj caller=Yj s/\YCo caller/\Ya caller(strlit "msg")msg/\(exists bank,Ya caller(strlit "prep_reservoir")bank/\Yl s msg 48=Word bank) /\ evaluate(YLZ,caller)=(Some(panSem.Return ret),last) /\ Yj t=Yj last.
Proof.
intros Nm C Run;rewrite(proj1 prep_shape),evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s YbAY)as[[[w]| |]|]eqn:G;try discriminate Run.
pose proof(branch_run YbAY YbAc panLang.Skip s w G)as Branch.
destruct(negb _)eqn:Sel;[|rewrite(evaluate_eqn panLang.Skip)in Run;discriminate Run].
assert(At:reached preparation s YbAc s)by(eapply reached_child;[apply reached_root|rewrite(proj1 prep_shape);exact Branch]).
destruct(Yfw _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&mid&last&A&L&_&Snap&R&E&M&Clock).
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(YbAV,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ C Fn L)as ->.
change(evaluate(panLang.Return(Var Global(strlit "journal_n")),set_locals ls(dec_clock s))=(Some(panSem.Return val),mid))in Snap.
rewrite evaluate_eqn in Snap;cbn[evaluate_body]in Snap;destruct(eval _ _)eqn:J in Snap;[|discriminate Snap];destruct(_<=?_)in Snap;[injection Snap as<- <-|discriminate Snap].
pose proof E as Bound.
destruct(Yfno _ _ _ _ _ _ _ _ _ R E)as(loaded&u&LoadedValue&R1&B&Mu).
destruct(Yfno _ _ _ _ _ _ _ _ _ R1 B)as(v1&z&_&R2&H&Mz).
assert(Shape:shape_of loaded=One).
{ unfold YbAb in Bound.
rewrite evaluate_eqn in Bound;cbn[evaluate_body]in Bound;rewrite LoadedValue in Bound;lazymatch type of Bound with context[if bool_decide ?cond then _ else _]=>destruct(bool_decide cond)eqn:Sh end;[apply bool_decide_spec in Sh;symmetry;exact Sh|discriminate Bound]. }
destruct(YfI loaded Shape)as[bank ->].
destruct(YMg _(strlit "msg")48 bank LoadedValue)as(base&Named&Saved).
assert(Id:base=msg).
{ unfold Ya in Named,Nm;cbn[set_var set_locals dec_clock locals]in Named;rewrite FLOOKUP_UPDATE in Named;change(FLOOKUP(locals s)(strlit "msg")=Some(ValWord base))in Named;rewrite Nm in Named;now injection Named. }
subst base.
eexists;exists z;split;[exact R2|split;[reflexivity|split;[|split;[|split;[|split;[exact H|congruence]]]]]].
all:unfold YCo,Ya in*;cbn[set_var set_locals locals globals];rewrite !FLOOKUP_UPDATE;auto;try exact(eq_sym J).
all:exists bank;split;[reflexivity|exact Saved].
Qed.
Import QbKq.
Definition Yfnr {F}(s handler:state 64 F)msg:=exists bank,Ya handler(strlit "prep_reservoir")bank/\Yl s msg 48=Word bank.
Lemma Yfns {F}(s t:state 64 F)ret msg:code s=Yi ->Ya s(strlit "msg")msg ->evaluate(YaA,s)=(Some(panSem.Return ret),t) ->YD1 false s s t ret \/exists raised depth finish val,reached YaA s preparation s/\ reached preparation s Ya4 depth/\Yx depth=Yx s/\ evaluate(Ya4,depth)=(YdZ raised val,finish) /\ (if raised then exists h last,reached YaA s Yle h/\Yj h=Yj finish/\ evaluate(Yle,h)=(Some(panSem.Return ret),last) /\Yj t=Yj last/\ FLOOKUP(locals h)(strlit "msg")=FLOOKUP(locals s)(strlit "msg") /\Yfnr s h msg/\ (FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals s)(strlit "journal_n") ->YCo h)else Yd6t false s finish t ret).
Proof.
intros C Msg Run;destruct(Yd8G s t ret C Run)as[Skip|([] &d&fail&v&Prep&To&Eq&Body&Result&Outcome)].
- now left.
- destruct(Yfnq s t ret msg Msg C(Outcome eq_refl))as(caller&last&At&Frame&Snap&Named& (bank&Name&Cell) &Catch&End).
destruct(Yfnp caller last ret(YN _ _ C _ _ At)Catch)as(depth&finish&exn&h&Entry&In&Throw&H&Loc&Handler&Back).
right;exists true,depth,finish,exn;split;[exact Prep|split;[exact(reached_trans _ _ _ _ _ _ At In)|]].
assert(Fr:Yj depth=Yj s)by congruence.
split;[change(Yx(Yj depth)=Yx s);rewrite Fr;reflexivity|split;[exact Throw|]].
exists h,last;split;[exact(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ At Handler))|].
split;[exact H|split;[exact Back|split;[exact End|split]]].
+unfold Ya in Msg,Named;rewrite Loc by discriminate;congruence.
+split;[exists bank;split;[unfold Ya;rewrite Loc by discriminate;exact Name|exact Cell]|].
intro Kept;unfold YCo in*;rewrite Loc by discriminate;rewrite Snap, (f_equal(@globals _ _)H:globals h=globals finish),Kept,(f_equal(@globals _ _)Frame:globals caller=globals s);reflexivity.
- right;exists false,d,fail,v;exact(conj Prep(conj To(conj Eq(conj Body Result)))).
Qed.
End QS6.
Module QbKr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qap QQ QN QT Qh6 QbQ QaQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qd8 Qab QfP QC2 QgH Qaj QbGC Q2I.
Theorem Yfnt {F}(s t:state 64 F)ev rec ret:mapped s ->empty_word s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Y4o s ev(w2n rec+104) ->YkC s ev ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Y4o t ev(w2n rec+104).
Proof.
intros M Empty Fr Ev Cur Live Q Run.
destruct(YazN _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Path&Tail&End).
apply(Yf7j last t ev _(f_equal fst End)).
enough(B:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Y4o before ev(w2n rec+104))by(exact(YfaM before last ev rec ret Fr(proj1 B)(proj2 B)Tail)).
destruct Path as[(v&Body&Eq)|(v&handler&Body&Err&Eq&Hcode&Catch)].
- pose proof(eq_trans Eq(Yd8x s en z ev(Some(panSem.Return v))M Ev Q Entry ltac:(discriminate)Body))as Data.
split;[rewrite(f_equal snd Data:globals before=globals s);exact Cur|exact(Yf7j s before ev _(f_equal fst Data)Live)].
- destruct(Yiv handler before v Hcode Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact Eq.
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Mst:mapped st)by(change(mapped(Yj st));rewrite Hst;exact(YI _ _ _ _ Body Men)).
pose proof(Yd8x s en z ev(Some(panSem.Exception(strlit "EvmErr")v))M Ev Q Entry ltac:(discriminate)Body)as Same.
pose proof(eq_trans(f_equal(@Yx F)Hst)Same)as Data.
assert(Es:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal snd Data:globals st=globals s);exact Ev).
assert(Cs:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal snd Data:globals st=globals s);exact Cur).
assert(Em:empty_word st)by(unfold empty_word;rewrite(f_equal snd Data:globals st=globals s);exact Empty).
split;[rewrite(f_equal(@globals _ _)Res:globals before=globals u);exact(proj1(proj2(YNU st u ev rec rv(proj1 Mst)Es Cs Hand)))|].
exact(Yf7j u before ev _(f_equal memory Res) (YfaL st u ev rec err rv Mst Em Fr Es Cs(Yf7j s st ev _(f_equal fst Data)Live)Loc Hand)).
Qed.
End QbKr.
Module QQt.
Import QfP Qkj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcG QkS QQa QH4 QbKo QkY QaD Qb3 Qas QhN Qau Qgk Qez Qm6 Qby Qae QZ Qij Ql4 Qd8 QaG QaM Qdg QY Qab Qaj QaU QJ QG QQ QN QT Qac QaH QfF QU Qah Qai Qbk Qbb QbL ProtectedGlobal Qa4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Y8s {F}(after:state 64 F)(p:prog 64)(en:state 64 F)frame r:Prop:= (p=Ya4/\Yx en=Yx after/\exists raised v,r=YdZ raised v) \/ ((p=driver \/p=Yh guestFn_frame_start/\~YkC en frame/\Yfnh en frame) /\exists v,r=Some(panSem.Return v)).
Section Child.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation regions tx log buf fence first:= (fun b len=>YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/ (b=bo/\len=Yds bo arr)).
End Child.
Import QS6 Qaw QbGE QbGD Qct Qes Qb4 QbKr Q2I.
Theorem Yfnu(track:Prop)(Q:state 64 HostMemory.HostMemory->Prop)input ctxt s0 k lower bo arr pl rows n bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall after last frame msg tx log buf dir floor fence first packet stop(base:word 64->N->Prop)(watch:word 64->Prop),let owns:=Yai base packet stop in let registered:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last -> (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->Ynz after frame ->Yl after frame 112=panSem.Word msg ->YdH after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after ->Q after -> (forall s t,Yj t=Yj s ->Q s ->Q t) -> (forall s t h,registered s ->table_heap_frame s t h h ->Yfni s t ->Q s ->Q t) -> (forall st,Q st ->track ->Yhs st frame/\Yl st frame 16=Word(n2w 0)) -> (forall st rec,Q st ->track ->FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec) ->Y4o st frame(w2n rec+104)) -> (forall a,watch a ->exists b len,owns b len/\YD b len a) -> (forall p en r z,Y8s after p en frame r ->reached YaA after p en ->evaluate(p,en)=(r,z) ->lower<=clock z ->(forall a,watch a ->memory en a=memory after a) ->(track ->p=Yh guestFn_frame_start ->Yl en frame 112=Word msg) ->((p=Ya4 \/p=Yh guestFn_frame_start) ->Q en) ->(track ->p=driver ->Ycs en/\Yf7k en frame/\Yl en frame 16=Word(n2w 0) /\YF en frame/\Yl en frame 112=Word msg) ->registered en ->(registered z/\forall a,watch a ->memory z a=memory en a) /\(track ->p=Ya4 ->Yl z frame 112=Word msg) /\(p=Ya4 ->Q z) /\(track ->p=Yh guestFn_frame_start ->(forall a,YfaN frame a ->memory z a=memory en a) /\(forall rec,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->Y4o z frame(w2n rec+104)))) -> (forall depth finish v handler done,reached YaA after Ya4 depth ->Yx depth=Yx after ->evaluate(Ya4,depth)=(YdZ true v,finish) ->reached YaA after Yle handler ->Yj handler=Yj finish ->FLOOKUP(locals handler)(strlit "msg")=FLOOKUP(locals after)(strlit "msg") -> (FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals after)(strlit "journal_n") ->YCo handler) ->Yfnr after handler msg ->(forall a,watch a ->memory handler a=memory after a) ->evaluate(Yle,handler)=(Some(panSem.Return(ValWord frame)),done) ->registered handler ->registered done/\forall a,watch a ->memory done a=memory handler a) ->registered last/\forall a,watch a ->memory last a=memory after a.
Proof.
intros D start U P after last frame msg tx log buf dir floor fence first packet stop base watch owns registered Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init InitQ LiftQ HeapQ StackQ VectorQ Away Sites HandlerSite.
set(Good:=fun s=>registered s/\forall a,watch a ->memory s a=memory after a).
assert(Initial:Good after)by(split;[exact Init|reflexivity]).
assert(Owned:owns packet(w2n stop-w2n packet))by(right;auto).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Ycd _ _ _ U P)as(U' &P').
assert(Exit:forall s t,Yj t=Yj s ->Good s ->Good t).
{ intros s t Fm[Reg W];split;[exact(YgR s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fm Reg)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)Fm)(W a A)). }
assert(Pass:forall p en r z,Y8s after p en frame r ->reached YaA after p en ->evaluate(p,en)=(r,z) ->(track ->p=Yh guestFn_frame_start ->Yl en frame 112=Word msg) ->((p=Ya4 \/p=Yh guestFn_frame_start) ->Q en) ->(track ->p=driver ->Ycs en/\Yf7k en frame/\Yl en frame 16=Word(n2w 0) /\YF en frame/\Yl en frame 112=Word msg) ->Good en ->Good z/\(track ->p=Ya4 ->Yl z frame 112=Word msg) /\(p=Ya4 ->Q z) /\(track ->p=Yh guestFn_frame_start ->(forall a,YfaN frame a ->memory z a=memory en a) /\(forall rec,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->Y4o z frame(w2n rec+104)))).
{ intros p en r z Kind To Ev StartLink Extra Placed[Reg W].
pose proof(YaP _ _ _ _ To)as T;rewrite Run,Ev in T;cbn[snd]in T.
destruct(Sites p en r z Kind To Ev ltac:(lia)W StartLink Extra Placed Reg)as((End&Same) &SavedLink);split;[|exact SavedLink].
split;[exact End|intros a A;exact(eq_trans(Same a A)(W a A))]. }
assert(Move:forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Good s ->Good t).
{ intros s t Ms Eq Dom Byte((Group&Cat) &W).
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as Gl.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&_).
assert(Fr:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
split;[refine(YhJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp Ms(conj Group Cat)Owned Room Fr _ _);now rewrite Gl|intros a A;rewrite Mem;exact(W a A)]. }
assert(MoveQ:forall s t,registered s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Q s ->Q t).
{ intros s t Reg Eq Dom Byte Qs.
pose proof(proj1 Reg)as(h&os&fs&ws0&Ptr&Al&Max&_).
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as Gl.
refine(HeapQ s t h Reg _(conj Gl(fun _ _ a _=>f_equal(fun m=>m a)Mem))Qs);constructor;[exact Ptr|unfold Yn;now rewrite Gl|exact Al|exact(conj(N.le_refl _)Max)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a _;now rewrite Mem]. }
assert(Prepared:forall post,reached YaA after prepared post ->evaluate(prepared,post)=(Some(panSem.Return(ValWord frame)),last) ->YF post frame ->(track ->Yl post frame 112=Word msg) ->Q post ->Good post ->Good last).
{ intros post To Ev Active PostLink PostQ(Reg&W).
destruct(Yfnj input ctxt s0 k lower post last frame bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet _ D U' P' (reached_trans _ _ _ _ _ _ Root To)Cut Active Reg Owned Room Ev)as(launch&en&mid&rv&head&finish&out&Visit&Entry&In&InitRun&Head&Fh&Drive&T&Fend& (h&HF&Cells) &RegEn&Older&MessageLink&Geometry&Quiet).
pose proof(reached_trans _ _ _ _ _ _ To Visit)as ToLaunch.
assert(G:Good en).
{ split;[exact RegEn|intros a A;destruct(Away a A)as(b&len&R&Fit);exact(eq_trans(Older b len a R Fit)(W a A))]. }
assert(Qen:Q en)by exact(LiftQ launch en In(HeapQ post launch h Reg HF Cells PostQ)).
pose proof(path_mapped _ _ _ _ Ma(reached_trans _ _ _ _ _ _ ToLaunch Entry))as Me.
pose proof Geometry as(ActiveEn&Fr&Empty&rec&Name&Low&Gap).
assert(StackEn:track ->Ya9 en frame rec)by(intro Yes;exact(conj ActiveEn(conj Name(conj Empty(proj1(StackQ en Qen Yes)))))).
assert(NameHead:FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite(f_equal(@globals _ _)Fh:globals head=globals mid);exact(YfaT en mid rec rv Me Name InitRun). }
assert(HeightField:YeuJ frame(frame+n2w 16)%w)by(exists 16;split;[cbn;auto|reflexivity]).
assert(HeadFields:(forall a,YfaN frame a ->memory mid a=memory en a) ->track ->Yl head frame 16=Word(n2w 0) /\YF head frame/\Yl head frame 112=Word msg).
{ intros Keep Yes;split.
- change(Yl(Yj head)frame 16=Word(n2w 0));rewrite Fh.
exact(eq_trans(Keep _(or_introl HeightField))(proj2(StackQ en Qen Yes))).
- split;[change(YF(Yj head)frame);rewrite Fh;exact(YfaS en mid frame rv Me ActiveEn InitRun)|].
change(Yl(Yj head)frame 112=Word msg);rewrite Fh.
exact(eq_trans(Keep _(or_intror eq_refl))(eq_trans MessageLink(PostLink Yes))). }
assert(Gh:Good head/\(track ->Ycs head/\Yf7k head frame/\Yl head frame 16=Word(n2w 0) /\YF head frame/\Yl head frame 112=Word msg)).
{ destruct(classic(YkC en frame))as[IsQuiet|NQ].
- split.
+destruct(Quiet IsQuiet)as(R&K);split;[exact R|intros a A;destruct(Away a A)as(b&len&Rb&Fit);exact(eq_trans(K b len a Rb Fit)(W a A))].
+intro Yes;split.
2:{ split.
2:{ apply HeadFields;[|exact Yes]. intros a Field.
apply(proj2(Yd8z en mid frame rec rv Me Empty ActiveEn Name Fr Gap IsQuiet InitRun)).
exact(proj1(YfaO frame rec a Fr Gap Field)). }
exists rec;exact(conj NameHead(conj Low(Yf7j mid head frame _(f_equal memory Fh) (Yfnt en mid frame rec rv Me Empty Fr ActiveEn Name(VectorQ en rec Qen Yes Name)IsQuiet InitRun)))). }
exists frame,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|]]].
change(Ya9(Yj head)frame rec);rewrite Fh.
exact(YdB5 en mid frame rec rv Me Fr Gap(StackEn Yes)IsQuiet InitRun).
- assert(Writer:Y8s after(Yh guestFn_frame_start)en frame(Some(panSem.Return rv))).
{ right;split;[right;auto|eexists;reflexivity]. }
destruct(Pass _ en _ mid Writer(reached_trans _ _ _ _ _ _ ToLaunch Entry)InitRun(fun T _=>eq_trans MessageLink(PostLink T)) (fun _=>Qen)ltac:(intros _ Eq;discriminate)G)as(Gmid&_&_&Fields).
split;[exact(Exit mid head Fh Gmid)|intro Yes].
split.
2:{ split;[exists rec;exact(conj NameHead(conj Low(Yf7j mid head frame _(f_equal memory Fh)(proj2(Fields Yes eq_refl)rec Name))))|].
exact(HeadFields(proj1(Fields Yes eq_refl))Yes). }
exact(YfaU start en mid head lower frame rec rv M(Yaa _ _ _ D)U P(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ ToLaunch Head)) (N.le_trans _ _ _ T(evaluate_clock _ _ _ _ Drive))Fh Me(StackEn Yes)Fr Low Gap InitRun(fun a Fld=>proj1(Fields Yes eq_refl)a(or_introl Fld))). }
apply(Exit finish last Fend);refine(proj1(Pass driver head(Some(panSem.Return out))finish _(reached_trans _ _ _ _ _ _ ToLaunch Head)Drive ltac:(intros _ Bad;discriminate Bad)ltac:(intros[Bad|Bad];discriminate Bad) (fun T _=>proj2 Gh T)(proj1 Gh))).
right;split;[now left|eexists;reflexivity]. }
pose proof(proj1(proj2 Layout))as Active.
change(Good last).
destruct(Yfns after last(ValWord frame)msg(proj1 Ma)Named Run)as[Skip|(raised&depth&finish&v&Prep&To&Eq&Body&Result)].
- destruct Skip as(post&At&Same&Normal).
apply(Prepared post At Normal).
+unfold YF;rewrite(f_equal snd Same:globals post=globals after);exact Active.
+intro _T;unfold Yl;rewrite(f_equal fst Same:memory post=memory after);exact Link.
+exact(MoveQ after post Init Same(YbH _ _ _ _ At)(Qbk.reached_byte_order _ _ _ _ At)InitQ).
+exact(Move after post Ma Same(YbH _ _ _ _ At)(Qbk.reached_byte_order _ _ _ _ At)Initial).
- pose proof(reached_trans _ _ _ _ _ _ Prep To)as Depth.
pose proof(path_mapped _ _ _ _ Ma Depth)as Md.
pose proof(YbH _ _ _ _ Depth)as Dom;pose proof(Qbk.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Gd:Good depth)by(exact(Move after depth Ma Eq Dom Byte Initial)).
assert(Kind:Y8s after Ya4 depth frame(YdZ raised v))by(left;split;[reflexivity|split;[exact Eq|exists raised,v;reflexivity]]).
destruct(Pass _ _ _ _ Kind Depth Body ltac:(intros _ Bad;discriminate Bad) (fun _=>MoveQ after depth Init Eq Dom Byte InitQ)ltac:(intros _ Bad;discriminate Bad)Gd)as(Gf&DepthLink&Qfinish&_).
destruct raised.
+destruct Result as(handler&done&Entry&Same&Handler&End&Msg&SavedBank&Snap).
destruct(Exit finish handler Same Gf)as(RegH&WordsH).
destruct(HandlerSite depth finish v handler done Depth Eq Body Entry Same Msg Snap SavedBank WordsH Handler RegH)as(RegD&WordsD).
apply(Exit done last End);split;[exact RegD|intros a W;exact(eq_trans(WordsD a W)(WordsH a W))].
+destruct Result as(post&At&Same&Normal).
apply(Prepared post At Normal).
*unfold YF;rewrite(f_equal snd Same:globals post=globals finish).
rewrite(YbU _ _(@Yoh _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)Body).
rewrite(f_equal snd Eq:globals depth=globals after);exact Active.
*intro T;unfold Yl;rewrite(f_equal fst Same:memory post=memory finish);exact(DepthLink T eq_refl).
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
apply(MoveQ finish post(proj1 Gf)Same);[rewrite Df,Dom;exact(YbH _ _ _ _ At)|rewrite Bf,Byte;exact(Qbk.reached_byte_order _ _ _ _ At)|exact(Qfinish eq_refl)].
*destruct(evaluate_invariants _ _ _ _ Body)as(Df&_&Bf&_).
apply(Move finish post(YI _ _ _ _ Body Md)Same);[rewrite Df,Dom;exact(YbH _ _ _ _ At)|rewrite Bf,Byte;exact(Qbk.reached_byte_order _ _ _ _ At)|exact Gf].
Qed.
Theorem Yfnv input ctxt s0 k lower bo arr pl rows n bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall after last frame msg tx log buf dir floor fence first packet stop(base:word 64->N->Prop)(watch:word 64->Prop),let owns:=Yai base packet stop in let registered:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last -> (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->Ynz after frame ->Yl after frame 112=panSem.Word msg ->YdH after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after -> (forall a,watch a ->exists b len,owns b len/\YD b len a) -> (forall p en r z,Y8s after p en frame r ->reached YaA after p en ->evaluate(p,en)=(r,z) ->lower<=clock z ->(forall a,watch a ->memory en a=memory after a) ->registered en ->registered z/\forall a,watch a ->memory z a=memory en a) -> (forall depth finish v handler done,reached YaA after Ya4 depth ->Yx depth=Yx after ->evaluate(Ya4,depth)=(YdZ true v,finish) ->reached YaA after Yle handler ->Yj handler=Yj finish ->FLOOKUP(locals handler)(strlit "msg")=FLOOKUP(locals after)(strlit "msg") -> (FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals after)(strlit "journal_n") ->YCo handler) ->Yfnr after handler msg ->(forall a,watch a ->memory handler a=memory after a) ->evaluate(Yle,handler)=(Some(panSem.Return(ValWord frame)),done) ->registered handler ->registered done/\forall a,watch a ->memory done a=memory handler a) ->registered last/\forall a,watch a ->memory last a=memory after a.
Proof.
intros D start U P after last frame msg tx log buf dir floor fence first packet stop base watch owns registered Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init Away Sites Handler.
refine(Yfnu False(fun _=>True)input ctxt s0 k lower bo arr pl rows n bs ws D U P after last frame msg tx log buf dir floor fence first packet stop base watch Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init Logic.I(fun _ _ _ _=>Logic.I) (fun _ _ _ _ _ _ _=>Logic.I) (fun _ _ Bad=>False_rect _ Bad) (fun _ _ _ Bad=>False_rect _ Bad)Away _ Handler).
intros p en r z Kind To Ev T W _ _ _ Reg;split;[exact(Sites p en r z Kind To Ev T W Reg)|split;[intros[]|split;[intros _;exact Logic.I|intros[]]]].
Qed.
Theorem Yfnw input ctxt s0 k lower bo arr pl rows n bs ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall after last frame msg tx log buf dir floor fence first packet stop(base:word 64->N->Prop)(watch:word 64->Prop),let owns:=Yai base packet stop in let registered:=fun s=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in wrapper_packet_origin start lower YaA after msg packet ->reached QG.entry_call start YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) ->lower<=clock last -> (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) ->Ya after(strlit "child")frame ->Ya after(strlit "msg")msg ->opened_child_layout after frame ->Ynz after frame ->Yl after frame 112=panSem.Word msg ->YdH after frame msg ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->registered after -> (forall a,watch a ->exists b len,owns b len/\YD b len a) -> (forall p en r z,Y8s after p en frame r ->reached YaA after p en ->evaluate(p,en)=(r,z) ->lower<=clock z ->registered en ->registered z/\forall a,watch a ->memory z a=memory en a) -> (forall depth finish v handler done,reached YaA after Ya4 depth ->Yx depth=Yx after ->evaluate(Ya4,depth)=(YdZ true v,finish) ->reached YaA after Yle handler ->Yj handler=Yj finish ->FLOOKUP(locals handler)(strlit "msg")=FLOOKUP(locals after)(strlit "msg") -> (FLOOKUP(globals finish)(strlit "journal_n")=FLOOKUP(globals after)(strlit "journal_n") ->YCo handler) ->evaluate(Yle,handler)=(Some(panSem.Return(ValWord frame)),done) ->registered handler ->registered done/\forall a,watch a ->memory done a=memory handler a) ->registered last/\forall a,watch a ->memory last a=memory after a.
Proof.
intros D start U P after last frame msg tx log buf dir floor fence first packet stop base watch owns registered Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init Away Sites Handler.
refine(Yfnv input ctxt s0 k lower bo arr pl rows n bs ws D U P after last frame msg tx log buf dir floor fence first packet stop base watch Origin Root Run Cut Cur Child Named Layout Saved Link Handle Room Span Init Away _ _).
- intros p en r z K At Ev Time0 _;exact(Sites p en r z K At Ev Time0).
- intros depth finish v h done Dp Eq Ev At Same Msg Snap _ _ Ex G;exact(Handler depth finish v h done Dp Eq Ev At Same Msg Snap Ex G).
Qed.
End QQt.
Module QTr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import Q64 QoW Qe2 QdO Qas QeX Qw6 QfO Qb8N QH0 QVJ QUE QaJ QaD QaR Qat Qbh Qae QJ QQ Qa9 Qb5 Qcx Qad QZ Qbi QJS QbV Qbv QU1.
Open Scope N_scope.
Definition Yfnx {F}(s:state 64 F)msg(fence:word 64):=forall i,i=152 \/i=160 ->w2n fence<=w2n(load_table(memory s)msg i).
Lemma Yfny {F}(s:state 64 F)msg fence first:YPl s msg fence first ->Yfnx s msg fence.
Proof.
intros(top&rows&Ptr&A&High&Low&M&End&Warm&Gr&ND&Bound)i I.
inversion Warm as[|a r aa rs R Tail];subst;inversion Tail as[|b q bb qs Q Nil];subst;inversion Nil;subst.
destruct R as((_&R) &_);destruct Q as((_&Q) &_).
change(Yl s msg 152=Word(Yo r))in R;change(Yl s msg 160=Word(Yo q))in Q.
unfold load_table,Yl in*;destruct I as[->| ->];[rewrite R;cbn;specialize(Bound r(or_introl eq_refl))|rewrite Q;cbn;specialize(Bound q(or_intror(or_introl eq_refl)))];lia.
Qed.
Lemma Yfnz {F}(s:state 64 F)msg fence ws:Yfnx s msg fence ->List.Forall2(YaU s msg)message_access_rows ws ->forall r,List.In r ws ->w2n fence<=w2n(Yo r).
Proof.
intros Floor Warm.
inversion Warm as[|a r aa rs R Tail];subst;inversion Tail as[|b q bb qs Q Nil];subst;inversion Nil;subst.
destruct R as((_&R) &_);destruct Q as((_&Q) &_).
change(Yl s msg 152=Word(Yo r))in R;change(Yl s msg 160=Word(Yo q))in Q.
intros item[<-|[<-|[]]];[specialize(Floor 152(or_introl eq_refl))|specialize(Floor 160(or_intror eq_refl))];unfold load_table,Yl in*;[now rewrite R in Floor|now rewrite Q in Floor].
Qed.
Lemma Yfo0 {F}(s:state 64 F)hp parts records zones msg fence first bs tx owns:Y7 s bs tx msg fence first owns ->Yn s hp ->YcP parts records zones fence(w2n hp-w2n fence) ->Yfnx s msg fence ->YC0 s hp parts records zones msg.
Proof.
intros(h&os&fs&ws&H&Al&High&Bs&Tx&Low&M&End&Bg&Tg&Rows&Tr&Warm&Gr&_)Ptr Slab Floor.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
split;[apply(YenX _ _ _ _ _ _ _ Slab);lia|exists ws;split;[exact Warm|]].
pose proof(Yfnz s msg fence ws Floor Warm)as Bound.
intros r I;pose proof(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I))))as Ready;split;[exact Ready|].
intros p n Seg;apply(YenX _ _ _ _ _ _ _ Slab).
- pose proof(Bound r I);pose proof(Ymk s hp r p n Ready Seg);lia.
- destruct Ready as(Base&Width&Wide&Live);pose proof(YcE s hp _ _ _ _ Live Base Wide p n Seg);lia.
Qed.
Theorem Yfo1 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:Y7 s bs tx msg fence first owns ->owns packet bytes ->w2n fence<=w2n packet ->bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes ->Yfnx s msg fence ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns.
Proof.
intros Tables Own Gap(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Reads&Zones) &IX)Heat.
pose proof Tables as(h&os&fs&ws&Ptr&Al&Max&Bl&Tx&Fence&After&Top&_&_&_&_&_&_&_&Fits).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
set(more:=YeZ6 parts fence(w2n hp-w2n fence)).
destruct(YenW s hp dir parts records zones fence(w2n hp-w2n fence)Dir(proj1 Reads)Zones ltac:(lia)ltac:(lia)ltac:(lia))as(D&Slab).
assert(Ret:forall p len,YcP parts records zones p len ->YcP more records zones p len)by(intros p len R;exact(YeZB _ _ _ _ _ _ _ R)).
split;[exact Tables|exists hp,more,records,zones,old,fresh,index].
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I p len S;apply Ret;exact(Sep r I p len S).
- intros p len S;apply Ret;exact(Safe p len S).
- destruct Regions as(Bs&TxR&Ce&Bu&Ky);exact(conj(Ret _ _ Bs)(conj(Ret _ _ TxR)(conj(Ret _ _ Ce)(conj(Ret _ _ Bu)(Ret _ _ Ky))))).
- split;[apply(YenX _ _ _ _ _ _ _ Slab);specialize(Fits packet bytes Own);lia|].
exact(Yfo0 s hp more records zones msg fence first bs tx owns Tables H Slab Heat).
Qed.
Import QoW.
Theorem Yfo2 {F}(e s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor fence top packet bytes:mapped e ->Ya6 e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog e bs pl rows n bo arr tx log buf cell dir floor ->w2n bs<=w2n arr+128 ->w2n bs<=floor ->Yn e fence ->Yn s top ->aligned 3 top ->w2n fence<=w2n top<=w2n Yy ->memaddrs s=memaddrs e ->be s=be e -> (forall x,w2n bs<=w2n x ->w2n x+8<=w2n fence ->memory s x=memory e x) -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals s)k=FLOOKUP(globals e)k) ->w2n fence<=w2n packet ->bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes.
Proof.
intros M Group(h&seg&rec&zones&Dir&Snap&Ix&Floor&Bound&Regions)Order Below H T A Span Dom Byte Keep Names Gap.
pose proof(eq_trans(eq_sym(proj1 Dir))H)as E;injection E as<-.
destruct(Yehk e s bs pl rows n bo arr tx log buf dir floor h top seg rec zones M Group Dir Snap Ix Floor Below(proj1 Dir)T A Span Dom Byte Keep Names)as(D&S&I&Pieces).
assert(Reads:Y9y s top dir seg rec zones(w2n h)).
{ destruct Snap as(os&fs&Block&Tx&Full&_).
destruct(Ix h os fs(proj1 Dir)Block Tx Full)as(index&Global&_&Low&Ready&_).
apply(YeDn e s h top dir seg seg rec zones(w2n h)index Dir(YeDm e h dir seg rec zones(w2n h)Dir(N.le_refl _))Pieces Global(Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))Ready).
destruct Ready as(Base&Width&Wide&Content);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ygu e s h top _ _ _(table_lanes index)_ Content(proj1 Span)Width eq_refl Dom Byte).
intros b len a Seg[Lo End];pose proof(Ydw e h index b len(conj Base(conj Width(conj Wide Content)))Seg).
apply Keep;lia. }
destruct S as(old&fresh&B&Tr&Full&Sep).
destruct(I top old fresh T B Tr Full)as(index&Name&Width&Low&Ready&Apart&Scratch&Safe).
exists top,seg,rec,zones,old,fresh,index.
split;[exact T|split;[exact D|split;[exact B|split;[exact Tr|split;[exact(Y8M s top _ _ Full)|]]]]].
split;[intros r In _;exact(proj1(proj1 Full r In))|].
split;[exact Sep|split;[exact Name|split;[exact Width|split;[exact Low|split;[exact Ready|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
split.
- split;[exact Reads|exact(catalog_limit _ _ _ _ _(proj2(proj2(proj2(proj2(proj2 Dir))))))].
- intros b len Seg;left;pose proof(proj2 Reads index Name Ready b len Seg);lia.
Qed.
Import QSD Qcb Qan Qby Qaa Qht.
Lemma Yfo3 {F}(s:state 64 F)bs pl rows n bo arr tx log buf ws dir floor fence packet bytes msg first owns:bounded_scan_catalog s bs pl rows n bo arr tx log buf ws dir floor fence packet bytes ->Y7 s bs tx msg fence first owns ->Yfnx s msg fence ->YbA s msg.
Proof.
intros(h&parts&records&zones&old&fresh&ix&H&Dir&Bl&Tr&G&Strong&Sep&Name&Width&Order&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (Reads&Zones) &IX) (_&_&_&_&_&_&_&_&_&Fence&_)Heat hp index Ptr Nm Ri b len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(proj2 Reads index Nm Ri b len Seg)as End;split;[left;lia|].
intros warm r p k Warm In R Piece;left.
pose proof(Yfnz s msg fence warm Heat Warm r In).
pose proof(Ymk s _ r p k R Piece);lia.
Qed.
Definition Yfo4 {F}(site:state 64 F)bs pl rows n bo arr tx log buf ws dir floor fence:=forall en packet stop msg first owns,YPl site msg fence first ->table_heap_frame site en packet stop -> (forall k,List.In k[strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)k=FLOOKUP(globals site)k) ->Y7 en bs tx msg fence first owns ->owns packet(w2n stop-w2n packet) ->registered_scan_tables en bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\ YbA en msg/\ bounded_scan_catalog en bs pl rows n bo arr tx log buf ws dir floor fence packet(w2n stop-w2n packet) /\ w2n pl+64<=w2n msg/\w2n bo+72<=w2n msg.
Theorem Yfo5 {F}(e site:state 64 F)bs pl rows n bo arr tx log buf ws dir floor fence:mapped e ->Yemt e site -> (forall h x,Yn e h ->w2n YG<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) ->Ya6 e bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog e bs pl rows n bo arr tx log buf ws dir floor ->Yn e fence ->w2n YG<=w2n bs ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->Yfo4 site bs pl rows n bo arr tx log buf ws dir floor fence.
Proof.
intros M((f&h&Fp&Hp&Span) &Path&Dom&Byte&Globals)Words Group Scan Fence Sponge Ord Floor en packet stop msg first owns Warm Frame Keys Runtime Owned.
destruct Frame as[Heap Top Al Size BG TG DomEn ByteEn Older].
pose proof(eq_trans(eq_sym Fp)Fence)as E;injection E as<-.
pose proof(eq_trans(eq_sym Hp)Heap)as E;injection E as ->.
assert(C:bounded_scan_catalog en bs pl rows n bo arr tx log buf ws dir floor f packet(w2n stop-w2n packet)).
{ refine(Yfo2 e en _ _ _ _ _ _ _ _ _ _ _ _ f stop packet _ M Group Scan Ord ltac:(lia)Fp Top Al ltac:(lia) (eq_trans DomEn Dom)(eq_trans ByteEn Byte)_ _ ltac:(lia)).
- intros x B End;rewrite Older by lia;apply(Words f x Fp);lia.
- intros k[<-|[<-|[<-|[<-|[]]]]];[rewrite BG|rewrite TG|rewrite(Keys _(or_introl eq_refl))|rewrite(Keys _(or_intror(or_introl eq_refl)))];apply Globals;cbn[List.In Yha];tauto. }
assert(Heat:Yfnx en msg f).
{ intros i Off;pose proof(Yfny site msg f first Warm i Off)as K.
destruct Warm as(top&warm&Ptr&A&High&Low&Before&Bound&_).
pose proof(eq_trans(eq_sym Ptr)Heap)as E;injection E as<-.
unfold load_table in*;rewrite Older;[exact K|destruct Off as[->| ->];rewrite Yq by(pose proof(w2n_lt top);lia);lia]. }
split;[exact(Yfo1 en _ _ _ _ _ _ _ _ _ _ _ _ packet _ msg f first owns Runtime Owned ltac:(lia)C Heat)|].
split;[exact(Yfo3 en _ _ _ _ _ _ _ _ _ _ _ _ f packet _ msg first owns C Runtime Heat)|split;[exact C|]].
destruct Group as(h&old&fresh&Ptr&_&_&_&_&_&_&_&_&_&_&Fits).
pose proof(eq_trans(eq_sym Ptr)Fp)as E;injection E as<-.
destruct Runtime as(_&_&_&_&_&_&_&_&_&Limit&_).
assert(Pl:w2n pl+64<=w2n h)by(apply(proj2(proj2(Fits pl 64 ltac:(left;right;left;auto))))).
assert(Bo:w2n bo+72<=w2n h)by(apply(proj2(proj2(Fits bo 72 ltac:(left;right;right;right;left;left;right;left;auto))))).
split;lia.
Qed.
Lemma Yfo6 {F}(site en after:state 64 F)bs pl rows n bo arr tx log buf ws dir floor fence msg first packet stop hp owns:Yfo4 site bs pl rows n bo arr tx log buf ws dir floor fence ->YPl site msg fence first ->table_heap_frame site en packet stop ->table_heap_frame en after hp hp -> (forall k,List.In k[strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)k=FLOOKUP(globals site)k) -> (forall k,List.In k[strlit "bal_accounts";Yag false] ->FLOOKUP(globals after)k=FLOOKUP(globals en)k) ->Y7 after bs tx msg fence first owns ->owns packet(w2n stop-w2n packet) -> (registered_scan_tables after bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns/\ YbA after msg) /\w2n pl+64<=w2n msg/\w2n bo+72<=w2n msg.
Proof.
intros Seed Warm[P End Al Span B T D Byte Old] [Start Top Al2 Span2 B2 T2 D2 Byte2 Old2]K J Gr Owned.
pose proof(eq_trans(eq_sym Start)End)as E;injection E as<-.
assert(Frame:table_heap_frame site after packet hp).
{ constructor;try assumption;try congruence;intros a Small;rewrite Old2 by lia;exact(Old a Small). }
destruct(Seed after packet hp msg first owns Warm Frame(fun k I=>eq_trans(J k I)(K k I))Gr Owned)as(Scan&Ix&Bounded&Pl&Bo).
exact(conj(conj Scan Ix)(conj Pl Bo)).
Qed.
End QTr.
