From Candidate Require Import ProofBatch0089 ProofBatch0085 ProofBatch0095 ProofBatch0096 ProofBatch0080 ProofBatch0100 ProofBatch0094 ProofBatch0086 ProofBatch0060 ProofBatch0054 ProofBatch0006 ProofBatch0000 ProofBatch0034 ProofBatch0007 ProofBatch0057 ProofBatch0055 ProofBatch0078 ProofBatch0024 ProofBatch0039 ProofBatch0025 ProofBatch0065 ProofBatch0013 ProofBatch0047 ProofBatch0059 ProofBatch0040 ProofBatch0062 ProofBatch0075 ProofBatch0003 ProofBatch0044 ProofBatch0097 ProofBatch0090 ProofBatch0093 ProofBatch0073 ProofBatch0010 ProofBatch0011 ProofBatch0072 ProofBatch0056 ProofBatch0067 ProofBatch0002 ProofBatch0063 ProofBatch0026 ProofBatch0083 ProofBatch0023 ProofBatch0014 ProofBatch0021 ProofBatch0035 ProofBatch0004 ProofBatch0077 ProofBatch0071 ProofBatch0082 ProofBatch0012 ProofBatch0046 ProofBatch0098 ProofBatch0045 ProofBatch0028 ProofBatch0092 ProofBatch0022 ProofBatch0064 ProofBatch0019 ProofBatch0074 ProofBatch0091 ProofBatch0001 ProofBatch0081 ProofBatch0076 ProofBatch0061 ProofBatch0066 ProofBatch0088 ProofBatch0099 ProofBatch0038 ProofBatch0041 ProofBatch0052 ProofBatch0058 ProofBatch0087 ProofBatch0069 ProofBatch0053 ProofBatch0049 ProofBatch0036 ProofBatch0070 ProofBatch0079 ProofBatch0084 ProofBatch0018 ProofBatch0037 ProofBatch0043 ProofBatch0032 ProofBatch0009 ProofBatch0051 ProofBatch0029 ProofBatch0042 ProofBatch0050 ProofBatch0020 ProofBatch0008 ProofBatch0005 ProofBatch0068 ProofBatch0030 ProofBatch0031 ProofBatch0033.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE Require Parameters.
Module Qbha.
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
Import QEg Qjo QLN QbZl QzT QbhI QbhS QbhT Qb3 Qui QbUe QFj QbNw Qh1 Qas QZ QT Qan Qvx Qao QaE QdH QQ Qa9 QnO Qac Qai Qaq QJ QbX QY QaK QN Qau SiteTracker QG Qay Qby QdJ Qd3 Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Theorem Ygmv input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr9 ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhe h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->G h ->R h ->lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage_original")args ->QJ.entry_call x(strlit "get_storage_original")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Yam x bs pl rows n bo arr tx log builder msg fence first/\Ycb x t bs tx msg fence first.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(Ygmg head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache At Here)as(_&Gx&Rx&Cx&Keys&Shape).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YXA h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(YN1 x target args p ls rt(Ydb _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split;[destruct Rx as(_& (_&_&_&_&_&Rmx&_) &_);exact Rmx|].
apply(Yfc x c t bs tx msg fence first(Ya4 x c bs tx msg fence first eq_refl)).
exact(YgmY input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(Yio x c bs target eq_refl(Keys target Key)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (YcX x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time).
Qed.
Theorem Ygmw input ctxt s0 k lower sys h x t bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr9 ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhe h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yav(fun base len=>(base=tx/\len=72) \/(base=msg/\len=176))cache ->YbG h msg ->Yb7 h tx ->lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage_original")args ->QJ.entry_call x(strlit "get_storage_original")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->YfW h t tx msg.
Proof.
intros D start main Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL All Safe Ptr Cell Key Cache Sep Warm Fields At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(proj1(Ygmh h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb K88 Kpl Order PL All Cache Warm Fields)x site args At Here)as(Rx&_&_&Cx&Keys&Shape).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YXA h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(YN1 x target args p ls rt(Ydb _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Body.
refine(Yho h x t tx msg Rx _).
refine(Yho x c t tx msg(YgV x c tx msg eq_refl)_).
exact(YgmZ input ctxt s0 k sys c t bs pl rows n bo arr tx log builder msg fence first target ws cache kb lower v D Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge PL Nib Work(YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep Addr(Yio x c bs target eq_refl(Keys target Key))Run Time).
Qed.
End Qbha.
Module Qbhb.
Import Qb9f QcY Qd1.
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
Import QbNs QEg Qjo QLN QbNO QgL Qhc QbZl QbNN Qyu QzT QbhI QbhS QbhZ Qbha QbhT QbhO QbhJ QbhP Qui QbOH QbUW QbUX QbUe QFj QbNw QbNz QbUc QbNg QbNy QbFM QbO4 QbUf Qro QbFK Qh1 QajF Qas QZ QT QEr QU Qbe Qec FirstDirectRows Qw5 Qan Qvx Qao QgY QaE Qno QdH QQ Qa9 Qac Qai Q6U Qgv Qaq QJ QbX QajH Qeh Qab QY QN SiteTracker QG Qay QbO9 Qby QH0 QdJ Qd3 QaA Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem Ygmx {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbS c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe c bs addr ->Yb2 c bs tx -> (forall before last,reached YfV c Ycu before ->Ya before(strlit "addr")addr ->YbS before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(Ycu,before)=(Some(panSem.Return v),last) ->clock t<=clock last ->Yb2 before bs tx ->Yb2 last bs tx) ->G c ->R c ->evaluate(YfV,c)=(Some(panSem.Return v),t) ->Yb2 t bs tx.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Idx Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Prefix:exists mid last,lreach YfV c YCE mid/\ evaluate(YCE,mid)=(Some(panSem.Return v),last) /\Yj t=Yj last/\ Ya mid(strlit "addr")addr/\Yhe mid bs addr/\YbS mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\(G mid/\R mid) /\Yb2 mid bs tx).
{ pose proof(proj1 M)as C;pose proof(proj1 Order)as BL.
cbn[YfV Yh guestFn_get_storage body]in Run.
destruct(Yxv YfV c c t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YCg)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YD bs)))by exact Sk.
assert(Fit:w2n(YD bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YFJ c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(YjT c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YD bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- destruct(YbM _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
- split.
{ pose proof(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(Yha c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHD c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(Yglw c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(Yio c c1 bs addr eq_refl Key))as Kz.
exact(Ygly x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YD bs) (Yha z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl) (Yio z1 x1 bs addr eq_refl Kz) (YI _ _ _ _ Run1 M) (YaT _ _ _)Mark). }
assert(Mx:mapped x1)by exact(YI _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(YZV head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
split.
+pose proof(Y5f c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcT c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
exact(Yfx3 head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx(YcT z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaT _ _ _)Mark).
+split.
2:{ pose proof(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(Yha c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
exact(YgIO x1 mid bs pl rows n bo arr tx log builder msg fence first(YD bs) (YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x1 Gx) (Yd1 z1 x1 bs tx eq_refl(Ydbh c1 z1 bs pl rows n bo arr tx log builder msg fence first Rc1(Yd1 c c1 bs tx eq_refl Idx)BL(proj2 Order)G1 D1 B1 U1))Mx(YaT _ _ _)Mark). }
refine(Yfx1 head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items Mx After Order Gx _(YaT _ _ _)Mark).
apply(YcX z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YD0 c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(YcX c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
}
assert(Move:forall x y,Yj y=Yj x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcX x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct Prefix as(mid&last&L&End&Close&A&Km&Cm& (Gm&Rm) &Im).
apply(Yd1 last t bs tx Close).
pose proof(Yaa _ _ _ _ L)as Visit.
destruct(Yfxz YfV c mid last addr v Visit(proj1(path_mapped _ _ _ _ M Visit))A End)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(Yd1 mid last bs tx Frame Im).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk&Rk).
pose proof(YgmJ head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(Yio mid mark bs addr Entry Km)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
apply(Yd1 done_ last bs tx Exit).
pose proof(path_mapped _ _ _ _ M AtMark)as Mk.
pose proof(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mark Gk)as Tk.
assert(Ik:Yb2 marked bs tx).
{ split.
- exact(Ydbf mark marked bs pl rows n bo arr tx log builder msg fence first value Tk(proj1(Yd1 mid mark bs tx Entry Im))Mk Write).
- exact(Ygms mark marked bs pl rows n bo arr tx log builder msg fence first addr value Tk(Yio mid mark bs addr Entry Km)Mk K Write). }
pose proof(Y4v mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value(YcT mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm) (Yio mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
apply(Witness before done_ AtWitness Ab(YcT marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gb Rb Read);[|exact(Yd1 marked before bs tx Next Ik)].
assert(Bound:clock(snd(evaluate(YfV,c)))<=clock(snd(evaluate(Ycu,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YFl _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.
Theorem Ygmy input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys YfV c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yhe c bs addr ->YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items item ->G c ->R c ->Yb2 c bs tx ->evaluate(YfV,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Yb2 t bs tx.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Idx Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(Ygmx head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb(path_mapped _ _ _ _ Map Root)Addr Sk KeyOrd PL Gap After O BA Low Cache Key Idx _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut Ib.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp&Ptr&_&Limit&_&Ready).
pose proof Work as Proj.
destruct Proj as(_&_&_&nib&Nib&_).
pose proof(Yka input ctxt s0 k sys Ycu before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
refine(YgIS input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (Order nib Nib)_ Read End Ib).
- destruct KeyOrd;lia.
- apply(YDQ input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready(Yfww before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem Ygmz input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr9 ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhe h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->w2n pl+64<=w2n ws ->Ych h ws bs ->Ylc pl bs msg cache ->Ycj x bs tx msg fence first target ->G h ->R h ->lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Yb2 x bs tx ->Ygm h tx ->(G t/\R t) /\Yb2 t bs tx/\YfW h t tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time Ix Marks.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YNa h x site args At Here)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
assert(Close:Yj x=Yj z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(Ygmg head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b YpQ read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab&Gu&Ru&Cu&Keys&_).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YXA h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
destruct(YN1 u target read_args op ol ort(Ydb _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> &Addr).
set(e:=set_locals ol(dec_clock u))in*.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(proj1 Links)as(hp0&_&_&_&_&_&Lim0&BT0&TF0&FM0&MF0&FH0&_).
pose proof(YBW pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
destruct(YgmW input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target value ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr(All _ _ Visit)Order PL Gap After O BA Low(Yio u e bs target eq_refl(Keys target Key)) (YcT u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep OriginHead InputGap(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu) (YcX u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Gz&Rz).
pose proof(Yhn h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(Ygma input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target value ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr Order PL Gap After O BA Low(Yio u e bs target eq_refl(Keys target Key)) (YcT u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu) (YcX u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Pz&next&Cz&GapZ&LocZ&First).
pose proof Rz as(_& (_&_&_&_&_&RMz&_) &_).
destruct(proj2(YlY x bs tx msg fence first target Position Ix))as(hq&item&Pq&Sq&Rq&Wq&Q).
assert(Kz:Yhe z bs target).
{ apply(Yio x z bs target(eq_sym Close)).
exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q))))). }
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YgIG x target args p ls rt(Ydb _ _ _ _(proj1 M)At)Tx Here En)as(-> &Ax).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Body.
split.
{ exact(YgmO input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws next kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low(Yio z c bs target Close Kz) (YcT z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ OriginHead(YBW pl bs msg next ltac:(lia)ltac:(lia)LocZ) (Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz) (YcX z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time). }
split.
{
exact(Ygmy input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws next kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low(Yio z c bs target Close Kz) (YcT z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz) (YcX z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz) (Yd1 x c bs tx eq_refl Ix)Run Time). }
pose proof(Yio z c bs target Close Kz)as Kc.
pose proof(proj2(proj1(proj2 Gh)))as Fh.
pose proof(Ygmw input ctxt s0 k lower sys h u z bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target YpQ read_args _ ol ort value D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL All Safe Ptr Cell Key Cache ltac:(intros base len r l I;apply(Sep base len r l);tauto) (proj1(proj1(proj2 Gh)))Fh Visit Called Enter Read Tz)as Orig.
assert(Prev:YfW h c tx msg)by exact(Yho h z c tx msg Orig(YgV z c tx msg Close)).
refine(Yho h c t tx msg Prev _).
refine(Ygm0 input ctxt s0 k sys c t bs pl rows n bo arr tx log builder msg fence first target ws next kb lower v D Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge PL Nib Work(YcT z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)_ Ax Kc(All _ _ At)Order _(proj2 Prev Marks)Run Time).
- intros base len r l I;apply(GapZ base len r l);tauto.
- change(Yb7(Yj x)tx);rewrite Close;exact(proj2(proj1(proj2 Gz))).
Qed.
End Qbhb.
Module Qbhc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaC Qb3 Qa9 QaK Qay Qad Qbh8 QNq.
Open Scope N_scope.
  Definition Y2e {F}(h x:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=Yam x bs pl rows n bo arr tx log builder msg fence first ->Ycb h x bs tx msg fence first.
Lemma Ygn0 {F}(h x y:state 64 F)(kb:word 64)bs pl rows n bo arr tx log builder msg fence first:88<=w2n kb ->w2n kb+128<=w2n bs ->Yal bs tx ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x -> (forall a,w2n a+8<=w2n Yy -> (w2n a+8<=w2n kb \/w2n kb+32<=w2n a) -> (w2n a+8<=w2n(YD bs) \/w2n(YD bs)+52<=w2n a) ->memory y a=memory x a) ->Y2e h x bs pl rows n bo arr tx log builder msg fence first ->Y2e h y bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Low Fit Order G D B W Pre Ry.
assert(Rx:Yam x bs pl rows n bo arr tx log builder msg fence first).
{ exact(YJM y x kb bs pl rows n bo arr tx log builder msg fence first Ry Low Fit Order(eq_sym G)(eq_sym D)(eq_sym B)(fun a A I J=>eq_sym(W a A I J)) (YS bs pl rows n bo arr tx log builder fence first)Ry). }
exact(Yfc h x y bs tx msg fence first(Pre Rx) (YJM x y kb bs pl rows n bo arr tx log builder msg fence first Rx Low Fit Order G D B W)).
Qed.
Lemma Ygn1 {F}(h x y:state 64 F)(kb:word 64)bs pl rows n bo arr tx log builder msg fence first:88<=w2n kb ->w2n kb+128<=w2n bs ->Yal bs tx ->YlS x y ->Y2e h x bs pl rows n bo arr tx log builder msg fence first ->Y2e h y bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Low Fit Order(G&D&B&W).
exact(Ygn0 h x y kb bs pl rows n bo arr tx log builder msg fence first Low Fit Order G D B(fun a A _ _=>W a A)).
Qed.
End Qbhc.
Module Qbhd.
Import Qb9f QcY Qd1.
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
Import QbUr Qjo QLN QbNO QbhU Qbhb QgL Qhc QbZm QbZl QNq QbNN QzT QbhI QbhZ Qbha QbhT Qb3 Qui Qbhc QbNm QbOH QbUZ QbUu QbUa QFj QbNw QbhE Qro QbVK Qas QZ QT QxH Qck Qw5 Qan Qvx Qao QgY QaE QzL QdH QQ Qa9 Qac Qai Qaq QJ QbX Qeh QY QN SiteTracker QG Qay Qby Qd3 Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem Ygn2 input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r site0 x0 args0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s L=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr9 ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhe h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->Ycj h bs tx msg fence first target ->w2n pl+64<=w2n ws ->Ych h ws bs ->Ylc pl bs msg cache ->Ygm h tx ->G h ->R h items ->Yb2 h bs tx ->evaluate(opcode,h)=(r,t) ->lower<=clock t ->lreach opcode h site0 x0 ->YN site0(strlit "set_storage")args0 ->(G x0/\R x0 items/\Yb2 x0 bs tx/\YfW h x0 tx msg) /\Y2e h x0 bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Ih Run Time At0 Here0.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Inv:=fun u=>G u/\R u items/\Yb2 u bs tx/\YfW h u tx msg).
pose(RM:=YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
refine(YgJM h t ev(fun u=>Inv u/\Y2e h u bs pl rows n bo arr tx log builder msg fence first)r lower site0 x0 args0 M Ev Fr _ _ _(conj(conj Gh(conj Rh(conj Ih(YgV h h tx msg eq_refl)))) (fun _ _ RX=>RX))Run Time At0 Here0).
- intros x y Eq((Gx&Rx&Ix&Cx) &Pre);split.
2:{ intros _;exact(Yfc h x y bs tx msg fence first(Pre(RM x Gx)) (Ya4 x y bs tx msg fence first Eq)). }
exact(conj(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx) (conj(YcX x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx) (conj(Yd1 x y bs tx Eq Ix)(Yho h x y tx msg Cx(YgV x y tx msg Eq))))).
- intros x y Mx Op((Gx&Rx&Ix&Cx) &Pre);split.
2:{ exact(Ygn1 h x y kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Op Pre). }
pose proof(YPt head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)as Gy;split;[exact Gy|].
split;[exact(YzC x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)|].
destruct Op as(Gl&Dm&B&W).
split.
+exact(YgIf x y bs pl rows n bo arr tx log builder msg fence first kb(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)Ix ltac:(lia)Order Gl Dm B(or_introl W)).
+pose proof(RM x Gx)as(hp&_&_&_&H&_&Lim&_).
refine(Yho h x y tx msg Cx(YgMt x y bs pl rows n bo arr tx log builder msg fence first hp(RM x Gx)(RM y Gy)H Dm B _)).
change(w2n hp<=scratchStart)in Lim;intros;apply W;lia.
- intros site f args x p ls rt v z Split At Here((Gx&Rx&Ix&Cx) &Pre)En Body Bound.
split.
2:{ destruct Split as[Allowed|[->|[->| ->]]].
+ {
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpD _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YCI At))Ev)as Ex.
destruct(YH6 h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(Ygn0 h x z kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Gl Dom Byte _ Pre).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(YuF ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+destruct(proj2(Ygmf head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&c&d&_& (fl&Car) &ML).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(YpD _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YCI At))Ev)as Ex.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yw2)as ->.
set(e:=set_locals ls(dec_clock x))in*.
intros _ X RX;specialize(Pre(RM x Gx)X RX).
exact(Ygln head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl c d prior kbuf address lo items v ltac:(lia)Mx Fr Ex(All site x At) (Yi2 x e fl ev c d eq_refl Car)ML Order PL Gap After O BA Low(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx) (YcX x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Body X(Ya4 x e bs tx msg fence first eq_refl X Pre)).
+destruct(Ygmv input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound)as(Tbl&Step).
intros _;exact(Yfc h x z bs tx msg fence first(Pre Tbl)Step).
+destruct(Ygmi input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep PW Placed Loc Position Pre Gh Rh At Here En Body Bound Ix)as(Tbl&Step).
intros _;exact(Yfc h x z bs tx msg fence first(Pre Tbl)Step). }
assert(Keep:(G z/\ R z items) /\(Yb2 x bs tx ->Yb2 z bs tx) ->YfW h z tx msg ->Inv z)by(intros((A&B) &F)C;exact(conj A(conj B(conj(F Ix)C)))).
destruct Split as[Allowed|[->|[->| ->]]].
+ {
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpD _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YCI At))Ev)as Ex.
destruct(YH6 h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
destruct(Yfwc head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz&Rz&_).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(YuF ev ptr Fr Bad);lia.
- split;[exact Gz|split;[exact Rz|split]].
refine(YgIf x z bs pl rows n bo arr tx log builder msg fence first kb(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)Ix ltac:(lia)Order Gl Dom Byte _).
destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(YuF ev ptr Fr Bad);lia.
refine(Yho h x z tx msg Cx _).
pose proof(RM x Gx)as(cursor&_&_&_&H&_&Lim0&_).
destruct Eff as[S|[W|W]].
+apply(YgMt x z bs pl rows n bo arr tx log builder msg fence first cursor(RM x Gx)(RM z Gz)H Dom Byte).
intros ptr A B;apply S;intro Bad;pose proof(YuF ev ptr Fr Bad);lia.
+apply(YgMt x z bs pl rows n bo arr tx log builder msg fence first cursor(RM x Gx)(RM z Gz)H Dom Byte).
intros;apply W;right;lia.
+exact(YgTW x z bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)Gl Dom Byte W(RM x Gx)). }
+apply Keep.
*destruct(proj2(Ygmf head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&_);exact(conj Post Iwarm).
*exact(proj1(proj2(Ygmh h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb K88 Kpl Order PL All Cache(proj1(proj1(proj2 Gh))) (proj2(proj1(proj2 Gh)))))x site args p ls rt v z At Here En Body).
+apply Keep.
*exact(Ygmu input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YBW pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_);lia)Loc)Gh Rh At Here En Body Bound).
*exact(Ygmw input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL All Safe Ptr Cell Key Cache ltac:(intros base len r0 l I;apply(Sep base len r0 l);tauto) (proj1(proj1(proj2 Gh))) (proj2(proj1(proj2 Gh)))At Here En Body Bound).
+destruct(Ygmz input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep PW Placed Loc(Yci h x bs tx msg fence first target(Pre(RM x Gx))Position)Gh Rh At Here En Body Bound Ix Marks)as((A&B) &Iz&Cz).
exact(conj A(conj B(conj Iz Cz))).
Qed.
End Qbhd.
Module Qbhe.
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
Import QaC Qb3 Qbhc QT Qag QU QSA Qf6 Qck QaF QbK Qao QaG QaU QQ Qbd Qaz Qcn QJ QgT Qab QsB QgH QaK Qnl QN QKi QbFX Qap QfN.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
  Lemma Ygn3 {F} (op:N) (Kind:List.In op YfZJ)main(start a out:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:Ya7 a ev rec ->reached main start Yz a ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->let Q:=fun y=>Y2e a y bs pl rows n bo arr tx log builder msg fence first/\YF y ev/\ FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\empty_word y in(forall h y r,reached main start(Yh(Yvr op))h ->Yj h=Yj a ->evaluate(Yh(Yvr op),h)=(r,y) ->Yah r ->Y2e a y bs pl rows n bo arr tx log builder msg fence first) ->evaluate(Yz,a)=(None,out) ->Y2e a out bs pl rows n bo arr tx log builder msg fence first/\YF out ev/\FLOOKUP(globals out)(strlit "cur_cont")=Some(ValWord rec).
Proof.
intros Live Site Fetch M Fe Gap Low Q Body Call.
set(en:=YaY a(n2w op)).
pose proof(YiG main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yj y=Yj x ->Q x ->Q y).
{ intros x y SF(I&St).
split.
{ intro Ry;exact(Yfc a x y bs tx msg fence first(I(Ycs y x bs pl rows n bo arr tx log builder msg fence first(eq_sym SF)Ry)) (Ya4 x y bs tx msg fence first SF)). }
unfold YF,empty_word in*;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yh(Yvr op))h ->Yj h=Yj a ->evaluate(Yh(Yvr op),h)=(r,y) ->Yah r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev&Cur& (w&W) &_).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals a)as G.
assert(Code:code h=Yi)by(rewrite(f_equal(@code 64 _)Eq:code h=code a);exact(proj1 M)).
unfold YF in*.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->keeps_key key allow(Yh(Yvr op))=true ->FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yap _ _ Table(Yh(Yvr op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAR main start en z op _ _ ret(YWg op Kind) (YWf op Kind)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YAQ main start en z op _ _ exn(YWg op Kind) (YWf op Kind)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(YaC YE Yz a)as(k&W).
destruct(Yg2 a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Pcl z(set_locals(locals a)z)eq_refl(Act z _ Run Logic.I))as(I&E&C&_);exact(conj I(conj E C)).
- destruct(Act z _ Run eq_refl)as(Qz&Ez&Cz&Bz).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(Yux entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
assert(Qu:Q u).
{ split.
- intro Ru.
assert(Rz:QaK.Yam z bs pl rows n bo arr tx log builder msg fence first).
{ apply(Yje u z bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)Ru(eq_sym D) (eq_sym B)).
+intros key I;symmetry;apply Keys;exact I.
+intros p H0;symmetry;apply Words;lia. }
intros X RX;refine(Yje z u bs tx msg fence first X(Qz Rz X RX)D B Keys _).
intros p H0;apply Words;lia.
- destruct(YoY entry u ev rec err v[strlit "ev";strlit "cur_cont";strlit "evm_empty"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(K&_).
split;[unfold YF;rewrite K by(cbn;auto);exact Ez|].
split;[rewrite K by(cbn;auto);exact Cz|].
destruct Bz as(w&W0);exists w;rewrite K by(cbn;auto);exact W0. }
destruct(Pcl u out End Qu)as(I&E&C&_);exact(conj I(conj E C)).
Qed.
End Qbhe.
Module Qbhf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qjo QzT Qui QbNm QbUW QbUZ QbUa QFj Qas QT Qa2 Qvx Qao QaE QdP QdH QQ Qa9 Qac Qaq Qab QN SiteTracker Qay Qby Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev")8)(Yh guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem Ygn4 {F}(head h:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped h ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->FLOOKUP(globals h)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->G h ->R h ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->forall x site args,lreach opcode h site x ->YN site(strlit "warm_storage_key")args ->G x/\R x.
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low All Gh Rh Ch x site args At Here.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Q:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\G u/\R u).
assert(MoveQ:forall u z,Yj z=Yj u ->Q u ->Q z).
{ intros u z Eq(E&Gu&Ru).
split;[rewrite(f_equal(@globals 64 _)Eq:globals z=globals u);exact E|].
exact(conj(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u z Eq Gu) (YcX u z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Ru)). }
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
assert(Calls:YlE opcode h Q prefix_call).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(MoveQ(Yj u)u eq_refl Pre)as(E&Gu&Ru).
destruct(YH6 h u z ev kb bs q f argv bdy ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)Visit Call Allowed En Run E(All q u Visit))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Visit))as Mu.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(Yfwc head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u z prior kbuf address lo items kb Mu Gu Ru KeyHead K88 Kpl Order PL Gap After O BA Low Gl D B)as(Gz&Rz&Kz&Cz).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(YuF ev ptr Fr Bad);lia.
- apply(MoveQ z(Yj z)eq_refl).
exact(conj(eq_trans(f_equal(fun gs=>FLOOKUP gs(strlit "ev"))Gl)E)(conj Gz Rz)). }
exact(proj2(MoveQ(Yj x)x eq_refl(YgID h x Q site args(proj1 M) (MoveQ h(Yj h)eq_refl(conj Ev(conj Gh Rh)))Calls At Here))).
Qed.
End Qbhf.
Module Qbhg.
Import Qb9f Qno QcY Qd1.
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
Import QbUv QEg Qjo QLN QbhU QgL QbhY Qbhd Qhc QbZl QzC QbNN Qyu QzT QbhI QbhZ Qbha QbhT Qb3 Qui Qbhc Qbhe Qbhf QbOH QbUW QbUX QbUZ QbUu QbUa Qba0 QbVG QFj QbNw QDp QbhE Qro Qh1 Qas QZ QT Qag QxH QYJ Qe0 Qck QSn Qw5 Qayw Qayv Qan Qvx QaF Qao QaG Qzy QgY QaE Qgo QaxN QaU QzL QdH QQ Qa9 Qac Qai Qaf Qc4 QJ QaV QbX Qeh Qab Qaj QY QaxM QN SiteTracker QG Qay Qby Qd3 Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem Ygn5 input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s L=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr9 ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhe h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->Ycj h bs tx msg fence first target ->w2n pl+64<=w2n ws ->Ych h ws bs ->Ylc pl bs msg cache ->Ygm h tx ->G h ->R h items ->Yb2 h bs tx ->w2n tx+72<=w2n address ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->Y2e h t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Ih Older Run Good Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(RM:=YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
refine(YgIk h t ev(fun u=>Y2e h u bs pl rows n bo arr tx log builder msg fence first)r lower M Ev Fr _ _(fun _ _ RX=>RX)Run Good Time).
- intros x y Mx Op;exact(Ygn1 h x y kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Op).
- intros site f args x p ls rt v z In At Here Pre En Body Bound.
cbn[YXB List.map List.In]in In.
assert(Split:prefix_call f=true \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpD _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YCI At))Ev)as Ex.
destruct(YH6 h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(Ygn0 h x z kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Gl Dom Byte _ Pre).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(YuF ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+destruct(Ygn4 head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache x site args At Here)as(Gx&Rx).
destruct(proj2(Ygmf head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&c&d&_& (fl&Car) &ML).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(YpD _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YCI At))Ev)as Ex.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yw2)as ->.
set(e:=set_locals ls(dec_clock x))in*.
intros _ X RX;specialize(Pre(RM x Gx)X RX).
exact(Ygln head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl c d prior kbuf address lo items v ltac:(lia)Mx Fr Ex(All site x At) (Yi2 x e fl ev c d eq_refl Car)ML Order PL Gap After O BA Low(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx) (YcX x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Body X(Ya4 x e bs tx msg fence first eq_refl X Pre)).
+destruct(Ygmv input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound)as(Rx&Step).
intros _;exact(Yfc h x z bs tx msg fence first(Pre Rx)Step).
+assert(Ix:Yb2 x bs tx).
{ destruct(YNa h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yj x=Yj end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgIl head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache YpQ u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_&_&Iu).
apply(Yd1 end0 x bs tx Close).
exact(proj2(Ygmu input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target YpQ read_args op ol ort value D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YBW pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_);lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
destruct(Ygmi input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep PW Placed Loc Position Pre Gh Rh At Here En Body Bound Ix)as(Rx&Step).
intros _;exact(Yfc h x z bs tx msg fence first(Pre Rx)Step).
+pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(YS0 h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)as(-> &Addr&KeyArg).
set(y:=set_locals ls(dec_clock x))in*.
destruct(Ygn2 input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Ih Run Time At Here)as((Gx&R0&Ix&_) &_).
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Site.
pose proof(YcX x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl R0)as Ry.
pose proof(YDb y bs pl rows n bo arr tx prior log kbuf kb address builder msg fence first lo items ltac:(lia)Ry)as Wy.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)as Gy.
pose proof(Yd1 x y bs tx eq_refl Ix)as Iy.
pose proof(Ygmr input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy(Yci h y bs tx msg fence first target(Yfc h x y bs tx msg fence first(Pre(RM x Gx)) (Ya4 x y bs tx msg fence first eq_refl))Position)Addr KeyArg Older Body Bound)as Post.
intro Rt;refine(Yfc h x z bs tx msg fence first(Pre(RM x Gx))_).
exact(Yfc x y z bs tx msg fence first(Ya4 x y bs tx msg fence first eq_refl) (Post Rt)).
Qed.
Definition Ygn6(s:state 64 HostMemory.HostMemory)ev bs tx msg fence first:Prop:=exists cm addr,Yl s ev 112=Word cm/\Yl s cm 32=Word addr/\ Ycj s bs tx msg fence first addr/\(cm=msg \/w2n ev+280<=w2n(cm+n2w 32)%w).
Theorem Ygn7 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Yid s ev rec ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yd7 s bs pl rows n bo arr tx log builder msg fence first ->Ygn6 s ev bs tx msg fence first ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n tx+72<=w2n address ->Ygm s tx ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->Y2e s t bs pl rows n bo arr tx log builder msg fence first/\YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec).
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks K Layout Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YIi input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGv;constructor]. }
destruct(YHX start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeu=Some(ValWord kb0)).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K in Key;injection Key as<-.
destruct Layout as(ws&cache&items&Work&PW&Placed&Location&Prefix&Sep&Rows).
pose proof Loc as(pm0&addr0&P0&C0&K0&L0).
destruct(YFV s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix(ex_intro _ pm0(ex_intro _ addr0(conj P0(conj C0(conj(or_intror K0)L0))))))as(cm&target&Ptr&Cell&Safe&Account).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof Top as Ceiling;change(w2n hp<=scratchStart)in Ceiling.
refine(Ygn3 85(or_introl eq_refl)main sys s t ev rec bs pl rows n bo arr tx log builder msg fence first(proj1(proj1 Live))Path Fetch Ms Fr Gap(YcS s ev rec(proj1 Live))_ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(YnM s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Yry s h ev rec Data Live)as Stack.
pose proof(YcT s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yeu=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact K).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Body))as End;rewrite Eval in End.
destruct Loc as(pm&addr&Ep&Ec&Position&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
unfold Yl in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
pose proof(Yka input ctxt s0 k sys _ h D Sys Body)as HeadNib.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Prev.
assert(HereG:Ybz h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 Prev)(conj(proj1(proj2 Prev))(fun _ _=>eq_refl))). }
assert(Hm:Ygm h tx)by(exact(proj2(YgV s h tx msg Eq)Marks)).
pose proof(Ygn5 input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target r D M Sys Body U P Sponge Nib HeadNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL GapK After O BA LowF(fun p u A=>Sk p u(Yaa _ _ _ _ A))Safe Ptr Cell(Yio s h bs target Eq Account)Ch Sep(Yci s h bs tx msg fence first target(Ya4 s h bs tx msg fence first Eq)Position)PW(YoP s h ws bs Eq Placed)Location Hm HereG(YcX s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(pose proof(proj1 Order);lia)After Eq Rows) (Yd1 s h bs tx Eq(proj2(proj2 Ix)))Older Eval Good End)as Carry.
intro Tables;exact(Yfc s h y bs tx msg fence first(Ya4 s h bs tx msg fence first Eq) (Carry Tables)).
Qed.
End Qbhg.
Module Qbhh.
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
Import Qjo QgL QbZl QbNN QzT QbhI Qbha QbhT Qb3 Qui Qbhc Qbhf QbUW QbUX QbUZ QbUu QbUa QFj QbNw QbhE Qas QZ QT QxH Qck Qw5 Qan Qvx Qao QgY QaE QzL QdH QQ Qa9 Qac Qai Qaq QJ QbX QgT Qab QY QN SiteTracker QG Qay Qby Qd3 Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem Ygn8 {FF}(head h:state 64 FF)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache site0 x0 args0:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s L=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped h ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G h ->R h items ->lreach opcode h site0 x0 ->YN site0(strlit "get_storage_original")args0 ->Y2e h x0 bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh At0 Here0.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(RM:=YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
set(Inv:=fun u=>Y2e h u bs pl rows n bo arr tx log builder msg fence first).
assert(Frame:forall x y,Yj y=Yj x ->Inv x ->Inv y).
{ intros x y Eq Pre Ty;exact(Yfc h x y bs tx msg fence first(Pre(Ycs y x bs pl rows n bo arr tx log builder msg fence first(eq_sym Eq)Ty)) (Ya4 x y bs tx msg fence first Eq)). }
apply(Frame(Yj x0)x0 eq_refl).
refine(proj1(YgIF h x0 Inv site0 args0(proj1 M) (Frame h(Yj h)eq_refl(fun _ _ RX=>RX))_ At0 Here0)).
intros site x f args p ls rt At Here Split En z v Body Pu.
apply(Frame z(Yj z)eq_refl).
pose proof(Frame(Yj x)x eq_refl Pu)as Pre.
unfold YYH in Split;apply orb_true_iff in Split as[Allowed|Warm].
+ {
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpD _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YCI At))Ev)as Ex.
destruct(YH6 h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(Ygn0 h x z kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Gl Dom Byte _ Pre).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(YuF ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+apply bool_decide_spec in Warm;subst f;destruct(Ygn4 head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache x site args At Here)as(Gx&Rx).
destruct(proj2(Ygmf head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&c&d&_& (fl&Car) &ML).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(YpD _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YCI At))Ev)as Ex.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yw2)as ->.
set(e:=set_locals ls(dec_clock x))in*.
intros _ X RX;specialize(Pre(RM x Gx)X RX).
exact(Ygln head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl c d prior kbuf address lo items v ltac:(lia)Mx Fr Ex(All site x At) (Yi2 x e fl ev c d eq_refl Car)ML Order PL Gap After O BA Low(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx) (YcX x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Body X(Ya4 x e bs tx msg fence first eq_refl X Pre)).
Qed.
Theorem Ygn9 input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr9 ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhe h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->Ycj h bs tx msg fence first target ->G h ->R h ->lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Ycj x bs tx msg fence first target.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Created Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YNa h x site args At Here)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
assert(Close:Yj x=Yj z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
pose proof(Ygn8 head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache YpQ u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Visit Called)as Pre.
destruct(Ygmv input ctxt s0 k lower sys head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target YpQ read_args op ol ort value D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Gh Rh Visit Called Enter Read Tz)as(Tu&Step).
exact(Yci h x bs tx msg fence first target(Yfc h u x bs tx msg fence first(Pre Tu) (Yfc u z x bs tx msg fence first Step(Ya4 z x bs tx msg fence first Close)))Created).
Qed.
End Qbhh.
Module Qbhi.
Import QcY Qd1.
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
Import QLN QgL QbhY QbNN QzT Qb3 QbcJ Q0n Qui QbUG QFj Qro QbTz Qas Qcj QT QU Qan Qvx Qch QaE QQ QbM Qac Qai QJ Qeh Qab QY QN Qau QG QGL QaT Qd3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QbaH.
Local Abbreviation body:=(Yh guestFn_set_storage).
Theorem YgnA input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Ycj s bs tx msg fence first target ->Yb2 s bs tx ->Ygm s tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists en fin hp outer registry count,(YF7 s ->YF7 en) /\(Ycb s en bs tx msg fence first/\YfW s en tx msg) /\mapped en/\G en/\R en/\Ya en(strlit "addr")target/\ Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\ YG3 en tx prior log kb address lo items hp outer registry count/\ evaluate(Yru,en)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Created Ix Marks Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map(QY.reached_trans _ _ _ _ _ _ Sys Path))as M.
destruct(YgHL s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Ya8 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yj y=Yj x ->R x ->R y).
{ intros x y;exact(YcX x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
pose proof(Ya4 s account bs tx msg fence first Entry)as Pre.
destruct(YlY account bs tx msg fence first target(Yci s account bs tx msg fence first target Pre Created) (Yd1 s account bs tx Entry Ix))as(Phase&Block).
destruct(Ygmp input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(QY.reached_trans _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables) (MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead Phase Block Arg Read ltac:(lia))as(Ga&Ra).
assert(Save:Ycb s after bs tx msg fence first).
{ apply(Yfc s account after bs tx msg fence first(Ya4 s account bs tx msg fence first Entry)).
exact(YgYn input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D(QY.reached_trans _ _ _ _ _ _(QY.reached_trans _ _ _ _ _ _ Sys Path)At)U P Read ltac:(lia)ltac:(lia)target Phase Block Arg(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))). }
assert(Rec:YfW s after tx msg).
{ pose proof(YgYl input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D(QY.reached_trans _ _ _ _ _ _(QY.reached_trans _ _ _ _ _ _ Sys Path)At)U P Read ltac:(lia)ltac:(lia)target Phase Block Arg(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables)))as(_&Paid).
destruct(Paid(proj2(proj1(proj2(MoveG s account Entry Tables)))) (proj2(YgV s account tx msg Entry)Marks))as(W&_&Links).
exact(Yho s account after tx msg(YgV s account tx msg Entry)(conj W(fun _=>Links))). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot). }
destruct(YgHm head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret Me(MoveG after en Frame Ga) (MoveR after en Frame Ra)B L Ad K Ox Tail)as(x&y&hp&outer&registry&count&W&Eq&Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[refine(conj _(Yho s after x tx msg Rec(YgV after x tx msg E)));exact(Yfc s after x bs tx msg fence first Save(Ya4 after x bs tx msg fence first E))|].
destruct Rest as(A&X&Y&Z&I&J&Q&T&F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.
Theorem YgnB input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let R:=fun s rows'=>YbL s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in mapped start ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_set_storage)y ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yb2 y bs tx ->Ycj y bs tx msg fence first target ->Ygm y tx ->Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->w2n tx+72<=w2n address ->evaluate(Yh guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->YgH z/\YfW y z tx msg.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Marks Addr Arg Older Body Bound.
destruct(YgnA input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Position Iy Marks Addr Arg Body Bound)as(en&fin&hp&outer&registry&count&_& (Save&Rec) &Me&Ge&We&A&K&T&Selected&Update&Frame).
destruct(YgUC en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo L hp outer registry count target v Me We Selected Before ltac:(lia)After A K T(or_introl(Yci y en bs tx msg fence first target Save Position))Update)as(Hf&Post).
split;[apply(Yb2d fin z);[now rewrite(f_equal(@globals 64 _)Frame:globals z=globals fin)|exact Hf]|].
exact(Yho y en z tx msg Rec(Yho en fin z tx msg Post(YgV fin z tx msg Frame))).
Qed.
End Qbhi.
Module Qbhj.
Import Qb9f Qno QcY Qd1.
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
Import QbUv QEg Qjo QLN Qbhh Qbhg Qbhb QgL Qbhi Qbhd Qhc QbYD QbZl QzC QbNN Qyu QzT QbhI QbhZ Qbha QbhT Qb3 Qui QbOH QbUW QbUX QbUu QbYE Qba0 QbVG QFj QbNw QDp Qro Qh1 Qas Qcj QZ QT Qag QYJ Qe0 QSn Qayw Qayv Qan Qvx QaF Qao Qch Qzy QaE Qgo QaxN QaU QdH QQ Qa9 Qac Qai Qaf Qc4 QJ QaV QbX Qeh Qab Qaj QY QaxM QN SiteTracker QG Qay Qby Qd3 Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YgnC input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s L=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr9 ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhe h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->Ycj h bs tx msg fence first target ->w2n pl+64<=w2n ws ->Ych h ws bs ->Ylc pl bs msg cache ->Ygm h tx ->G h ->R h items ->Yb2 h bs tx ->w2n tx+72<=w2n address ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->YgH t/\YfW h t tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Ih Older Run Good Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(RM:=YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
assert(Range:forall y,G y ->YgH y).
{ intros y Gy;pose proof(RM y Gy)as(hp&_&_&_&H&Al&Lim&BT&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Lim.
exists hp;split;[exact H|split;[change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia|auto]]. }
pose proof(proj2(Ygmh h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M Links Ev Fr Kb K88 Kpl Order PL All Cache(proj1(proj1(proj2 Gh))) (proj2(proj1(proj2 Gh)))))as(Warm&Prefix).
refine(YgIk h t ev(fun u=>YgH u/\YfW h u tx msg)r lower M Ev Fr _ _(conj(Range h Gh)(YgV h h tx msg eq_refl))Run Good Time).
- intros x y Mx(Gl&Dom&Byte&W) (Hx&Cx).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Lim.
split;[apply(Yb2d x y);[now rewrite Gl|exact Hx]|].
exact(Yho h x y tx msg Cx(YgPl x y tx msg ltac:(lia)ltac:(lia)Hx Dom Byte ltac:(now rewrite Gl)W)).
- intros site f args x p ls rt v z In At Here(Hx&Cx)En Body Bound.
cbn[YXB List.map List.In]in In.
assert(Split:(f=strlit "u256_to_be32" \/f=strlit "is_warm_storage_key") \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage")by(destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];auto 8).
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+destruct(Prefix x site f args p ls rt v z At Here Allowed En Body)as(Post&Gl).
split;[apply(Yb2d x z);[now rewrite Gl|exact Hx]|exact Post].
+split.
*destruct(proj2(Ygmf head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&_);exact(Range z(proj1 Post)).
*exact(Warm x site args p ls rt v z At Here En Body).
+split.
*apply(Range z);exact(proj1(proj1(Ygmu input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YBW pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_);lia)Loc)Gh Rh At Here En Body Bound))).
*exact(Ygmw input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL All Safe Ptr Cell Key Cache ltac:(intros base len r0 l I;apply(Sep base len r0 l);tauto) (proj1(proj1(proj2 Gh))) (proj2(proj1(proj2 Gh)))At Here En Body Bound).
+assert(Ix:Yb2 x bs tx).
{ destruct(YNa h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yj x=Yj end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgIl head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache YpQ u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_&_&Iu).
apply(Yd1 end0 x bs tx Close).
exact(proj2(Ygmu input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target YpQ read_args op ol ort value D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YBW pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_);lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
pose proof(Ygn9 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Position Gh Rh At Here En Body Bound)as Created.
destruct(Ygmz input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep PW Placed Loc Created Gh Rh At Here En Body Bound Ix Marks)as((A&B) &Iz&Cz).
exact(conj(Range z A)Cz).
+pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(YS0 h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)as(-> &Addr&KeyArg).
set(y:=set_locals ls(dec_clock x))in*.
destruct(Ygn2 input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Ih Run Time At Here)as((Gx&R0&Ix&_) &Pre).
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Site.
pose proof(YcX x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl R0)as Ry.
pose proof(YDb y bs pl rows n bo arr tx prior log kbuf kb address builder msg fence first lo items ltac:(lia)Ry)as Wy.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)as Gy.
pose proof(Yd1 x y bs tx eq_refl Ix)as Iy.
pose proof(YgnB input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy(Yci h y bs tx msg fence first target(Yfc h x y bs tx msg fence first(Pre(RM x Gx)) (Ya4 x y bs tx msg fence first eq_refl))Position) (proj2(YgV x y tx msg eq_refl)(proj2 Cx Marks))Addr KeyArg Older Body Bound)as Post.
exact(conj(proj1 Post)(Yho h x z tx msg Cx(Yho x y z tx msg(YgV x y tx msg eq_refl)(proj2 Post)))).
Qed.
Theorem YgnD input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Yid s ev rec ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yd7 s bs pl rows n bo arr tx log builder msg fence first ->Ygn6 s ev bs tx msg fence first ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n tx+72<=w2n address ->Ygm s tx ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->YfW s t tx msg.
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks K Layout Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YIi input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGv;constructor]. }
destruct(YHX start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeu=Some(ValWord kb0)).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K in Key;injection Key as<-.
destruct Layout as(ws&cache&items&Work&PW&Placed&Location&Prefix&Sep&Rows).
pose proof Loc as(pm0&addr0&P0&C0&K0&L0).
destruct(YFV s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix(ex_intro _ pm0(ex_intro _ addr0(conj P0(conj C0(conj(or_intror K0)L0))))))as(cm&target&Ptr&Cell&Safe&Account).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof Top as Ceiling;change(w2n hp<=scratchStart)in Ceiling.
refine(YgPn main sys s t ev rec tx msg(proj1(proj1 Live))Path Fetch Ms Fr Gap(YcS s ev rec(proj1 Live))ltac:(lia)ltac:(lia)_ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(YnM s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Yry s h ev rec Data Live)as Stack.
pose proof(YcT s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yeu=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact K).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Body))as End;rewrite Eval in End.
destruct Loc as(pm&addr&Ep&Ec&Position&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
unfold Yl in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
pose proof(Yka input ctxt s0 k sys _ h D Sys Body)as HeadNib.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Prev.
assert(HereG:Ybz h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 Prev)(conj(proj1(proj2 Prev))(fun _ _=>eq_refl))). }
assert(Hm:Ygm h tx)by(exact(proj2(YgV s h tx msg Eq)Marks)).
destruct(YgnC input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target r D M Sys Body U P Sponge Nib HeadNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL GapK After O BA LowF(fun p u A=>Sk p u(Yaa _ _ _ _ A))Safe Ptr Cell(Yio s h bs target Eq Account)Ch Sep(Yci s h bs tx msg fence first target(Ya4 s h bs tx msg fence first Eq)Position)PW(YoP s h ws bs Eq Placed)Location Hm HereG(YcX s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(pose proof(proj1 Order);lia)After Eq Rows) (Yd1 s h bs tx Eq(proj2(proj2 Ix)))Older Eval Good End)as(Range&Records).
exact(conj(Yho s h y tx msg(YgV s h tx msg Eq)Records)Range).
Qed.
End Qbhj.
Module Qbhk.
Import QcY Qd1.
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
Import Qbr QgL QbhY QbaG QbNN QbTy QzT Qb3 QbcI Q0n Qui QbUG QbO0 QFj QbTz Qas QT Qa2 QU QMm Qan Qvx Qao QEJ Qda QaE QQ QbM Qac Qai QhN Qcn QJ Qeh Qab QnN QEv QY QaK QN QG QaxH Qd3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import list.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation query:=(Yh guestFn_get_account_optional).
Local Example query_keys:List.forallb(fun k=>bool_decide(k=strlit "scratch_ptr") ||call_global_check k(enabled(YGB k))query)frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example query_scratch:arena_check YdcG query=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgnE input ctxt s0 k en result target rv lower bs pl rows n bo arr tx log builder msg fence first ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start query en ->Yam en bs pl rows n bo arr tx log builder msg fence first ->Yfr en tx 8 20 target ->Ya en(strlit "addr")target ->YH ev ->Ya7 en ev rec ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(query,en)=(Some(panSem.Return rv),result) ->lower<=clock result ->Ya7 result ev rec.
Proof.
intros D start Map At R Phase Key Fr Live U P Run Time.
pose proof(path_mapped _ _ _ _ Map At)as M.
pose proof Live as(_&_&_&base&h&cap&fp&sp&_&_&_&_&_&_&_&Ptr&_&_&_&Bound).
refine(Yfx5 en result ev rec(w2n ev)Fr(N.le_refl _)_ _ Live).
- intros k0 In;pose proof(proj1(List.forallb_forall _ _)query_keys k0 In)as G.
apply orb_true_iff in G as[G|G].
+apply bool_decide_spec in G;subst k0;rewrite Ptr.
pose proof(Ypm YqW(@YsZ(YmF sp)_) (@YDq(YmF sp)(YWb sp)_)YdcF YdcD(@YdcE HostMemory.HostMemory sp))as Env.
exact(Ypr _(YWb sp)_ Env _ query_scratch en result _ M Ptr Run Logic.I).
+exact(YbN k0 _(@YnJ _ k0)_ G en result _(proj1 M)Run).
- intros a A;exact(YgYk input ctxt s0 k en result target rv a sp lower bs pl rows n bo arr tx log builder msg fence first D At R Phase Key Ptr ltac:(lia) (N.le_trans _ _ _(proj1 Fr)A)U P Run Time).
Qed.
Local Abbreviation body:=(Yh guestFn_set_storage).
Theorem YgnF input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Ycj s bs tx msg fence first target ->Yb2 s bs tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists en fin,(YF7 s ->YF7 en) /\(forall ev rec,YH ev ->Ya7 s ev rec ->Ya7 en ev rec) /\(forall sp watch,YmF sp(globals s) ->w2n sp<=w2n watch ->scratchStart<=w2n watch ->memory en watch=memory s watch) /\ Ycj en bs tx msg fence first target/\mapped en/\G en/\R en/\Ya en(strlit "addr")target/\ Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\ evaluate(YeIk,en)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Created Ix Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map(QY.reached_trans _ _ _ _ _ _ Sys Path))as M.
destruct(YgHL s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Ya8 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yj y=Yj x ->R x ->R y).
{ intros x y;exact(YcX x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
pose proof(Ya4 s account bs tx msg fence first Entry)as Pre.
destruct(YlY account bs tx msg fence first target(Yci s account bs tx msg fence first target Pre Created) (Yd1 s account bs tx Entry Ix))as(Phase&Block).
destruct(Ygmp input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(QY.reached_trans _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables) (MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead Phase Block Arg Read ltac:(lia))as(Ga&Ra).
assert(Save:Ycb s after bs tx msg fence first).
{ apply(Yfc s account after bs tx msg fence first(Ya4 s account bs tx msg fence first Entry)).
exact(YgYn input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D(QY.reached_trans _ _ _ _ _ _(QY.reached_trans _ _ _ _ _ _ Sys Path)At)U P Read ltac:(lia)ltac:(lia)target Phase Block Arg(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))). }
exists en,fin;split;[exact Width|split].
{ intros ev rec Fr Live.
apply(Yrh after en ev rec Frame).
exact(YgnE input ctxt s0 k account after target v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev rec D Map(QY.reached_trans _ _ _ _ _ _(QY.reached_trans _ _ _ _ _ _ Sys Path)At) (YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))Phase Arg Fr(Yrh s account ev rec Entry Live)U P Read ltac:(lia)). }
split.
{ intros sp watch Ptr Below High.
rewrite(f_equal(@memory 64 _)Frame:memory en=memory after),<-(f_equal(@memory 64 _)Entry:memory account=memory s).
exact(YgYk input ctxt s0 k account after target v watch sp lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D(QY.reached_trans _ _ _ _ _ _(QY.reached_trans _ _ _ _ _ _ Sys Path)At) (YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))Phase Arg ltac:(rewrite(f_equal(@globals 64 _)Entry:globals account=globals s);exact Ptr)Below High U P Read ltac:(lia)). }
split;[exact(Yci s en bs tx msg fence first target(Yfc s after en bs tx msg fence first Save(Ya4 after en bs tx msg fence first Frame))Created)|].
refine(conj _(conj(MoveG after en Frame Ga)(conj(MoveR after en Frame Ra) (conj Ad(conj K(conj _(conj Tail Exit))))))).
- pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))].
- destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot).
Qed.
Theorem YgnG input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret ev rec sp watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Ycj s bs tx msg fence first target ->Yb2 s bs tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YF7 s ->YH ev ->Ya7 s ev rec ->YmF sp(globals s) ->w2n sp<=w2n watch ->scratchStart<=w2n watch ->Ya7 t ev rec/\memory t watch=memory s watch.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Created Ix Addr Key Run Time Four Fr Live Sx Below High.
destruct(YgnF input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret D Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Created Ix Addr Key Run Time)as(mid&lastWrite&WidthQuery&KeepQuery&KeepWord&Km&Mm&Gm&Rm&Target&KeyM&Outer&Tail&Exit).
destruct(YgHm head mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret Mm Gm Rm B L Target KeyM Outer Tail)as(en&fin&hp&outer&registry&count&WidthLookup&Frame&Me&Ge&Re&A&K&T&Selected&Update&Finish).
destruct(YgUB en fin bs pl rows n bo arr tx log buf msg fence first prior kb address lo items hp outer registry count target ret ev rec Me Re Selected L(Yci mid en bs tx msg fence first target(Ya4 mid en bs tx msg fence first Frame)Km)A K T(WidthLookup(WidthQuery Four))Fr(Yrh mid en ev rec Frame(KeepQuery ev rec Fr Live))Update)as(St&Words).
split;[exact(Yrh fin t ev rec(eq_trans Exit Finish)St)|].
rewrite(f_equal(@memory 64 _) (eq_trans Exit Finish):memory t=memory fin), (Words watch High).
rewrite(f_equal(@memory 64 _)Frame:memory en=memory mid).
exact(KeepWord sp watch Sx Below High).
Qed.
End Qbhk.
Module Qbhl.
Import Qno Qb9f QcY Qd1.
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
Import QbUv QbNs QEg Qjo QLN QbNO Qbhh QgL Qbhk Qbhd Qhc QbaN QbZl QzC QbNN Qyu QbTy QzT QbhI QbhS QbhZ QbhT QbhO Qb3 Qui QbOH QbUW QbUX QbZd Qba0 QbVG QbUe QbO0 QbaL QFj QbNw QbNz QbNg QbFL QbNy QbFM QbO4 Qro QbFK QbTz Qh1 Qas QZ QT Qag QEr QU Qbe QYJ QdZ Qec FirstDirectRows QSn Qw5 Qayw Qayv Qan Qvx QaF Qao QaG Qzy QgY QaE QaxN QsF QdH QQ Qa9 Qac Qai Qcn Qaf Qc4 Qaq QJ QaV QbX Qeh Qab Qaj QEv QY QaxM QN SiteTracker QG Qay Qby QH0 Qd3 QaA QanD Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Theorem YgnH {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbS c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe c bs addr ->G c ->R c ->evaluate(YfV,c)=(Some(panSem.Return v),t) ->exists mid last,lreach YfV c YCE mid/\ evaluate(YCE,mid)=(Some(panSem.Return v),last) /\Yj t=Yj last/\ ((forall sp,YmF sp(globals c) ->YmF sp(globals mid)) /\ (forall a,scratchStart<=w2n a ->memory mid a=memory c a)) /\ Ya mid(strlit "addr")addr/\Yhe mid bs addr/\YbS mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\G mid/\R mid.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run.
pose proof(proj1 M)as C.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[YfV Yh guestFn_get_storage body]in Run.
destruct(Yxv YfV c c t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _ C En YCg)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YD bs)))by exact Sk.
assert(Fit:w2n(YD bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YFJ c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(YjT c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YD bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- pose proof(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof Rc0 as(hp&_&_&_&_&_&Lim&_&TF&FM&MF&FH&_).
assert(Bound:w2n(YD bs)+52<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;destruct Order;lia).
pose proof(lrs _ _ _ _ _ _ L(l_seql _ _ _))as Site.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Site))as Mx.
destruct(YbM _ _ x1 mid None Mark Logic.I)as(vs&b2&ls2&rt2&rv&y&A&D&E&_& ->).
lazymatch type of Mark with evaluate(panLang.Call _ _ ?xs,_)=_=>assert(Enter:QJ.entry_call x1(strlit "htab_set")xs b2 ls2 rt2)end.
{ exists vs;exact(conj A(conj D(Y5g _ _ _ _ _ Mark))). }
pose proof(YeVr c x1 _ _ _ b2 ls2 rt2 bs pl rows n bo arr tx log builder msg fence first _ _ M Rc0 Sk Order(N.le_refl _) (N.le_refl _)Site(conj eq_refl eq_refl)(or_introl eq_refl)Enter)as Ready.
split.
+intros sp Ptr;unfold YmF,scratch_key.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)Enter Qw5.YeWu)as ->.
change(FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp)).
rewrite(eq_trans(YYo(set_locals ls2(dec_clock x1))y _(proj1 Mx)E(strlit "scratch_ptr")ltac:(cbn;tauto)) (f_equal(fun gs=>FLOOKUP gs(strlit "scratch_ptr"))G1));exact Ptr.
+intros a High;exact(eq_trans(YfYg x1 y _ b2 ls2 rt2 rv _ _ Mx Enter Ready E a High) (U1 a(or_intror(N.le_trans _ _ _ Bound High)))).
- split.
+destruct(YbM _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
+split.
{ pose proof(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(Yha c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHD c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(Yglw c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(Yio c c1 bs addr eq_refl Key))as Kz.
exact(Ygly x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YD bs) (Yha z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl) (Yio z1 x1 bs addr eq_refl Kz) (YI _ _ _ _ Run1 M) (YaT _ _ _)Mark). }
assert(Mx:mapped x1)by exact(YI _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(YZV head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
split.
*pose proof(Y5f c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcT c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
exact(Yfx3 head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx(YcT z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaT _ _ _)Mark).
*refine(Yfx1 head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items Mx After Order Gx _(YaT _ _ _)Mark).
apply(YcX z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YD0 c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(YcX c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
Qed.
Theorem YgnI input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YfV c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya6 start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->YH ev ->Ya7 c ev rec ->let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbS c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe c bs addr ->G c ->R c ->evaluate(YfV,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Ya7 t ev rec.
Proof.
intros D start main Map Base Sys At U P Work Bs Limit Fr Stack builder G R Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
destruct(YgmM head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run)as(mid&last&L&End&Close&StackMid&A&Km&Cm&Gm&Rm).
apply(Yrh last t ev rec Close).
pose proof(StackMid ev rec Fr Stack)as Live.
pose proof(Yaa _ _ _ _ L)as Visit.
destruct(Yfxz YfV c mid last addr v Visit(proj1(path_mapped _ _ _ _ M Visit))A End)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(Yrh mid last ev rec Frame Live).
- apply(Yrh done_ last ev rec Exit).
pose proof(YaP _ _ _ _ AtWitness)as Bound;rewrite Run,Read in Bound;cbn[snd]in Bound.
exact(Ygmb input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first addr value v ws cache kb ev rec D Map Base Sys(reached_trans _ _ _ _ _ _ At AtWitness)U P Work Bs Limit Fr(Yrh mid mark ev rec Entry Live)(path_mapped _ _ _ _ M AtMark) (YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mark(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid mark Entry Gm)) (YcT mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm) (Yio mid mark bs addr Entry Km)K Write Next Read ltac:(lia)).
Qed.
Theorem YgnJ input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb sp watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YfV c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya6 start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yy ->YmF sp(globals c) ->scratchStart<=w2n watch ->w2n sp<=w2n watch ->let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbS c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe c bs addr ->G c ->R c ->evaluate(YfV,c)=(Some(panSem.Return v),t) ->lower<=clock t ->memory t watch=memory c watch.
Proof.
intros D start main Map Base Sys At U P Work Bs Limit Ptr High Below builder G R Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys At))as M.
destruct(YgnH head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run)as(mid&last&L&End&Close& (Sp&Mem) &A&Km&Cm&Gm&Rm).
rewrite(f_equal(@memory 64 _)Close:memory t=memory last),<-(Mem watch High).
pose proof(Yaa _ _ _ _ L)as Visit.
destruct(Yfxz YfV c mid last addr v Visit(proj1(path_mapped _ _ _ _ M Visit))A End)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- now rewrite(f_equal(@memory 64 _)Frame:memory last=memory mid).
- rewrite(f_equal(@memory 64 _)Exit:memory last=memory done_),<-(f_equal(@memory 64 _)Entry:memory mark=memory mid).
pose proof(YaP _ _ _ _ AtWitness)as Bound;rewrite Run,Read in Bound;cbn[snd]in Bound.
exact(Ygmd input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first addr value v ws cache kb sp watch D Map Base Sys(reached_trans _ _ _ _ _ _ At AtWitness)U P Work Bs Limit ltac:(rewrite(f_equal(@globals 64 _)Entry:globals mark=globals mid);exact(Sp sp Ptr))High Below(path_mapped _ _ _ _ M AtMark) (YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mark(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid mark Entry Gm)) (YcT mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm) (Yio mid mark bs addr Entry Km)K Write Next Read ltac:(lia)).
Qed.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YgnK input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr9 ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yhe h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->w2n pl+64<=w2n ws ->Ych h ws bs ->Ylc pl bs msg cache ->Ycj h bs tx msg fence first target ->G h ->R h ->lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Yb2 x bs tx ->base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YmF sp(globals x) ->scratchStart<=w2n watch ->w2n sp<=w2n watch ->Ya7 x ev rec ->Ya7 t ev rec/\memory t watch=memory x watch.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time Ix Base Bs HighPtr High Below Live.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
pose proof(Ygn9 input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Position Gh Rh At Here En Run Time)as Kx.
destruct(YNa h x site args At Here)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
assert(Close:Yj x=Yj z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(Ygmu input ctxt s0 k lower sys head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target YpQ read_args op ol ort value D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YBW pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_);lia)Loc)Gh Rh Visit Called Enter Read Tz)as((Gz&Rz) &_).
destruct(Ygmg head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b YpQ read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab&Gu&Ru&Cu&Keys&_).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YXA h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
destruct(YN1 u target read_args op ol ort(Ydb _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> &Addr).
set(e:=set_locals ol(dec_clock u))in*.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(Yhn h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(Ygma input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target value ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr Order PL Gap After O BA Low(Yio u e bs target eq_refl(Keys target Key)) (YcT u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu) (YcX u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Pz&next&Cz&GapZ&LocZ&_).
pose proof Rz as(_& (_&_&_&_&_&RMz&_) &_).
destruct(proj2(YlY x bs tx msg fence first target Kx Ix))as(hq&item&Pq&Sq&Rq&Wq&Q).
assert(Kz:Yhe z bs target).
{ apply(Yio x z bs target(eq_sym Close)).
exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q))))). }
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YgIG x target args p ls rt(Ydb _ _ _ _(proj1 M)At)Tx Here En)as(-> &Ax).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Body.
split.
- exact(YgnI input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws next kb ev rec D Map Base Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Work Bs ltac:(lia)Fr(YiI x c ev rec eq_refl Live)Ax(All _ _ At)Order PL Gap After O BA Low(YcT z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz) (Yio z c bs target Close Kz) (Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz) (YcX z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time).
- exact(YgnJ input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws next kb sp watch D Map Base Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Work Bs ltac:(lia)HighPtr High Below Ax(All _ _ At)Order PL Gap After O BA Low(YcT z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz) (Yio z c bs target Close Kz) (Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz) (YcX z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time).
Qed.
Theorem YgnL input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target items ws cache watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Ygm s tx ->Yb2 s bs tx ->YH ev ->w2n rec+104<=w2n ev ->Yid s ev rec ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->Yr9 ev cm kb ->Yl s ev 112=Word cm ->Yl s cm 32=Word target ->Ycj s bs tx msg fence first target ->Ya6 start ws ->w2n pl+64<=w2n ws ->Ych s ws bs ->Ylc pl bs msg cache ->YbS s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->YbL s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->YMe ev watch ->scratchStart<=w2n watch ->w2n rec<=w2n watch ->Ye9 ev rec watch ->YF t ev/\memory t watch=memory s watch.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib Kpl PL KeyGap After O BA LowFloor Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run Off High Level Hand.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&Hp&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YIi input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGv;constructor]. }
destruct(YHX start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeu=Some(ValWord kb0)).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as<-.
rename K0 into Key.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
refine(YgUM main sys s t ev rec watch Path Fetch Ms Fr Gap Hand _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(YnM s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Yry s h ev rec Data Live)as Stack.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as OrigGh.
assert(Gh:Ybz h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 OrigGh)(conj(proj1(proj2 OrigGh))(fun _ _=>eq_refl))). }
pose proof(Yka input ctxt s0 k sys _ h D Sys Body)as HandlerNib.
pose proof(YcX s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcT s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yeu=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yl in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
pose proof(Yci s h bs tx msg fence first target(Ya4 s h bs tx msg fence first Eq)Position)as Created.
destruct(proj2(YlY h bs tx msg fence first target Created(Yd1 s h bs tx Eq Reads)))as(hq&item&Pq&Sq&Rq&Wq&Q).
assert(BlockKey:Yhe h bs target)by(exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q)))))).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Top;lia).
assert(RoomSk:w2n(YD bs)+52<=scratchStart)by(change(w2n Yy)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base&cap&sp&_&_&Sp&LeSp&_).
assert(BelowSp:w2n sp<=w2n watch)by lia.
refine(YgUK h y ev rec r lower kb bs watch sp Sp Off High Mh Fr Kh Fit RoomSk(fun q u L=>Sk q u(Yaa _ _ _ _ L))_(proj1(proj1 Stack))Eval Good End).
intros site f args x p ls rt v z[<-|[<-|[<-|[<-|[]]]]]At Here Px Sx En Call Bound.
- destruct(proj2(Ygmf h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Gh Rh Ch)x site args p ls rt v z At Here En Call)as(_&_&c&d&Tables).
split;[exact(Yfx6 x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))Fr Px Tables(Sk _ _(Yaa _ _ _ _ At))Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))as Mx.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yw2)as ->.
destruct Tables as(Rx&_&Links).
pose proof(Yha x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(YfYi(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v Mx Rx' (proj1 Px)Fr Links(Sk _ _(Yaa _ _ _ _ At))Order Call watch High).
- destruct(Ygmg h h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Gh Rh Ch At Here)as(_&Gx&_&Cx&Keys&Shape).
subst site.
pose proof(YXA h x ev cm target kb Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At)as T.
destruct(YN1 x target args p ls rt(Ydb _ _ _ _(proj1 Mh)At)T Here En)as(-> &Addr).
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in*.
split.
+exact(Ygmc input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec D M Base Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)Fr(Yrh x c ev rec eq_refl Px) (YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c(Ycv h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) (Yio x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
+exact(Ygme input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch D M Base Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)Sx High BelowSp(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c(Ycv h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) (Yio x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
- assert(Ix:Yb2 x bs tx).
{ destruct(YNa h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yj x=Yj end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgIl h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache YpQ u read_args Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Ch Gh Rh(Yd1 s h bs tx Eq Reads)Visit Called)as(_&_&Iu).
apply(Yd1 end0 x bs tx Close).
exact(proj2(Ygmu input ctxt s0 k lower sys h h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target YpQ read_args op ol ort value D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep HandlerNib Kh(YBW pl bs msg cache ltac:(lia)ltac:(lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
exact(YgnK input ctxt s0 k lower sys h h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec D M Sys Body U P Sponge Nib HandlerNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep PW(YoP s h ws bs Eq Placed)Loc Created Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp Px).
- destruct(Ygn2 input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib HandlerNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep Created PW(YoP s h ws bs Eq Placed)Loc(proj2(YgV s h tx msg Eq)Marks)Gh Rh(Yd1 s h bs tx Eq Reads)Eval End At Here)as((Gx&Rx&Ix&_) &Pre).
destruct(YS0 h x ev cm target kb site args p ls rt Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At Here En)as(-> &Addr&KeyArg).
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Ycv h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(YcX x c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After eq_refl Rx)as Rc.
pose proof(Yci h c bs tx msg fence first target(Yfc h x c bs tx msg fence first(Pre(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h x Gx)) (Ya4 x c bs tx msg fence first eq_refl))Created)as Kc.
exact(YgnG input ctxt s0 k lower sys h c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v ev rec sp watch D M Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Gc(YDb c bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Rc)PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib HandlerNib Kc(Yd1 x c bs tx eq_refl Ix)Addr KeyArg Call Bound(YgHK x args ls rt(Ydb _ _ _ _(proj1 Mh)At)En)Fr(Yrh x c ev rec eq_refl Px)Sx BelowSp High).
Qed.
End Qbhl.
Module Qbhm.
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
Import ListNotations.
Import QaC QbU8 QbUF QbhV Qba6 QbUL QbUK QbUG QZ QU QDN QPq QQJ Qvx QaE QaxR QQ Qcy QaK QaQ QN Qat Qau QGL QaT Qae QbC Qa0 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Lemma decided_refl(a:word 64):bool_decide(a=a)=true. Proof. apply bool_decide_spec;reflexivity. Qed.
  Theorem YgnM {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X:Y7 s bs tx msg fence first X ->Yam t bs pl rows n bo arr tx log builder msg fence first ->mapped s ->YbL s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->YG3 s tx floor log kb address lo items hp outer registry count ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address -> (w2n target<=w2n log \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)) ->evaluate(Yru,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first X.
Proof.
intros RX RMt M(prior& (rn&_&_&_&_& (top&old&fresh&warm&Lay) &Owners&Ext&_) &_) (Count&_&Id&Live&Targets&Ptr&Keys&Inner&_&Cover&Choice)BLog Low After Before Addr K Table Query Run.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Lay as(P&_).
unfold Yn in H,P;rewrite H in P;injection P as<-.
destruct(Ext hp old fresh warm Lay)as(_&Ne).
assert(NoneExt:Yu9 s bs pl rows n bo arr tx log builder msg fence first[]).
{ intros h os fs ws L;destruct L as(_&_&_&_&_&_&_&_&_&_&_&_&_&Group&_);split;[exact Group|intros r0 m H0;contradiction]. }
destruct(Ygmk s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm[]X Lay NoneExt RX(fun q H=>False_rect _ H))as(Gr&Bounds).
set(owns:=fun b len=>YS bs pl rows n bo arr tx log builder fence first b len \/X b len).
set(active:=(old++fresh)++warm)in*.
assert(Log:owns log YP)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct Choice as[Miss|(r&I&W&Pair)].
- destruct(YeXK s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
set(rest:=YUD outer active).
assert(Group:Ydd s hp owns(outer::rest)).
{ apply(YxQ s hp owns active);[|exact Gr].
intros q[<-|I0];[exact InO|exact(proj1(proj1(YsT _ _ _)I0))]. }
assert(Diff:forall q,List.In q rest ->Yq outer<>Yq q)by(intros q I0;exact(not_eq_sym(proj2(proj1(YsT _ _ _)I0)))).
pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_&_&_&Tx&_&G&ND&_).
assert(Width:Yau outer=20).
{ destruct(Ybq _ _ _ _(Build_record_table 32 20 24 8)Tx ltac:(cbn[tx_rows List.In];tauto))as(pre&q&post&E&Bind&Size&_).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:Yq outer=Yq q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(Yl s tx 32=Word(Yq q))in Sq;congruence).
rewrite(Ya9 s hp hp outer q(proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
assert(Post:exists stop row,Yn t stop/\ w2n hp<=w2n stop/\ Yq row=Yq outer/\Ydd t stop owns(row::rest) /\ (forall b len a,owns b len ->YU b len log YP ->YC b len a ->memory t a=memory s a)).
{ destruct Query as[Early|[High End]].
- destruct(YgHl s t hp log outer target kb ret owns rest M H Base Al Fit J Cap Ro(YgHr s tx hp log kb outer registry target Live Early)Table Addr Group Diff Bounds Log K Miss Run)as(stop&row&src&Pt&_&Grow&Id&_&New&_&_&Gt&Unique&Keep&_).
exists stop,row;refine(conj Pt(conj _(conj Id(conj _ Keep))));[lia|].
exact(YxQ t stop owns(src::row::rest)(row::rest)(fun _ Iq=>or_intror Iq)Gt).
- destruct(YgTv s t hp log outer target kb ret owns rest M H Base Al Fit J Cap Ro High ltac:(lia)Table Addr Group Diff Bounds Log K Miss Run)as(stop&row&src&Pt&_&Grow&Id&_&New&_&_&Gt&Unique&Keep&_).
exists stop,row;refine(conj Pt(conj _(conj Id(conj _ Keep))));[lia|].
exact(YxQ t stop owns(src::row::rest)(row::rest)(fun _ Iq=>or_intror Iq)Gt). }
destruct Post as(stop&row&Pt&Grow&Id&Gt&Keep).
refine(proj1(proj2(Ygmj s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm stop[] (row::rest)X Lay BLog After Pt _ RMt(fun b len a Part=>Keep b len a(or_introl Part))Gt _ _))).
+intros b len U;destruct(Bounds b len(or_intror U));lia.
+intros q Iq;destruct(bool_decide(Yq q=Yq outer))eqn:E.
*apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
*exists q;split;[right;apply YsT;split;[exact Iq|intro Eq;rewrite Eq,decided_refl in E;discriminate]|reflexivity].
+intros r0 m H0;contradiction.
- destruct(Each r I)as(Tr&Earlier&_).
destruct(Cover(Yq r)(ex_intro _ r(conj I(conj eq_refl W))))as(q&Iq&Eq).
destruct(Ext hp old fresh warm Lay)as(G0&_).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(Ya9 s hp hp q r(proj1(proj1 G0 q Iq'))(proj1 Tr)Eq)as ->.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Group:Ydd s hp base(r::active)).
{ apply(YxQ s hp base(items++active));[|exact G0].
intros q[<-|I0];[exact Iq'|apply List.in_or_app;right;exact I0]. }
pose proof(YeJ7 s hp kb r Al Tr Earlier)as Q.
assert(Jbase:base log YP)by(left;left;right;right;right;left;right;split;reflexivity).
destruct(YgHX s t hp log r kb ret base active M H Fit J Cap Tr Q Pair K Group(fun q Im=>Ne r q Iq Im) (fun b len B=>Bounds b len(or_introl B))Jbase Run)as(stop&row&Pt&_&Grow&Id&_&_&Gt&Keep&_).
refine(proj1(proj2(Ygmj s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm stop[]active X Lay BLog After Pt _ RMt Keep _ _ _))).
+intros b len U;destruct(Bounds b len(or_intror U));lia.
+split;[|intros m q Im Iq0;exact(proj2 Gr m q Im Iq0)].
intros m Im;exact(conj(proj1(proj1 Gt m(or_intror Im)))(proj2(proj1 Gr m Im))).
+intros m Im;exists m;auto.
+intros r0 m H0;contradiction.
Qed.
End Qbhm.
Module Qbhn.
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
Import QaC QbU8 QbUE QbUF QbhV QbUL QbUK QbUG QU QDN QPq QQJ Qvx Qaa QaE QaxR Qng QQ Qcy QaxK Qbi QaK QaQ QN Qau QGL Qb0N Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Lemma decided_refl(a:word 64):bool_decide(a=a)=true. Proof. apply bool_decide_spec;reflexivity. Qed.
Theorem YgnN {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X:Y7 s bs tx msg fence first X ->(forall q,List.In q items ->Yav X q) ->Yam t bs pl rows n bo arr tx log builder msg fence first ->mapped s ->YbL s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->YG3 s tx floor log kb address lo items hp outer registry count ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address -> (eval s YEJ=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YN3 s hp outer target) ->evaluate(Yru,s)=(Some(panSem.Return ret),t) ->exists next,(Yu9 t bs pl rows n bo arr tx log builder msg fence first next/\Y7 t bs tx msg fence first X/\(forall q,List.In q next ->Yav X q)) /\ (forall r,List.In r items ->exists q,List.In q next/\Yq q=Yq r) /\ (forall last,FLOOKUP(globals t)journal_key=Some(ValWord last) ->w2n last=w2n count+2 ->exists q,List.In q next/\Yq q=hp).
Proof.
intros RX Away RMt M(prior& (rn&_&_&_&_& (top&old&fresh&warm&Lay) &Owners&Ext&_) &_) (Count&_&Id&Live&Targets&Ptr&Keys&Inner&_&Cover&Choice)BLog Low After Before Addr K Table Query Run.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Lay as(P&_).
unfold Yn in H,P;rewrite H in P;injection P as<-.
destruct(Ext hp old fresh warm Lay)as(_&Ne).
destruct(Ygmk s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items X Lay Ext RX Away)as(Gr&Bounds).
set(owns:=fun b len=>YS bs pl rows n bo arr tx log builder fence first b len \/X b len).
set(active:=(old++fresh)++warm)in*.
assert(Log:owns log YP)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct Choice as[Miss|(r&I&W&Pair)].
- destruct(YeXK s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
assert(Q:YN3 s hp outer target).
{ destruct(Query Miss)as[Early|Q];[exact(YgHr s tx hp log kb outer registry target Live Early)|exact Q]. }
set(rest:=YUD outer active).
assert(Group:Ydd s hp owns(outer::(items++rest))).
{ apply(YxQ s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(YsT _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yq outer<>Yq q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(YsT _ _ _)I0)))]. }
destruct(YgHl s t hp log outer target kb ret owns(items++rest)M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log K Miss Run)as(stop&row&src&Pt&_&Grow&Id&_&New&_&_&Gt&Unique&Keep&_).
exists(src::items);split;[|split;[intros q Iq;exists q;auto using List.in_cons|intros;exists src;split;[left;reflexivity|exact New]]].
refine(Ygmj s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm stop(src::items)(row::rest)X Lay BLog After Pt _ RMt(fun b len a Part=>Keep b len a(or_introl Part))_ _ _).
+intros b len U;destruct(Bounds b len(or_intror U));lia.
+apply(YxQ t stop owns(src::row::(items++rest)));[|exact Gt].
intros q[<-|Iq];[left;reflexivity|right];apply List.in_app_or in Iq as[Iq|[<-|Iq]];[right;apply List.in_or_app;left;exact Iq|left;reflexivity|right;apply List.in_or_app;right;exact Iq].
+intros q Iq;destruct(bool_decide(Yq q=Yq outer))eqn:E.
*apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
*exists q;split;[right;apply YsT;split;[exact Iq|intro Eq;rewrite Eq,decided_refl in E;discriminate]|reflexivity].
+intros q m[<-|Iq]Im;[|exact(Ne q m Iq Im)].
destruct(proj1(proj1 Gr m(List.in_or_app _ _ _(or_intror Im))))as(B&_&Wide&Rep).
pose proof(YcI s hp _ _ _ _ Rep B Wide(Yq m)88(or_introl(conj eq_refl eq_refl))).
rewrite New;intro E;rewrite E in*;lia.
- destruct(Each r I)as(Tr&Earlier&_).
destruct(Cover(Yq r)(ex_intro _ r(conj I(conj eq_refl W))))as(q&Iq&Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(Ya9 s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=YUD r items).
assert(Group:Ydd s hp owns(r::(rest++active))).
{ apply(YxQ s hp owns(items++active));[|exact Gr].
intros q[<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(YsT _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->Yq r<>Yq q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(YsT _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(YeJ7 s hp kb r Al Tr Earlier)as Q.
destruct(YgHX s t hp log r kb ret owns(rest++active)M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)as(stop&row&Pt&_&Grow&Id&_&_&Gt&Keep&_).
exists(row::rest);split.
+refine(Ygmj s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm stop(row::rest)active X Lay BLog After Pt _ RMt(fun b len a Part=>Keep b len a(or_introl Part))Gt _ _).
*intros b len U;destruct(Bounds b len(or_intror U));lia.
*intros m Im;exists m;auto.
*intros a m[<-|Ia]Im;[rewrite Id;exact(Ne r m Iq Im)|exact(Ne a m(proj1(proj1(YsT _ _ _)Ia))Im)].
+split.
*intros a Ia;destruct(bool_decide(Yq a=Yq r))eqn:E.
-- apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
-- exists a;split;[right;apply YsT;split;[exact Ia|intro Ea;rewrite Ea,decided_refl in E;discriminate]|reflexivity].
*intros last C Two.
pose proof(YgHk s t log hp r kb ret M H Fit J Cap Tr Pair K ltac:(exact(proj1(proj2(proj2(Each r I)))))Run)as Updates.
destruct(Yean s t tx hp log kb outer registry count r kb ret M Live I Targets Ptr Keys Inner Count Low ltac:(lia)(or_intror After)Pair K Q Updates Run)as(Ct&Room&_).
unfold journal_key in C;rewrite Ct in C;injection C as<-.
rewrite Yo in Two by(change(dimword 64)with 18446744073709551616;unfold YbO in Room;lia);lia.
Qed.
End Qbhn.
Module Qbho.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbNN QzT QbV6 Qbhn QbUK QbUG Qas QU Qvx Qxr QaE QQ QaxK QaQ Qau QGL.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Theorem YgnO {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret hp outer registry count X:let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in Y7 s bs tx msg fence first X ->(forall q,List.In q items ->Yav X q) ->mapped s ->G s ->YG3 s tx prior log kb address lo items hp outer registry count ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->w2n kb+128<=w2n log ->lo<=w2n hp ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address -> (eval s YEJ=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YN3 s hp outer target) ->evaluate(Yru,s)=(Some(panSem.Return ret),t) ->G t ->YbL s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->Y7 t bs tx msg fence first X/\exists next,YbL t bs pl rows n bo arr tx prior log kb address builder msg fence first lo next/\ (forall q,List.In q next ->Yav X q).
Proof.
intros G builder RX Sep M Gs State Before L After Older Buf Hp Addr K Table Query Run Gt Rows.
pose proof(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head t Gt)as RM.
destruct(YgnN s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X RX Sep RM M Rows State Before L After Older Addr K Table Query Run)as(next& (Ext&RT&Saved) &Old&New).
pose proof(YgJ0 s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret M Rows State L After Older Addr K Table Query Run)as Owners.
destruct(YgHs s t bs tx prior log kb address lo items hp outer registry count msg fence first _ target ret M(proj1(proj1 Gs))State L After Older Buf Hp Addr K Table Query Run)as(last&sources&C&Cap&Dir&Targets&Low&Change).
split;[exact RT|exists next;split;[|exact Saved];exists sources;split;[exists last|exact Low]].
refine(conj C(conj Cap(conj Dir(conj Targets(conj RM(conj Owners(conj Ext _))))))).
destruct State as(_&_&_&_&_&_&_&_&_&Cover&_).
assert(Kept:forall p,Ygu registry p ->exists q,List.In q next/\Yq q=p).
{ intros p R;destruct(Cover p R)as(r&I& <-);exact(Old r I). }
destruct Change as[(_& ->)|(Two&fresh&A&_& ->)];[exact Kept|].
intros p(src& [<-|I] &Id&Width).
- rewrite<-Id,A;exact(New last C Two).
- exact(Kept p(ex_intro _ src(conj I(conj Id Width)))).
Qed.
End Qbho.
Module Qbhp.
Import QcY Qd1.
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
Import QbTu QbV2 QbVB Qeh QaQ Qae QbUS QzT Qui QbUG QFj QbTz Qas QT QU Qan Qvx QaE QQ QbM QtS Qn9 Qb9j Qac Qai QJ Qab QY QN QG QGL Qd3 Qb3 Qbcz QbNN Qbho Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_set_storage).
Theorem YgnP input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->account_key_phase true s tx target ->Yfn s bs target ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists en fin hp outer registry count,(YF7 s ->YF7 en) /\Ycb s en bs tx msg fence first/\mapped en/\G en/\R en/\Ya en(strlit "addr")target/\ Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\ YG3 en tx prior log kb address lo items hp outer registry count/\ evaluate(Yru,en)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map(QY.reached_trans _ _ _ _ _ _ Sys Path))as M.
destruct(YgHL s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Ya8 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yj y=Yj x ->R x ->R y).
{ intros x y;exact(YcX x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
destruct(YgI5 input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(QY.reached_trans _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables) (MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead(account_key_phase_frame true s account tx target Entry Phase) (YiX s account bs target Entry Block)Arg Read ltac:(lia))as(Ga&Ra).
assert(Save:Ycb s after bs tx msg fence first).
{ apply(Yfc s account after bs tx msg fence first(Ya4 s account bs tx msg fence first Entry)).
exact(YgaQ input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D(QY.reached_trans _ _ _ _ _ _(QY.reached_trans _ _ _ _ _ _ Sys Path)At)U P Read ltac:(lia)ltac:(lia)target(account_key_phase_frame true s account tx target Entry Phase) (YiX s account bs target Entry Block)Arg(YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot). }
destruct(YgHm head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret Me(MoveG after en Frame Ga) (MoveR after en Frame Ra)B L Ad K Ox Tail)as(x&y&hp&outer&registry&count&W&Eq&Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(Yfc s after x bs tx msg fence first Save(Ya4 after x bs tx msg fence first E))|].
destruct Rest as(A&X&Y&Z&I&J&Q&T&F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.
Theorem YgnQ input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let R:=fun s rows'=>YbL s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in mapped start ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_set_storage)y ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yb2 y bs tx ->w2n target+20<=w2n bs ->Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->Y7 y bs tx msg fence first X ->(forall q,List.In q L ->Yav X q) ->w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->evaluate(Yh guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->Y7 z bs tx msg fence first X/\exists next,R z next/\(forall q,List.In q next ->Yav X q).
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg RY Sep Kpl Older Above Packet Body Bound.
destruct(YgHB y bs pl rows n bo arr tx log builder msg fence first target(Yqf y bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gy))) (proj2(proj1(proj2 Gy)))Iy Position)as(Phase&Block).
destruct(YgnP input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Addr Arg Body Bound)as(en&fin&hp&outer&registry&count&_&Save&Me&Ge&We&A&K&T&Selected&Update&Frame).
pose proof(YgIu head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v Me Ge We Selected PL Before After O BA Low Above ltac:(lia)A K T Update)as Gf.
assert(Floor:lo<=w2n hp).
{ pose proof(proj1(proj1 Ge))as(top&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof Selected as(_&_&_& (_&_&_&_&He&_) &_).
unfold Yn in H,He;rewrite He in H;injection H as<-.
specialize(Bounds packet(w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)));lia. }
destruct(YgnO head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v hp outer registry count X(Save X RY)Sep Me Ge Selected Before ltac:(lia)After Older ltac:(lia)Floor A K T ltac:(intros;left;lia)Update Gf We)as(RF&next&Wf&Apart).
split;[exact(Ya4 fin z bs tx msg fence first Frame X RF)|].
exists next;split;[|exact Apart].
exact(YcX fin z bs pl rows n bo arr tx prior log kb address builder msg fence first lo next Before After Frame Wf).
Qed.
End Qbhp.
Module Qbhq.
Import QcY Qd1.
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
Import QzT Qb3 Qbhm QbaI Qbhp Qas QT QU Qan Qvx QaE QQ QtS Qn9 Qai QJ Qeh QgT QaK QaQ QN QG Qd3 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgnR input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let R:=fun s rows'=>YbL s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in mapped start ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_set_storage)y ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yb2 y bs tx ->(w2n target+27<=w2n bs+80 \/ (w2n Yy<=w2n target/\w2n target+20<=dimword 64)) ->Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->w2n tx+72<=w2n address ->evaluate(Yh guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->Yam z bs pl rows n bo arr tx log builder msg fence first ->Ycb y z bs tx msg fence first.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg Older Body Bound Post.
assert(Keys:account_key_phase true y tx target/\Yfn y bs target).
{ destruct Position as[Early|High].
- exact(YgUE y bs pl rows n bo arr tx log builder msg fence first target(Yqf y bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gy))) (proj2(proj1(proj2 Gy)))Iy Early).
- split;left;[exact(conj(proj1 Iy)High)|exact(conj(proj2 Iy)High)]. }
destruct Keys as(Phase&Block).
destruct(YgnP input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Addr Arg Body Bound)as(en&fin&hp&outer&registry&count&_&Save&Me&Ge&We&A&K&T&Selected&Update&Frame).
apply(Yfc y en z bs tx msg fence first Save).
refine(Yfc en fin z bs tx msg fence first _(Ya4 fin z bs tx msg fence first Frame)).
intros X RX.
exact(YgnM en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo L hp outer registry count target v X RX(Ycs z fin bs pl rows n bo arr tx log builder msg fence first(eq_sym Frame)Post)Me We Selected Before ltac:(lia)After Older A K T ltac:(destruct Position;[left;lia|now right])Update).
Qed.
End Qbhq.
Module Qbhr.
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
Import QEg Qjo QbTD QzT Qb3 Qui QFj QbNx QbNw QbNz Qbh9 QbhB Qas QT QU Qan Qvx QaE Qno QQ Qa9 QtS Qb9j Qac Qai Q6U Qgv QJ QbX Qab QY QN QG Qay QbO9 Qby Qd3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YgnS {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbS c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yfn c bs addr -> (forall before last,reached original c Ycu before ->Ya before(strlit "addr")addr ->YbS before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(Ycu,before)=(Some(panSem.Return v),last) ->clock t<=clock last ->Ycb before last bs tx msg fence first) ->G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->Ycb c t bs tx msg fence first.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yj y=Yj x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcX x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(Y19 original c c t addr v(reached_root _ _) (proj1 M)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(Ya4 c t bs tx msg fence first Frame).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk&Rk).
pose proof(Yfwy head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(YiX c mark bs addr Entry Key)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
apply(Yfc c mark t bs tx msg fence first(Ya4 c mark bs tx msg fence first Entry)).
apply(Yfc mark marked t bs tx msg fence first(Yglg head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(YiX c mark bs addr Entry Key)Gk Rk K Write)).
apply(Yfc marked before t bs tx msg fence first(Ya4 marked before bs tx msg fence first Next)).
refine(Yfc before done_ t bs tx msg fence first _(Ya4 done_ t bs tx msg fence first Exit)).
pose proof(Yfx4 mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value(YcT c mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cache) (YiX c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
apply(Witness before done_ AtWitness Ab(YcT marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gb Rb Read).
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(Ycu,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YFl _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.
Theorem YgnT input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun x=>YbL x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys original c ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YD bs)) ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yfn c bs addr ->YbS c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items item ->G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Ycb c t bs tx msg fence first.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
refine(YgnS head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb(path_mapped _ _ _ _ Map Root)Addr Sk KeyOrd PL Gap After O BA Low Cache Key _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp&Ptr&_&Limit&_&Ready).
pose proof Work as Proj.
destruct Proj as(_&_&_&nib&Nib&_).
pose proof(Yka input ctxt s0 k sys Ycu before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
refine(Yglj input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (Order nib Nib)_ Read End).
- destruct KeyOrd;lia.
- apply(YDQ input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready(Yfww before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End Qbhr.
Module Qbhs.
Import Qb9f QcY Qd1.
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
Import QEg Qjo Qhc QbZl Qyu QbUY Qbhr QzT Qb3 Qui QbOH QbUW QbZz QbUX QbUd QbUe QFj QbNw QbhC Qh1 Qas QZ QT QU Qan Qvx Qao QaE QdH QQ Qa9 QtS Qb9j Qac Qai Qaq QJ QbX Qeh QgT Qab QY QaK QN SiteTracker QG Qay Qby Qd3 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgnU input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr9 ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yfn h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->G h ->R h ->lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage_original")args ->QJ.entry_call x(strlit "get_storage_original")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Yam x bs pl rows n bo arr tx log builder msg fence first/\Ycb x t bs tx msg fence first.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YgIQ head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache At Here)as(_&Gx&Rx&Cx&Keys&Shape).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YXA h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(YN1 x target args p ls rt(Ydb _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split;[destruct Rx as(_& (_&_&_&_&_&Rmx&_) &_);exact Rmx|].
apply(Yfc x c t bs tx msg fence first(Ya4 x c bs tx msg fence first eq_refl)).
exact(YgnT input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(YiX x c bs target eq_refl(Keys target Key)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (YcX x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time).
Qed.
Theorem YgnV input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr9 ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yfn h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->w2n pl+64<=w2n ws ->Ych h ws bs ->Ylc pl bs msg cache -> (w2n target+27<=w2n bs+80 \/ (w2n Yy<=w2n target/\ w2n target+20<=dimword 64)) ->G h ->R h ->lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Yb2 x bs tx ->Yam x bs pl rows n bo arr tx log builder msg fence first/\Ycb x t bs tx msg fence first.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time Ix.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YNa h x site args At Here)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
assert(Close:Yj x=Yj z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(YgIQ head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b YpQ read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab&Gu&Ru&Cu&Keys&_).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YXA h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
destruct(YN1 u target read_args op ol ort(Ydb _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> &Addr).
set(e:=set_locals ol(dec_clock u))in*.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(proj1 Links)as(hp0&_&_&_&_&_&Lim0&BT0&TF0&FM0&MF0&FH0&_).
pose proof(YBW pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
destruct(YgII input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target value ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr(All _ _ Visit)Order PL Gap After O BA Low(YiX u e bs target eq_refl(Keys target Key)) (YcT u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep OriginHead InputGap(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu) (YcX u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Gz&Rz).
pose proof(Yhn h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(YgGq input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target value ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr Order PL Gap After O BA Low(YiX u e bs target eq_refl(Keys target Key)) (YcT u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu) (YcX u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Pz&next&Cz&GapZ&LocZ&First).
pose proof Rz as(_& (_&_&_&_&_&RMz&_) &_).
pose proof(YgTl z bs pl rows n bo arr tx log builder msg fence first target RMz(proj2(Yd1 x z bs tx(eq_sym Close)Ix))Position)as Kz.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YgIG x target args p ls rt(Ydb _ _ _ _(proj1 M)At)Tx Here En)as(-> &Ax).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Body.
split;[exact(Ycs z x bs pl rows n bo arr tx log builder msg fence first Close RMz)|].
apply(Yfc x c t bs tx msg fence first(Ya4 x c bs tx msg fence first eq_refl)).
exact(Ygll input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws next kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low(YiX z c bs target Close Kz) (YcT z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz) (YcX z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time).
Qed.
End Qbhs.
Module Qbht.
Import Qb9f QcY Qd1.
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
Import QbUv Qjo Qhc QbZl QbNN QzT Qb3 Qui Qbhc Qbhq Qbhs Qbhf QbOH QbUW QbUX QbUZ QbUu QbUa Qba0 QbUd QbVG QbaM QFj QbNw QbhE Qro Qh1 Qas QZ QT QxH Qck Qw5 Qan Qvx Qao QgY QaE QaU QzL QdH QQ Qa9 QtS Qac Qai QJ QbX Qeh Qab QY QN SiteTracker QG Qay Qby Qd3 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YgnW input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s L=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->Yr9 ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yfn h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache -> (w2n target+27<=w2n bs+80 \/ (w2n Yy<=w2n target/\ w2n target+20<=dimword 64)) ->w2n pl+64<=w2n ws ->Ych h ws bs ->Ylc pl bs msg cache ->Ygm h tx ->G h ->R h items ->Yb2 h bs tx ->w2n tx+72<=w2n address ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->Y2e h t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Ih Older Run Good Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(RM:=YkI bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
refine(YgIk h t ev(fun u=>Y2e h u bs pl rows n bo arr tx log builder msg fence first)r lower M Ev Fr _ _(fun _ _ RX=>RX)Run Good Time).
- intros x y Mx Op;exact(Ygn1 h x y kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Op).
- intros site f args x p ls rt v z In At Here Pre En Body Bound.
cbn[YXB List.map List.In]in In.
assert(Split:prefix_call f=true \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpD _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YCI At))Ev)as Ex.
destruct(YH6 h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(Ygn0 h x z kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Gl Dom Byte _ Pre).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(YuF ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+destruct(Ygn4 head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache x site args At Here)as(Gx&Rx).
destruct(proj2(YgIP head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&c&d&_& (fl&Car) &ML).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(YpD _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YCI At))Ev)as Ex.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yw2)as ->.
set(e:=set_locals ls(dec_clock x))in*.
intros _ X RX;specialize(Pre(RM x Gx)X RX).
exact(Ygln head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl c d prior kbuf address lo items v ltac:(lia)Mx Fr Ex(All site x At) (Yi2 x e fl ev c d eq_refl Car)ML Order PL Gap After O BA Low(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx) (YcX x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Body X(Ya4 x e bs tx msg fence first eq_refl X Pre)).
+destruct(YgnU input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound)as(Rx&Step).
intros _;exact(Yfc h x z bs tx msg fence first(Pre Rx)Step).
+assert(Ix:Yb2 x bs tx).
{ destruct(YNa h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yj x=Yj end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgIl head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache YpQ u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_&_&Iu).
apply(Yd1 end0 x bs tx Close).
exact(proj2(YgTn input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target YpQ read_args op ol ort value D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YBW pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_);lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
destruct(YgnV input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Body Bound Ix)as(Rx&Step).
intros _;exact(Yfc h x z bs tx msg fence first(Pre Rx)Step).
+pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(YS0 h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)as(-> &Addr&KeyArg).
set(y:=set_locals ls(dec_clock x))in*.
destruct(YgUL input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Ih Run Time At Here)as(Gx&R0&Ix&_).
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Site.
pose proof(YcX x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl R0)as Ry.
pose proof(YDb y bs pl rows n bo arr tx prior log kbuf kb address builder msg fence first lo items ltac:(lia)Ry)as Wy.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)as Gy.
pose proof(Yd1 x y bs tx eq_refl Ix)as Iy.
pose proof(YgnR input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr KeyArg Older Body Bound)as Post.
intro Rt;refine(Yfc h x z bs tx msg fence first(Pre(RM x Gx))_).
exact(Yfc x y z bs tx msg fence first(Ya4 x y bs tx msg fence first eq_refl) (Post Rt)).
Qed.
End Qbht.
Module Qbhu.
Import Qno QcY Qd1.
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
Import QjI QEg QLN QbZl QzC Qyu QbWk QzT Qb3 Qui Qbhc Qbhe Qbht QFj QDp Qro Qas QZ QT Qag QYJ Qe0 QSn Qayw Qayv Qan QaF Qao QaG Qzy QaE Qgo QaxN QdH QQ Qb9j Qac Qai Qaf Qc4 QJ QaV Qeh Qaj QY QaxM QN SiteTracker QG Qay Qby Qd3.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem YgnX input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->Yid s ev rec ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->Yd7 s bs pl rows n bo arr tx log builder msg fence first ->Yzm s ev msg bs ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n tx+72<=w2n address ->Ygm s tx ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->Y2e s t bs pl rows n bo arr tx log builder msg fence first/\YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec).
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks K Layout Fetch Run.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YIi input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGv;constructor]. }
destruct(YHX start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeu=Some(ValWord kb0)).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K in Key;injection Key as<-.
destruct Layout as(ws&cache&items&Work&PW&Placed&Location&Prefix&Sep&Rows).
destruct(YgTU s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Loc)as(cm&target&Ptr&Cell&Safe&Lookup).
pose proof(proj2(Ygr s bs tx target(proj2(proj2 Ix))Lookup))as Account.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof Top as Ceiling;change(w2n hp<=scratchStart)in Ceiling.
refine(Ygn3 85(or_introl eq_refl)main sys s t ev rec bs pl rows n bo arr tx log builder msg fence first(proj1(proj1 Live))Path Fetch Ms Fr Gap(YcS s ev rec(proj1 Live))_ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(YnM s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Yry s h ev rec Data Live)as Stack.
pose proof(YcT s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yeu=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact K).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Body))as End;rewrite Eval in End.
destruct Loc as(pm&addr&Ep&Ec&Position&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
unfold Yl in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
pose proof(Yka input ctxt s0 k sys _ h D Sys Body)as HeadNib.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Prev.
assert(HereG:Ybz h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 Prev)(conj(proj1(proj2 Prev))(fun _ _=>eq_refl))). }
assert(Hm:Ygm h tx)by(exact(proj2(YgV s h tx msg Eq)Marks)).
pose proof(YgnW input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target r D M Sys Body U P Sponge Nib HeadNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL GapK After O BA LowF(fun p u A=>Sk p u(Yaa _ _ _ _ A))Safe Ptr Cell(YiX s h bs target Eq Account)Ch Sep Position PW(YoP s h ws bs Eq Placed)Location Hm HereG(YcX s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(pose proof(proj1 Order);lia)After Eq Rows) (Yd1 s h bs tx Eq(proj2(proj2 Ix)))Older Eval Good End)as Carry.
intro Tables;exact(Yfc s h y bs tx msg fence first(Ya4 s h bs tx msg fence first Eq) (Carry Tables)).
Qed.
End Qbhu.
Module Qbhv.
Import Qno QzT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QbaN QbZl QzC QmI Q8s Qbbi Qbbn Qbhu QbbL QbaP QDp QbY3 Qas QZ QT Qaw QYJ Qan Qcl QaF Qaa QaG Qah QaE Qos QQ Qbd Qai QJ QN QG Qay Qd3.
Import Qbfu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YgnY input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in Yer s ->reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybd start pl ->w2n(YD bs)+64<=w2n log ->Yww s msg bs ->YgVo s bs pl rows n bo arr tx log buf address msg fence first ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yfj bs pl rows n bo arr tx log builder msg fence first t ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfj bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->Ye2 bs tx msg fence first s ->Ye2 bs tx msg fence first t.
Proof.
intros D start main builder Copy Root Site U P Time Sponge Nib KeyGap Loc(head&cell&dir&floor&packet&stop&G&O&BA&Low&Older)After Key Kpl PL Layout Post(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yac guestAst _ s0 D)as Base.
assert(Align:Yid s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold Yzr in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybt s ev 32)A). }
pose proof(proj1(proj2 Saved))as Marks.
pose proof(Yka input ctxt s0 k sys _ s D Root Site)as HandlerOrigin.
assert(LocalG:Ybz s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s).
{ exact(conj(proj1 G)(conj(proj1(proj2 G))(fun _ _=>eq_refl))). }
destruct(YgnX input ctxt s0 k lower sys s s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec aa ak kb D M Base Root Site Time U P Sponge Nib HandlerOrigin Kpl PL Fr Gap Align L(proj1 Ix) (Loc ev Ev)LocalG KeyGap After O BA Low Older Marks Key Layout Fetch Call)as(Pres&Et&Ct).
pose proof(YgUP input ctxt s0 k lower sys s s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec aa ak kb D M Base Root Site Time U P Sponge Nib HandlerOrigin Kpl PL Fr Gap Align L(proj1 Ix) (Loc ev Ev)LocalG KeyGap After O BA Low Older Marks Key Layout Fetch Call)as Records.
destruct Post as(_& (et&rt&atab&ktab&_&_&_&Stt&Tables&_&Links) &_).
pose proof Stt as(Epost&Cpost&_).
unfold YF in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
rewrite Ct in Cpost;injection Cpost as Eq;subst rt.
destruct Layout as(ws&cache&items&Work&PW&Placed&Location&Prefix&Sep&Rows).
destruct(YgTU s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (Loc ev Ev))as(cm&target&Ptr&Cell&Slot&Lookup).
destruct(Loc ev Ev)as(pm&addr&Ep&Ec&Position&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall a,w2n rec<=w2n a ->a<>(rec+n2w 32)%w -> (forall i,i<=192 ->i<>112 ->i<>168 ->i<>176 ->a<>(ev+n2w i)%w) ->memory t a=memory s a).
{ intros a H Diff Ne.
refine(proj2(YgUN input ctxt s0 k lower sys s s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec aa ak kb cm target items ws cache a D M Base Root Site Time U P Sponge Nib HandlerOrigin Kpl PL KeyGap After O BA Low Marks(proj2(proj2(proj1 Ix)))Fr Gap Align L Key Slot Ptr Cell Position Work PW Placed Location Prefix Sep Rows LocalG Fetch Call _ ltac:(lia)H(conj _ Diff)));intros i I;apply Ne;cbn in I;lia. }
refine(Yghf s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))N(proj1(proj2(proj1(proj2 X))))Stt _(Pres Tables)_ _ _(proj2 Records)Saved).
- intros a(Obs&Diff).
assert(Bound:w2n rec<=w2n a/\(w2n a<w2n ev \/w2n ev+280<=w2n a)).
{ destruct Obs as[(i&I& ->)|Hi];[rewrite Yo by(pose proof(w2n_lt ev);lia)|];lia. }
apply Keep;[lia|exact Diff|].
intros i I _ _ _ Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;lia.
- intros i I;destruct I as[<-|I];[exact(proj1 Records)|].
refine(YXu s t ev msg(proj2(proj2 L))Links _ i ltac:(cbn in I;lia)).
intros j H;unfold Yl;apply Keep.
+rewrite Off by lia;lia.
+intro Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;rewrite Yo in Q by(pose proof(w2n_lt ev);lia);lia.
+intros m Im _ A Bm Q;apply(f_equal w2n)in Q;rewrite !Off in Q by lia;lia.
- intros i Choice;unfold Yl;apply Keep.
+rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
+intro Q;apply(f_equal w2n)in Q;rewrite !Yo in Q by(pose proof(w2n_lt ev);lia);lia.
+intros m Im _ _ _ Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;rewrite Yo in Q by(pose proof(w2n_lt ev);lia);lia.
- unfold Yl;apply Keep.
+rewrite Off by lia;lia.
+intro Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;rewrite Yo in Q by(pose proof(w2n_lt ev);lia);lia.
+intros m Im A _ Bm Q;apply(f_equal w2n)in Q;rewrite !Off in Q by lia;lia.
Qed.
End Qbhv.
Module Qbhw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qbhg Qbhj Qbhl QzC QmI QbhI Qbfu Qbhv Q8s QbbL QDp Qas QZ QT Qaw QYJ Qan Qcl QaF Qaa QaG Qah QaE Qos QQ Qbd Qai QJ QN QG Qay Qd3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YgnZ input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in Yer s ->reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybd start pl ->w2n(YD bs)+64<=w2n log -> (forall ev,YF s ev ->Ygn6 s ev bs tx msg fence first) ->YgVo s bs pl rows n bo arr tx log buf address msg fence first ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yfj bs pl rows n bo arr tx log builder msg fence first t ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfj bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->Ye2 bs tx msg fence first s ->Ye2 bs tx msg fence first t.
Proof.
intros D start main builder Copy Root Site U P Time Sponge Nib KeyGap Loc(head&cell&dir&floor&packet&stop&G&O&BA&Low&Older)After Key Kpl PL Layout Post(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yac guestAst _ s0 D)as Base.
assert(Align:Yid s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold Yzr in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybt s ev 32)A). }
pose proof(proj1(proj2 Saved))as Marks.
destruct(Ygn7 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec aa ak kb D M Base Root Site Time U P Sponge Nib Kpl PL Fr Gap Align L(proj1 Ix) (Loc ev Ev)G KeyGap After O BA Low Older Marks Key Layout Fetch Call)as(Pres&Et&Ct).
pose proof(YgnD input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec aa ak kb D M Base Root Site Time U P Sponge Nib Kpl PL Fr Gap Align L(proj1 Ix) (Loc ev Ev)G KeyGap After O BA Low Older Marks Key Layout Fetch Call)as Records.
destruct Post as(_& (et&rt&atab&ktab&_&_&_&Stt&Tables&_&Links) &_).
pose proof Stt as(Epost&Cpost&_).
unfold YF in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
rewrite Ct in Cpost;injection Cpost as Eq;subst rt.
destruct Layout as(ws&cache&items&Work&PW&Placed&Location&Prefix&Sep&Rows).
destruct(YFV s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Saved ev Ev))as(cm&target&Ptr&Cell&Slot&Lookup).
destruct(Loc ev Ev)as(pm&addr&Ep&Ec&Position&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall a,w2n rec<=w2n a ->a<>(rec+n2w 32)%w -> (forall i,i<=192 ->i<>112 ->i<>168 ->i<>176 ->a<>(ev+n2w i)%w) ->memory t a=memory s a).
{ intros a H Diff Ne.
refine(proj2(YgnL input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec aa ak kb cm target items ws cache a D M Base Root Site Time U P Sponge Nib Kpl PL KeyGap After O BA Low Marks(proj2(proj2(proj1 Ix)))Fr Gap Align L Key Slot Ptr Cell Position Work PW Placed Location Prefix Sep Rows G Fetch Call _ ltac:(lia)H(conj _ Diff)));intros i I;apply Ne;cbn in I;lia. }
refine(Yghf s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))N(proj1(proj2(proj1(proj2 X))))Stt _(Pres Tables)_ _ _(proj2 Records)Saved).
- intros a(Obs&Diff).
assert(Bound:w2n rec<=w2n a/\(w2n a<w2n ev \/w2n ev+280<=w2n a)).
{ destruct Obs as[(i&I& ->)|Hi];[rewrite Yo by(pose proof(w2n_lt ev);lia)|];lia. }
apply Keep;[lia|exact Diff|].
intros i I _ _ _ Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;lia.
- intros i I;destruct I as[<-|I];[exact(proj1 Records)|].
refine(YXu s t ev msg(proj2(proj2 L))Links _ i ltac:(cbn in I;lia)).
intros j H;unfold Yl;apply Keep.
+rewrite Off by lia;lia.
+intro Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;rewrite Yo in Q by(pose proof(w2n_lt ev);lia);lia.
+intros m Im _ A Bm Q;apply(f_equal w2n)in Q;rewrite !Off in Q by lia;lia.
- intros i Choice;unfold Yl;apply Keep.
+rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
+intro Q;apply(f_equal w2n)in Q;rewrite !Yo in Q by(pose proof(w2n_lt ev);lia);lia.
+intros m Im _ _ _ Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;rewrite Yo in Q by(pose proof(w2n_lt ev);lia);lia.
- unfold Yl;apply Keep.
+rewrite Off by lia;lia.
+intro Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;rewrite Yo in Q by(pose proof(w2n_lt ev);lia);lia.
+intros m Im A _ Bm Q;apply(f_equal w2n)in Q;rewrite !Off in Q by lia;lia.
Qed.
Theorem Ygna input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in Yer s ->reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybd start pl ->w2n(YD bs)+64<=w2n log ->YgVo s bs pl rows n bo arr tx log buf address msg fence first ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yfj bs pl rows n bo arr tx log builder msg fence first t ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfj bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->Ye2 bs tx msg fence first s ->Ye2 bs tx msg fence first t.
Proof.
intros D start main builder Copy Root Site U P Time Sponge Nib KeyGap Context After Key Kpl PL Layout Post Sep Joint Fetch Call Saved.
pose proof Joint as(_& (ev&rec&aa&ak&_&_&_& (Ev&_) &_) &_).
destruct(proj1 Saved ev Ev)as(pm&addr&Ptr&Cell& [K|K] &Place).
- refine(YgnY input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb D Copy Root Site U P Time Sponge Nib KeyGap _ Context After Key Kpl PL Layout Post Sep Joint Fetch Call Saved).
intros e E;unfold YF in E,Ev;rewrite Ev in E;injection E as<-.
exists pm,addr;auto.
- refine(YgnZ input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb D Copy Root Site U P Time Sponge Nib KeyGap _ Context After Key Kpl PL Layout Post Sep Joint Fetch Call Saved).
intros e E;unfold YF in E,Ev;rewrite Ev in E;injection E as<-.
exists pm,addr;auto.
Qed.
End Qbhw.
Module Qbhx.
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
Import Qxx QbYM QbYL QbcE QajF QT QU QbI0 Qan Qah Qgo QSQ QtD QQ QbM Qac Qai QJ Qeh QnN QY QaK QQ8 QN QG Qay QaT Q3Y.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem Ygnb input ctxt s0 k s t rv key lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_get_account_optional in reached QG.entry_call start main s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock t ->w2n YG<=w2n bs ->w2n bs<=w2n(YD bs) ->Yd7 s bs pl rows n bo arr tx log builder msg fence first ->Yfr s tx 8 20 key ->Yfr s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return rv),t) ->Yd7 t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys U P Time Floor Low(R&C&Idx)Tk Bk Addr Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
set(buf:=YD bs).
refine(YgYg bs pl rows n bo arr tx log builder msg fence first main s Ms(fun x=>Ygb x tx buf/\Yb2 x bs tx)_ _ _ _ s t key rv(reached_root _ _)R Tk Bk Addr Run(conj C Idx)).
- intros x y _ E(A&B);exact(conj(YjJ x y _ _ E A)(Yd1 x y _ _ E B)).
- intros x y a Rm _ Mx Q A Mark(Cache&_&Bl).
pose proof(Y42 x y bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" a Rm Cache(or_introl eq_refl)eq_refl Mx A Mark)as Cy.
pose proof(Y9h x y bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" a Rm Bl(or_introl eq_refl)Mx A Mark)as By.
destruct(Yg7c x y bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" 20 a(or_introl eq_refl)ltac:(cbn;lia)Mx Rm Q A Mark)as(_&hp&r&H&Slot&Row&Size&_).
split;[exact Cy|split;[exists hp,r;auto|exact By]].
- intros x y a v Rm _ Mx Q A Mark(Cache&Ac&_).
pose proof(Ydbf x y bs pl rows n bo arr tx log builder msg fence first v Rm Ac Mx Mark)as Ay.
pose proof(Yda0 x y bs pl rows n bo arr tx log builder msg fence first buf v Rm Cache Mx Mark)as Cy.
destruct(Yg7d x y bs pl rows n bo arr tx log builder msg fence first a v Mx Rm Q A Mark)as(_&hp&r&H&Slot&Row&Size&_).
split;[exact Cy|split;[exact Ay|exists hp,r;auto]].
- intros x y v Hit Rx Read(Cache&Index).
pose proof(Ya8 _ _ _ _ _ _ _ _ Hit Run Read)as End.
exact(Yfej input ctxt s0 k x y lower bs pl rows n bo arr tx log builder msg fence first buf v D(QY.reached_trans _ _ _ _ _ _ Sys Hit)U P Rx Index Cache Low Floor Read ltac:(lia)).
Qed.
Theorem Ygnc input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Yfr s tx 8 20 key ->Yfr s bs 72 20 key ->Ya s(strlit "addr")key ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YHz bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(Q:=YHz bs pl rows n bo arr tx log builder msg fence first).
pose proof(@Y4y HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first)as Join.
refine(proj2(YgYg bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_get_account_optional)s Ms(Q s)_ _ _ _ s t key ret(reached_root _ _)RM Kp Kb Ka Run(YgQ7 bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl))).
- intros x y R E I;exact(Join s x y I(YgQ7 bs pl rows n bo arr tx log builder msg fence first x y R E)).
- intros x y addr R T Mx _ A Mark I.
exact(Join s x y I(conj T(YgQ5 x y bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" addr R T(or_introl eq_refl) (or_introl eq_refl)Mx A Mark))).
- intros x y addr v R T Mx _ _ Mark I.
exact(Join s x y I(conj T(YgQ6 x y bs pl rows n bo arr tx log builder msg fence first v R T Mx Mark))).
- intros x y rv AtW Rm Read I.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya8 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yyh input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
pose proof(YgQ8 bs pl rows n bo arr tx log builder msg fence first x y hp Rm(YXr input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep)as Change.
exact(conj(proj1 Change)(Join s x y I Change)).
Qed.
End Qbhx.
Module Qbhy.
Import SourceSemantics Parameters.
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
Import QjI Qxx QLN QgL QFl Qb3 Qbhx Q0n QT QU Qan Q7s QtD QbM Qa9 Qai QJ QajH Qeh QgT QY Qbi QaK QN QG Qay Qae Qbs.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem Ygnd input ctxt s0 k s t ret target lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock t ->w2n YG<=w2n bs ->let buf:=YD bs in Yam s bs pl rows n bo arr tx log builder msg fence first ->Ygb s tx buf ->Yb2 s bs tx ->Yal bs tx ->Ya s(strlit "addr")target ->Ycj s bs tx msg fence first target ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->Yam t bs pl rows n bo arr tx log builder msg fence first/\Ygb t tx buf/\Yb2 t bs tx/\ Ycb s t bs tx msg fence first/\YfW s t tx msg.
Proof.
intros D start At U P Time Sponge buf Tables C Idx Order Addr Mode Run.
set(R:=fun u:state 64 HostMemory.HostMemory=>Yam u bs pl rows n bo arr tx log builder msg fence first/\Ygb u tx buf/\Yb2 u bs tx/\ Ycb s u bs tx msg fence first/\YfW s u tx msg).
change(R t).
refine(YNW input ctxt s0 k(Yh guestFn_get_account)s s t ret R D At(reached_root _ _) (conj Tables(conj C(conj Idx(conj(fun _ V=>V)(YgV s s tx msg eq_refl)))))_ _ _ _ Run).
- intros u v E(Ru&Cu&Iu&Own&Rec).
exact(conj(Ycs u v _ _ _ _ _ _ _ _ _ _ _ _ E Ru) (conj(YjJ u v _ _ E Cu)(conj(Yd1 u v _ _ E Iu) (conj(fun X H=>Ya4 u v bs tx msg fence first E X(Own X H)) (Yho s u v tx msg Rec(YgV u v tx msg E)))))).
- intros u(Ru&_&_).
pose proof Ru as(hp&old&fresh&warm&H&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
exists hp;split;[exact H|split;[exact Al|split;[lia|exact Lim]]].
- intros u v hp next(Ru&Cu&Iu&Own&Rec)HF.
pose proof Ru as(h0&old&fresh&warm&H0&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
pose proof(table_heap_before _ _ _ _ HF)as Hb.
unfold Yn in H0,Hb;rewrite Hb in H0;injection H0 as<-.
split;[exact(YJu u v _ _ _ _ _ _ _ _ _ _ _ _ hp next Ru HF)|split].
+exact(Yda4 u v hp next tx buf Cu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))ltac:(lia) (table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(table_older_words _ _ _ _ HF)).
+split;[exact(Ydbi u v bs pl rows n bo arr tx log builder msg fence first hp next Ru Iu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF)) (table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(fun a _ Ha=>table_older_words _ _ _ _ HF a Ha))|].
split;[intros X H;exact(proj1(Yxh u v bs tx msg fence first hp next HF X(Own X H)))|].
exact(Yho s u v tx msg Rec(YgMt u v bs pl rows n bo arr tx log builder msg fence first hp Ru(YJu u v _ _ _ _ _ _ _ _ _ _ _ _ hp next Ru HF)Hb(table_memory_domain _ _ _ _ HF) (table_byte_order _ _ _ _ HF)(fun a _ Ha=>table_older_words _ _ _ _ HF a Ha))).
- intros en last v Reach Eq AddrP(Re&Ce&Ie&Own&Rec)OptRun.
pose proof(Ya8 _ _ _ _ _ _ _ _ Reach Run OptRun)as Ck.
pose proof(QY.reached_trans _ _ _ _ _ _ At Reach)as Site.
destruct(YlY en bs tx msg fence first target(Yci s en _ _ _ _ _ _ Own Mode)Ie)as(Tx&Bl).
destruct(Ygnb input ctxt s0 k en last v target lower bs pl rows n bo arr tx log builder msg fence first D Site U P ltac:(lia)Sponge ltac:(unfold Yal in Order;lia) (conj Re(conj Ce Ie))Tx Bl(AddrP target Addr)OptRun)as(Rl&Cl&Il).
refine(conj Rl(conj Cl(conj Il(conj _ _)))).
+intros X H;exact(YgYn input ctxt s0 k en last v lower bs pl rows n bo arr tx log builder msg fence first D Site U P OptRun ltac:(lia)Sponge target Tx Bl(AddrP target Addr)Re X(Own X H)).
+exact(Yho s en last tx msg Rec(proj2(Ygnc input ctxt s0 k en last v lower bs pl rows n bo arr tx log builder msg fence first D Site U P OptRun ltac:(lia)Sponge target Tx Bl(AddrP target Addr)Re))).
Qed.
End Qbhy.
Module Qbhz.
Import Parameters.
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
Import QjI QbYM QLN QgL Qbhy QbYT QFG QdA QbZI Qb3 Qh1 Qcj QT QU Qan Qgo QQ Qa9 Qai Qaq QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Lemma Ygne input ctxt initial k(x z:S)key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot site x ->YN site(strlit "get_account")[Var Local(strlit "originator")] ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped x ->Yd7 x bs pl rows n bo arr tx log builder msg fence first ->Ya x(strlit "originator")key ->Yct bs tx msg fence first x key ->w2n YG<=w2n bs ->Yal bs tx ->QJ.entry_call x(strlit "get_account")[Var Local(strlit "originator")]body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ycb x z bs tx msg fence first/\ Yd7 z bs pl rows n bo arr tx log builder msg fence first/\YgH z/\YfW x z tx msg.
Proof.
intros D boot Visit Here U P M I Orig Key Floor Order En Call Time.
pose proof(YeX _ _ _ _ _ _ _ _ _ Visit Here En)as Into.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Orig;rewrite Orig in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
pose proof(Yi1 x c bs pl rows n bo arr tx log builder msg fence first I eq_refl eq_refl eq_refl)as Ic.
destruct Key as[Key|Created].
2:{ destruct(Ygnd input ctxt initial k c z v key lower bs pl rows n bo arr tx log builder msg fence first D Into U P Time Floor(proj1 Ic)(proj1(proj2 Ic))(proj2(proj2 Ic))Order eq_refl(Yci x c bs tx msg fence first key(Ya4 x c bs tx msg fence first eq_refl)Created)Call)as(Post&Cache&Ix&Pass&Records).
split;[exact(Yfc x c z bs tx msg fence first(Ya4 x c bs tx msg fence first eq_refl)Pass)|].
split;[exact(conj Post(conj Cache Ix))|split;[|exact(Yho x c z tx msg(YgV x c tx msg eq_refl)Records)]].
destruct Post as(hp&_&_&_&Hp&Al&Lim&BT&TF&FM&MF&FH&_).
exists hp;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|auto]].
}
assert(Mode:Yem c bs tx key).
{ destruct Key as[Low|Hi];[exact(YpS c bs pl rows n bo arr tx log builder msg fence first key Ic Low)|now left]. }
destruct Ic as(R&Cache&Ix).
destruct(Ygr c bs tx key Ix Mode)as(Tx0&Bl0).
split.
{ intros owns X;exact(proj1(YgSp input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first D Into U P Call Time Floor key Tx0 Bl0 eq_refl R owns(Ya4 x c bs tx msg fence first eq_refl owns X))). }
split;[exact(Y5D input ctxt initial k c z v key lower bs pl rows n bo arr tx log builder msg fence first D Into U P Time Floor R Cache Ix Order eq_refl Mode Call)|].
destruct(Ygr c bs tx key Ix Mode)as(Tx&Bl).
destruct(YgQC input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first D Into U P Call Time Floor key Tx Bl eq_refl R)as(Post&Records).
split;[|exact(Yho x c z tx msg(YgV x c tx msg eq_refl)Records)].
destruct Post as(hp&_&_&_&Hp&Al&Lim&BT&TF&FM&MF&FH&_).
exists hp;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|auto]].
Qed.
End Qbhz.
Module Qbi0.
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
Import Qbc Qjc Q71 QLN QQv QAV QbYx Qbhz QzY QbYy QNq QdA Qanm Qb3 QbUt Qey Qcj QT Qag QU Qsw Qck QCF Qb1J Qan Qao QaG Qgo QdP QzL QQ Qa9 Qbz Qac Qai Qkm QSi Qaq QJ Qab QjN QY QN SiteTracker QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Example second_checked:contextual_prefix_check(fun _=>false)YgS1 YgS2 YgS0=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ygnf(x y:S)bs tx msg fence first key:YlS x y ->Yct bs tx msg fence first x key ->Yct bs tx msg fence first y key.
Proof.
intros Operand.
apply(Ymo bs tx msg fence first x y key).
apply(YXk x x y bs tx msg fence first Operand).
intros owns R;exists owns;auto.
Qed.
Lemma Ygng(y x:S)ev bs tx msg fence first key site args:mapped y ->YH ev ->YF y ev ->Yct bs tx msg fence first y key ->Ya y(strlit "originator")key ->lreach YgS0 y site x ->YN site(strlit "get_account")args ->Yct bs tx msg fence first x key.
Proof.
intros M Fr Ev I Orig At Here.
set(P:=fun u:S=>Yct bs tx msg fence first u key).
assert(Move:forall s t:S,Yj t=Yj s ->P s ->P t).
{ intros s t E Is;exact(YgL s t bs tx msg fence first key(Ya4 s t bs tx msg fence first E)Is). }
assert(K:keeps_key(strlit "ev")Ynj YgS0=true)by(vm_compute;reflexivity).
assert(Calls:YlE YgS0 y P YgS2).
{ intros q u f argv p ls rt Hit H Name En z v Run Pre.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Hit))as Mu.
apply(Move z(Yj z)eq_refl).
refine(Ygnf u z bs tx msg fence first key _(Move(Yj u)u eq_refl Pre)).
apply orb_true_iff in Name as[Read|Gas].
- destruct En as(vs&_&Lk&_);rewrite(proj1 Mu)in Lk.
pose proof(Yb3 8 f Read vs p ls rt Lk(set_locals ls(dec_clock u))z _(proj1 Mu)Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory z=memory u).
- pose proof(eq_trans(proj2(YpD _ _(proj1 active_writer_table)_ _ _ _(proj1 M)K Hit))Ev)as Eu.
exact(Y0K u z ev f argv p ls rt _ Mu Fr Eu Gas En Run Logic.I). }
destruct(YtP YgS1(strlit "get_account")YgS0 YgS3 y x site args eq_refl At Here)as(mid&Prefix&Rest).
pose proof(Ydre _ y P(fun _=>false)YgS1 YgS2 _ _ _ _(proj1 M)ltac:(intros p Bad;discriminate)Calls Prefix second_checked(lr0 _ _) (Move y(Yj y)eq_refl I))as Ready.
assert(Keep:Ya x(strlit "originator")key).
{ unfold Ya;rewrite(Yjq(strlit "originator")YgS0 y site x ltac:(vm_compute;reflexivity)At);exact Orig. }
unfold YgS3 in Rest.
apply YeE in Rest;destruct Rest as[[->_]|[Branch|(z&_&Later)]].
- contradiction.
- destruct(QSi.call_leaf _ _ _ _ _ _ Branch Logic.I)as(-> & ->).
exact(Move(Yj mid)mid eq_refl Ready).
- exfalso;refine(YkU _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity.
Qed.
Theorem Ygnh input ctxt initial k(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot opcode h ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped h ->Yj h=Yj o ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YcC bs tx msg fence first o ev ->w2n YG<=w2n bs ->Yal bs tx ->lreach opcode h site x ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->exists key,Yct bs tx msg fence first x key/\ Yd7 x bs pl rows n bo arr tx log builder msg fence first/\ Ya x(strlit "originator")key/\args=[Var Local(strlit "originator")].
Proof.
intros D boot Visit U P M Eq B Loc Floor Order At Here En Call Time.
assert(Tx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Call)as T;change(clock z<=clock x-1)in T;lia. }
destruct(Ygi4 input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ lower D Visit U P M Eq B Loc Floor Order At Here(or_introl eq_refl)Tx)as(y&key&My&I&Addr&Orig&Key&Path&Next).
exists key;assert(Ready:Yct bs tx msg fence first x key/\Yd7 x bs pl rows n bo arr tx log builder msg fence first/\ Ya x(strlit "originator")key/\args=[Var Local(strlit "originator")]).
{ unfold Y5z in Next,Path.
apply Ygc in Next;destruct Next as[[-> ->]|(p&l0&ret&val&u&E&Run&Sh&Shape&Later)].
- exact(conj Key(conj I(conj Orig(eq_sym(proj2 Here))))).
- set(w:=set_var(strlit "oa")val(set_locals(locals y)u))in*.
assert(Rw:reached opcode h YgS0 w).
{ exact(reached_child _ _ _ _ _ _ Path(Ytz _ _ _ _(l_cont _ _ _ _ _ _ _ _ _ _ _ E Run Sh Shape))). }
assert(Tu:lower<=clock u)by(exact(N.le_trans _ _ _ Tx(Y6r _ _ _ _(Yaa _ _ _ _ Later)))).
destruct(Ygne input ctxt initial k y u key lower bs pl rows n bo arr tx log builder msg fence first _ p l0 ret val D(reached_trans _ _ _ _ _ _ Visit Path) (conj eq_refl eq_refl)U P My I Orig Key Floor Order E Run Tu)as(Pass&Iu&_).
destruct(YaL _ _ _(proj1 B))as((Fr&_) &_).
assert(Ev:YF w ev).
{ unfold YF;rewrite(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yv8 Rw)).
exact(proj1(proj1(proj1(proj2(proj2 B))))). }
split.
{ exact(Ygng w x ev bs tx msg fence first key site args(path_mapped _ _ _ _ M Rw)Fr Ev(YgL y w bs tx msg fence first key(Yfc y u w bs tx msg fence first Pass(Ya4 u w bs tx msg fence first eq_refl))Key) (YfeH y u(strlit "oa")(strlit "originator")val _ ltac:(discriminate)Orig)Later Here). }
exact(YgS5 w x ev bs pl rows n bo arr tx log builder msg fence first key site args(path_mapped _ _ _ _ M Rw)Fr Ev(Yi1 u w _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl) (YfeH y u(strlit "oa")(strlit "originator")val _ ltac:(discriminate)Orig)Later Here). }
exact Ready.
Qed.
Theorem Ygni input ctxt initial k(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot opcode h ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped h ->Yj h=Yj o ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YcC bs tx msg fence first o ev ->w2n YG<=w2n bs ->Yal bs tx ->lreach opcode h site x ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ycb x z bs tx msg fence first/\ Yd7 z bs pl rows n bo arr tx log builder msg fence first/\YgH z/\YfW x z tx msg.
Proof.
intros D boot Visit U P M Eq B Loc Floor Order At Here En Call Time.
assert(Where:reached QG.entry_call boot site x)by(exact(reached_trans _ _ _ _ _ _ Visit(Yaa _ _ _ _ At))).
destruct(Ygnh input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z D Visit U P M Eq B Loc Floor Order At Here En Call Time)as(key&Key&Ix&Ax& ->).
exact(Ygne input ctxt initial k x z key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v D Where Here U P(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))Ix Ax Key Floor Order En Call Time).
Qed.
End Qbi0.
Module Qbi1.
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
Import Qbc QQv QbYx Qbhz QzY Qbi0 QbYy QbYz QNq QdA Qanm Qb3 QbUt Qh1 Qey QT Qag QU Qsw Qck QCF Qan Qao Qb9 QaG Qgo QdP QzL QQ QbM Qa9 Qac Qai QSi Qaq QJ Qab Qaj QjN QY QN SiteTracker QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Definition Ygnj:=Eval vm_compute in match first_mark_before_call move_mark(strlit "move_ether")Y5z with Some p=>p|None=>Skip end.
Local Example getter_move_checked:contextual_prefix_check(fun _=>false)move_mark YgSA Y5z=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ygnk input ctxt initial k lower main start(h x:S)ev bs pl rows n bo arr tx log builder msg fence first site args key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->reached main start Y5z h ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,start))) ->w2n YG<=w2n bs ->Yal bs tx ->Ya h(strlit "originator")key ->mapped h ->YF h ev ->YH ev ->Yd7 h bs pl rows n bo arr tx log builder msg fence first ->Yct bs tx msg fence first h key ->lreach Y5z h site x ->YN site(strlit "move_ether")args ->Yct bs tx msg fence first x key.
Proof.
intros D boot Sys Hit U P Time Floor Order Orig M Ev Fr Ih Key At Here.
set(R:=fun u:S=>Yd7 u bs pl rows n bo arr tx log builder msg fence first/\Yct bs tx msg fence first u key).
assert(Move:forall s t:S,Yj t=Yj s ->R s ->R t).
{ intros s t E(Ix&K);exact(conj(Yi1 s t _ _ _ _ _ _ _ _ _ _ _ _ Ix(f_equal(@Yx _)E)(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)) (YgL s t bs tx msg fence first key(Ya4 s t bs tx msg fence first E)K)). }
assert(Ek:keeps_key(strlit "ev")Ynj Y5z=true)by(vm_compute;reflexivity).
assert(Calls:YlE Y5z h R YgSA).
{ intros q u f argv p ls rt Path H Name En z v Run Pre.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Path))as Mu.
pose proof(eq_trans(proj2(YpD _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Ek Path))Ev)as Eu.
apply(Move z(Yj z)eq_refl).
pose proof(Move(Yj u)u eq_refl Pre)as Pu.
apply orb_true_iff in Name as[Other|W].
2:{ apply Ym0 in W.
assert(Get:f=strlit "get_account").
{ destruct W as[<-|[<-|[<-|[]]]];[exfalso|exfalso|reflexivity];refine(YkU _ _ _ _ _ _ _ Path H);vm_compute;reflexivity. }
subst f.
assert(Args:argv=[Var Local(strlit "originator")]).
{ pose proof(Yf2 _ _ _ _ _ _ Path H)as Arg;destruct Arg as[<-|[<-|[]]];reflexivity. }
subst argv.
assert(Au:Ya u(strlit "originator")key).
{ unfold Ya;rewrite(Yjq(strlit "originator")Y5z h q u ltac:(vm_compute;reflexivity)Path);exact Orig. }
pose proof(reached_trans _ _ _ _ _ _ Hit(Yaa _ _ _ _ Path))as Visit.
pose proof(YeX _ _ _ _ _ _ _ _ _ Visit H En)as Into.
assert(Bound:lower<=clock z).
{ destruct(evaluate(main,start))as[r last]eqn:E.
exact(N.le_trans _ _ _ Time(Ya8 _ _ _ _ _ _ _ _ Into E Run)). }
destruct(Ygne input ctxt initial k u z key lower bs pl rows n bo arr tx log builder msg fence first q p ls rt v D(reached_trans _ _ _ _ _ _ Sys Visit)H U P Mu(proj1 Pu)Au(proj2 Pu)Floor Order En Run Bound)as(Pass&Iz&_).
exact(conj Iz(YgL u z bs tx msg fence first key Pass(proj2 Pu))). }
enough(O:YlS u z)by(exact(conj(YgS4 u z bs pl rows n bo arr tx log builder msg fence first O(proj1 Pu)) (Ygnf u z bs tx msg fence first key O(proj2 Pu)))).
apply orb_true_iff in Other as[Std|Mask].
2:{ apply bool_decide_spec in Mask;subst f.
exact(YVa u ev(strlit "to_address_masked")argv 0 p ls rt _ z eq_refl Mu Fr Eu En Run Logic.I). }
apply orb_true_iff in Std as[Read|Gas].
- destruct En as(vs&_&Lk&_);rewrite(proj1 Mu)in Lk.
pose proof(Yb3 8 f Read vs p ls rt Lk(set_locals ls(dec_clock u))z _(proj1 Mu)Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(conj(f_equal snd Eq)(conj Dom(conj B _)));intros;now rewrite(f_equal fst Eq:memory z=memory u).
- exact(Y0K u z ev f argv p ls rt _ Mu Fr Eu Gas En Run Logic.I). }
destruct(YtP move_mark(strlit "move_ether")Y5z Ygnj h x site args eq_refl At Here)as(mid&Prefix&Rest).
pose proof(Ydre _ h R(fun _=>false)move_mark YgSA _ _ _ _(proj1 M)ltac:(intros p Bad;discriminate)Calls Prefix getter_move_checked(lr0 _ _) (Move h(Yj h)eq_refl(conj Ih Key)))as Ready.
unfold Ygnj in Rest.
apply YeE in Rest;destruct Rest as[[->_]|[Branch|(z&_&Later)]].
- contradiction.
- destruct(QSi.call_leaf _ _ _ _ _ _ Branch Logic.I)as(-> & ->).
exact(proj2(Move(Yj mid)mid eq_refl Ready)).
- exfalso;refine(YkU _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity.
Qed.
End Qbi1.
Module QFW.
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
Import Qjc Q0e QgL QSS QAV QbYx QbYR QzY Qbi0 QbZ7 QbZ8 QbYz Qbi1 QdA Qb3 Qh1 Qey QT Qag QU Qck Qan Qaa QaG Qm2 QQ QbM Qa9 Qbz Qac Qai Qaq QJ Qab QY QN Qdf SiteTracker QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Lemma Ygnl input ctxt initial k(x z:S)key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot site x ->YN site(strlit "get_account")[Var Local(strlit "originator")] ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped x ->Ybu x bs pl rows n bo arr tx log builder msg fence first ->Ya x(strlit "originator")key ->Yct bs tx msg fence first x key ->w2n YG<=w2n bs ->QJ.entry_call x(strlit "get_account")[Var Local(strlit "originator")]body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ybu z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D boot Visit Here U P M I Orig Key Floor En Call Time.
destruct Key as[Sep|Key].
{ exact(YgSU input ctxt initial k x z key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v D Visit Here U P M I Orig Sep Floor En Call Time). }
pose proof(YeX _ _ _ _ _ _ _ _ _ Visit Here En)as Into.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Orig;rewrite Orig in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
exact(proj1(Y1f input ctxt initial k c z key lower bs pl rows n bo arr tx log builder msg fence first v D Into U P(Yef x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl I)eq_refl(Yci x c bs tx msg fence first key(Ya4 x c bs tx msg fence first eq_refl)Key)Floor Call Time)).
Qed.
Theorem Ygnm input ctxt initial k main start(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->reached main start opcode h ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped h ->Yj h=Yj o ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YcC bs tx msg fence first o ev ->w2n YG<=w2n bs ->Yal bs tx ->lower<=clock(snd(evaluate(main,start))) ->Ybu h bs pl rows n bo arr tx log builder msg fence first ->lreach opcode h site x ->YN site(strlit "move_ether")args ->Ybu x bs pl rows n bo arr tx log builder msg fence first/\ exists key,Ya x(strlit "originator")key/\Yct bs tx msg fence first x key/\ Ya x(strlit "beneficiary")(ev+n2w 240)%w/\YcG bs(ev+n2w 240)%w/\ args=[Var Local(strlit "originator");Var Local(strlit "beneficiary");Var Local(strlit "bal")].
Proof.
intros D boot Sys Hit U P M Eq B Loc Floor Order Time Init At Here.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Visit.
destruct(YaL _ _ _(proj1 B))as((Fr&_) &_).
assert(Sep:YcG bs(ev+n2w 240)%w).
{ destruct Fr as(Pf&Rf&_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Early:forall q u,lreach opcode h q u ->lower<=clock u).
{ intros q u Trail.
pose proof(reached_trans _ _ _ _ _ _ Hit(Yaa _ _ _ _ Trail))as T.
destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(q,u))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Ya8 _ _ _ _ _ _ _ _ T R E)(evaluate_clock _ _ _ _ E))). }
split.
2:{ destruct(Ygi4 input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ lower D Visit U P M Eq B Loc Floor Order At Here(or_intror(or_introl eq_refl)) (Early _ _ At))as(y&key&My&Iy&Addr&Orig&Ky&Path&Next).
assert(Ey:YF y ev).
{ unfold YF;rewrite(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yv8 Path)).
exact(proj1(proj1(proj1(proj2(proj2 B))))). }
pose proof(Ygnk input ctxt initial k lower main start y x ev bs pl rows n bo arr tx log builder msg fence first site args key D Sys(reached_trans _ _ _ _ _ _ Hit Path)U P Time Floor Order Orig My Ey Fr Iy Ky Next Here)as Key.
exists key;refine(conj _(conj Key(conj _(conj Sep _)))).
- unfold Ya;rewrite(Yjq(strlit "originator")Y5z y site x ltac:(vm_compute;reflexivity)Next);exact Orig.
- unfold Ya;rewrite(Yjq(strlit "beneficiary")Y5z y site x ltac:(vm_compute;reflexivity)Next);exact Addr.
- pose proof(Yf2 _ _ _ _ _ _ At Here)as Arg.
destruct Arg as[<-|[]];reflexivity. }
refine(YgSE h x ev bs pl rows n bo arr tx log builder msg fence first site args M(proj1(proj1(proj1(proj2(proj2 B)))))Fr Init _ At Here).
clear At Here x site args.
intros site x f args body ls rt z v At Here Name En Call Tables.
pose proof(Yaa _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeX _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
assert(Bound:lower<=clock z).
{ destruct(evaluate(main,start))as[r last]eqn:R.
exact(N.le_trans _ _ _ Time(Ya8 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit Into)R Call)). }
destruct Name as[<-|[<-|[<-|[]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
exact(YgST x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z Mx Bx Floor Addr En Call Tables).
- destruct(YVj h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(_&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(YgSQ input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Sep eq_refl(Yef x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)).
- destruct(Ygnh input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key&Key&_&Ax& ->).
exact(Ygnl input ctxt initial k x z key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v D(reached_trans _ _ _ _ _ _ Visit Atx)Here U P Mx Tables Ax Key Floor En Call Bound).
Qed.
End QFW.
Module Qbi2.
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
Import QaC QbZD QbYA QFl Qb3 QbcE Q0n QT QU Qan Qah QSQ QQ QbM Qac Qai QJ Qkf QnN QY QaK QQ8 QN Qat QG QaT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem Ygnn input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Yfr s tx 8 20 key ->Yfr s bs 72 20 key ->Ya s(strlit "addr")key ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YgSa bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(Q:=YgSa bs pl rows n bo arr tx log builder msg fence first).
pose proof(@YgSc HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first)as Join.
refine(proj2(YgYg bs pl rows n bo arr tx log builder msg fence first(Yh guestFn_get_account_optional)s Ms(Q s)_ _ _ _ s t key ret(reached_root _ _)RM Kp Kb Ka Run(YgSb bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl))).
- intros x y R E I;exact(Join s x y I(YgSb bs pl rows n bo arr tx log builder msg fence first x y R E)).
- intros x y addr R T Mx _ A Mark I.
exact(Join s x y I(conj T(YgPe x y bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" addr R T(or_introl eq_refl) (or_introl eq_refl)Mx A Mark))).
- intros x y addr v R T Mx _ _ Mark I.
exact(Join s x y I(conj T(YgPf x y bs pl rows n bo arr tx log builder msg fence first v R T Mx Mark))).
- intros x y rv AtW Rm Read I.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya8 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yyh input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
pose proof(YgSd bs pl rows n bo arr tx log builder msg fence first x y hp Rm(YXr input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep)as Change.
exact(conj(proj1 Change)(Join s x y I Change)).
Qed.
Theorem Ygno input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Yfr s tx 8 20 key ->Yfr s bs 72 20 key ->Ya s(strlit "addr")key ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YsS s t bs tx msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiT s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
destruct(resident_layout input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Run Time Sponge key Kp Kb Ka RM O Tables BsR TxR MsgR P88)as(Post&Own&Keep).
split;[exact(Yd3 t bs tx msg fence first O X(fun ptr len I=>or_intror I)Own)|].
intros b len I After a Word;apply Keep;split.
- pose proof RX as(_&_&_&_&_&_&_&BT&TF&FM&_);unfold YC in Word;lia.
- exists b,len;exact(conj(or_intror I)Word).
Qed.
End Qbi2.
Module Qbi3.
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
Import QjI QbYC QbY9 QgL QbfI QbY8 QFl Qbi2 QEj QT QU Qav Qan Qch QbI Quh QbM Qfe Qai Qfj Qaf QJ Qaj Qcv QY QN Qdf QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Ygnp input ctxt initial k(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let getter:=Yh guestFn_get_account in let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call boot getter s ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->Tables s ->Ya s(strlit "addr")ca ->Ycj s bs tx msg fence first ca ->w2n YG<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Tables t/\YsS s t bs tx msg fence first/\YgPX s t tx msg.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
set(R:=fun u:S=>Tables u/\YsS s u bs tx msg fence first/\YgPX s u tx msg).
refine(YNW input ctxt initial k getter s s t ret R D Site(reached_root _ _)(conj I(conj(YwG s s bs tx msg fence first eq_refl)(YgPZ s s tx msg eq_refl)))_ _ _ _ Call).
- intros u w Frame(L&Own&Msg).
split;[exact(Yef u w bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Frame)(f_equal memaddrs Frame)(f_equal be Frame)L)|].
exact(conj(Yq2 s u w bs tx msg fence first Own(YwG u w bs tx msg fence first Frame)) (YgPY s u w tx msg Msg(YgPZ u w tx msg Frame))).
- intros u(((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next((Live&Indexes&Ord&Links) &Own&Msg)F.
pose proof(Ysm u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord Links F)as Post.
split;[exact Post|split;[exact(Yq2 s u w bs tx msg fence first Own(Yxh u w bs tx msg fence first hp next F))|]].
destruct F as[Before _ _ _ _ _ Dom Byte Keep].
exact(YgPY s u w tx msg Msg(YgPb u w bs pl rows n bo arr tx log builder msg fence first hp Live(proj1 Post)Before Dom Byte(fun a _=>Keep a))).
- intros en last rv At Fr Ad(L&Own&Msg)Opt.
pose proof(Ya8 _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(QY.reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(YlY en bs tx msg fence first ca(Yci s en _ _ _ _ _ _(fun X V=>proj1(Own X V))Key) (proj1(proj2 L)))as(Tx&Bl).
destruct(YggT input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first ca D Visit U P ltac:(lia)L Floor(Ad ca Addr)Tx Bl Opt)as(New&Words).
split;[exact New|split].
+exact(Yq2 s en last bs tx msg fence first Own(Ygno input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Opt ltac:(lia)Floor ca Tx Bl(Ad ca Addr)(proj1 L))).
+exact(YgPY s en last tx msg Msg(proj2(Ygnn input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Opt ltac:(lia)Floor ca Tx Bl(Ad ca Addr)(proj1 L)))).
Qed.
Local Abbreviation account:=(Yh guestFn_get_account).
Local Example account_heap_checked:check_marks[]account=true/\Yg5 account=true/\ excludes_site YmH YmR account=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ygnq input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start account s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->Ya s(strlit "addr")key ->Ycj s bs tx msg fence first key ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->Ybu t bs pl rows n bo arr tx log builder msg fence first/\ YNd s t bs tx msg fence first.
Proof.
intros D start At U P Run Time Floor Addr Range Tables.
destruct(Ygnp input ctxt initial k s t key lower bs pl rows n bo arr tx log builder msg fence first ret D At U P Tables Addr Range Floor Run Time)as(Post&Own&Frame).
split;[exact Post|split;[|exact Own]].
destruct Tables as(R&Ix&_&Links).
destruct R as(hp&_&_&_&H&_&Hi&_).
destruct account_heap_checked as(Marks&Pure&No).
pose proof(YJ _ start(evaluate_decls_functions _ guestAst initial D)_ _ At)as C.
destruct(Yh2 account s t(w2n hp)ret C Marks Pure No(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)as(top&Pt&Le&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Y7A s t tx msg hp top H Pt Le Dom Byte(marked_links s tx Links)Frame).
Qed.
End Qbi3.
Module Qbi4.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaC QbYC QbY9 QgL QbYB Q0m QFl Qb3 QEj QYk QZ QT QIq QHR QU QQE QaE QQ Qg7 QP5 Qac QbG QJ Qeh Qaj Qcy Qkf QkY Q1O QaK QVo Qau QrE QaT Qae QdJ Qkh Qa0 QcN.
Open Scope N_scope.
Import panProps.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Theorem Ygnr {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R s ->Yb2 s bs tx ->Yb7 s tx -> (forall spec,List.In spec tx_rows ->Ygy s tx spec) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->reached commit en jset s ->Ya en(strlit "addr")ca ->Ycj s bs tx msg fence first ca ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->YNd s t bs tx msg fence first.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Addr NewKey Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Block&Ts&_).
destruct(Yzq en s tx(proj1 Map)Visit Ts)as(tab&key&value&_&Field&T&K&V).
destruct(YEG jset s s t hp log tab key value ret(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)as(z&last&rv&stop&count&At&Eval&End&_&Tab&Key&Value&Align&Span&_&Names&Domain&Byte&Write).
assert(Stop:Yn z stop)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z/\Yb2 z bs tx).
{ apply(Yfsw s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;unfold YbC;right;right;right;left;right;split;reflexivity. }
destruct(YVN s z bs pl rows n bo arr tx log builder msg fence first hp stop log YP Tables Ptr Stop(proj1 Span)Own After Domain Byte(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells&RowFrame).
assert(Slot:Yl z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(Yz3 z bs pl rows n bo arr tx log builder msg fence first account_row tab(proj1 Layout)Member Slot)as(h&row&Hp&Hi&Address&RowBinding&Ready&Apart).
unfold Yn in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
pose proof(YyM en s ca(proj1 Map)Addr Visit)as Exact.
change(FLOOKUP(locals s)(strlit "key")=Some(ValWord ca))in Exact.
assert(EqKey:key=ca)by(unfold Ya in K;rewrite Exact in K;now injection K).
subst key.
assert(Pass:Ycb s z bs tx msg fence first).
{ intros X RX;refine(proj1(YgSl s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _ X RX)).
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
pose proof(YgU9 z bs tx msg fence first ca account_row stop row(Yci s z _ _ _ _ _ _ Pass NewKey)Member eq_refl Slot Stop Ready)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaR z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))as(h&current&H&Current&Linked).
change(Yl z tx 16=Word(Yq current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya9 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
split.
{ pose proof(YeX6 z last bs pl rows n bo arr tx log builder msg fence first transaction_fields account_row row stop ca value rv(proj1 Layout)Member Slot Row Stop Align Hi Query MapZ Tab Key Value Eval)as TablesLast.
destruct(YpX z last stop rv MapZ Stop Align Hi Eval)as(_&top&Pt&_&Le).
refine(YHg s z t tx msg _(YHg z last t tx msg _(YOi last t tx msg(f_equal(@Yx F)End)(f_equal(@memaddrs 64 F)End)(f_equal(@be 64 F)End)))).
+refine(Y7A s z tx msg hp stop Ptr Stop(proj1 Span)Domain Byte(marked_links s tx Links)_).
exact(YgPg s z bs pl rows n bo arr tx log builder msg fence first hp log YP Tables(proj1 Layout)Ptr Own After Domain Byte(fun a Low Outside=>Write a(or_introl Low)ltac:(lia))).
+destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
refine(Y7A z last tx msg stop top Stop Pt(proj1 Le)D B(marked_links z tx(fun spec I=>RowFrame spec I(Links spec I)))_).
exact(YgPh z last bs pl rows n bo arr tx log builder msg fence first account_row _ ca value rv(proj1 Layout)TablesLast Member ltac:(discriminate)ltac:(discriminate)Slot MapZ Tab Key Value Eval).
}
refine(Yq2 s z t bs tx msg fence first _(Yq2 z last t bs tx msg fence first _(YwG last t _ _ _ _ _ End))).
- refine(YgSl s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _).
+rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+intros addr Low Away;exact(Write addr(or_introl Low)Away).
- intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(YiT z bs tx msg fence first base X(proj1 Layout)RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:Yf0t z(Yq row)ca)by(exists stop,row;exact(conj Stop(conj eq_refl(conj Row Query)))).
destruct(Yf0w z last bs tx msg fence first account_row(Yq row)ca value rv O BsR TxR MsgR MapZ Group Member Q Slot Tab Key Value Eval)as(Post&Keep&_).
split;[exact(Yd3 last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p(or_intror I)W).
Qed.
End Qbi4.
Module Qbi5.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbc QbZJ QbZM QgL Qbi4 QbfG QbfF QbZA QEj QT QEd QU QaE QQ Qa9 Qac QEf QJ Qeh Qab Qaj QeX QbMU QbMT QaK QN Qdf Qay Qby QaT QdJ Qkh Qa0 QE7 QbMW.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader.
Theorem Ygns {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb2 en bs tx ->Yb7 en tx -> (forall spec,List.In spec tx_rows ->Ygy en tx spec) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->Ya en(strlit "addr")ca ->Ycj en bs tx msg fence first ca ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->YNd en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\Yb2 st bs tx/\Yb7 st tx/\ (forall spec,List.In spec tx_rows ->Ygy st tx spec) /\ YNd en st bs tx msg fence first).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Cov).
refine(conj(Yzj u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables) (conj(YFF u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)) (conj _(conj _(YEM en u v bs tx msg fence first Cov(YtW u v bs tx msg fence first Data Dom Byte)))))).
- apply(Yih u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(YCw u v tx spec Data Dom Byte(Linked spec Member)). }
assert(Writers:Yyg commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yj u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Cov).
pose proof(YnC en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(Yci en u bs tx msg fence first ca(fun X V=>proj1(proj2 Cov X V))CK)as Held.
destruct(YggO en u v bs pl rows n bo arr tx log builder msg fence first value ca Map Tables Indexes Ordered Linked Before After J C Visit Addr Held Eval)as(New&NewIndexes&NewOrder&NewLinks&_).
apply(Same v(Yj v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(YEM en u v bs tx msg fence first Cov _))))).
exact(Ygnr en u v bs pl rows n bo arr tx log builder msg fence first value ca Map Tables Indexes Ordered Linked Before After J C Visit Addr Held Eval).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)))by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y6A u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yj v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(YEM en u v bs tx msg fence first Cov _))))).
exact(YgSq u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval). }
destruct(Y2v en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(YtW en en bs tx msg fence first eq_refl eq_refl eq_refl))))))as(_&_&_&_&Cov);exact Cov.
Qed.
Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Abbreviation copy_body:= (Yh guestFn_acct_copy).
Import Parameters.
Theorem Ygnt {F}(en z t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sender recipient ret:let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in mapped en ->R z ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (Yos tx sender \/Ycj z bs tx msg fence first sender) -> (Yos tx recipient \/Ycj z bs tx msg fence first recipient) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t/\YNd z t bs tx msg fence first.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout&Indexes&Floor&Links).
pose proof(YnC en z move_body commit(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(YD bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Case:exists key,Ya z(strlit "addr")key/\ (Yos tx key \/Ycj z bs tx msg fence first key)).
{ destruct(YLr en z sender recipient(proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Case as(key&Addr& [Sep|Own]).
- destruct(YgSW z t bs pl rows n bo arr tx log builder msg fence first ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as(New&NewIndexes&NewFloor&NewLinks&High&Message).
pose proof(YgSt z t bs pl rows n bo arr tx log builder msg fence first ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as Step.
split;[exact(conj New(conj NewIndexes(conj NewFloor NewLinks)))|].
exact Step.
- destruct(YggP z t bs pl rows n bo arr tx log builder msg fence first ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run)as(New&NewIndexes&NewFloor&NewLinks&Keep&High&Message).
split;[exact(conj New(conj NewIndexes(conj NewFloor NewLinks)))|].
exact(Ygns z t bs pl rows n bo arr tx log builder msg fence first ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run).
Qed.
End Qbi5.
Module Qbi6.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbYC QbZE QbY9 Qbi3 QgL Qbi5 Qbfg QbY8 QbZI QFl Qb3 QEj QT QEd QU QcF Qan Qah Quh Qm2 QaE QQ QbM Qa9 QfO QbMg Qac Qai QdK Qaf QJ QY QN Qdf QG Qay Qby Qak Q2Q.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yh guestFn_get_account).
Local Example get_declaration:FLOOKUP Yi get=Some([(strlit "addr",One)],(account,One)) /\YeY get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Theorem Ygnu input ctxt initial k en fin value lower bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start move en ->R en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient -> (YcG bs sender \/Ycj en bs tx msg fence first sender) -> (YcG bs recipient \/Ycj en bs tx msg fence first recipient) ->Yal bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YD bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)) ->R fin/\YNd en fin bs tx msg fence first.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x/\ YNd en x bs tx msg fence first).
assert(Range:forall addr,YcG bs addr ->Yos tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
apply(Yftt en fin P value M(conj Live(YtW en en bs tx msg fence first eq_refl eq_refl eq_refl)));[| | | | |exact Whole].
- intros x y Same Domain Byte(Tables&Word);split.
+exact(Yef x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+exact(YEM en x y bs tx msg fence first Word(YtW x y bs tx msg fence first Same Domain Byte)).
- intros x((Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Tables&Idx&Floor&Links) &Word)Frame Upper _ _;split.
+exact(Ysm x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+pose proof(Ysm x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame)as Post.
refine(YEM en x y bs tx msg fence first Word(conj _(Yxh x y bs tx msg fence first hp top Frame))).
destruct Frame as[Ptr Pt Al Span _ _ Dom Byte Old].
refine(Y7A x y tx msg hp top Ptr Pt(proj1 Span)Dom Byte(marked_links x tx Links)_).
exact(YgPb x y bs pl rows n bo arr tx log builder msg fence first hp Tables(proj1 Post)Ptr Dom Byte(fun a _=>Old a)).
- intros site args Here x body ls rt r y At(Tables&Word)Enter Run Flow.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YcN x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yak x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(YbD _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(reached_trans _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(Ya8 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(Yef x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Ycb en z bs tx msg fence first).
{ intros X V;exact(Ya4 x z _ _ _ _ _ eq_refl X(proj1(proj2 Word X V))). }
assert(Case:exists key,Ya z(strlit "addr")key/\ (YcG bs key \/Ycj z bs tx msg fence first key)).
{ destruct(YO5 en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(Yci en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(Yci en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Out:R y/\YNd z y bs tx msg fence first).
{ destruct Safe as[K|K].
- split.
+exact(proj1(YWd input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v D Visit Releases Saved Tz Addr K Sponge Run Time)).
+exact(conj(YgSi input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key D Visit Releases Saved Run Time Sponge Addr K Tz) (Y7U input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key D Visit Releases Saved Run Time Sponge Addr K Tz)).
- exact(Ygnq input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key D Visit Releases Saved Run Time Sponge Addr K Tz). }
exact(conj(proj1 Out)(YEM en x y bs tx msg fence first Word(YEM x z y bs tx msg fence first(YtW x z bs tx msg fence first eq_refl eq_refl eq_refl)(proj2 Out)))).
- intros u last rv Seen(Ready&Word)Run.
assert(Lift:forall key,YcG bs key \/Ycj en bs tx msg fence first key ->Yos tx key \/Ycj u bs tx msg fence first key).
{ intros key[K|K];[left;exact(Range key K)|right;exact(Yci en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K)]. }
destruct(Ygnt en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready Sender Recipient(Lift _ SenderRange) (Lift _ RecipientRange)Order Buffer Before After Log Cap Seen Run)as(New&Upper).
exact(conj New(YEM en u last bs tx msg fence first Word Upper)).
Qed.
End Qbi6.
Module Qbi7.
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
Import QBJ Qjc QLN Qbfk QzY QGb QFW QdA Qbi6 Qb3 QEj Qh1 Qf7 Qez Qcj QT Qag QU Qaw Qan QaF Qaa QaW Qah Qa7 Qm2 QaE QwL Qcg Qbg QQ Qa9 Qn9 Qac Qai Qdh Qaf Qaq QsE QJ Qab Qaj QY QN Qat Qdf SiteTracker QG Qay Qby Qa0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Local Abbreviation move:= (Yh guestFn_move_ether).
Theorem Ygnv input ctxt s0 k lower en v t bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start move en ->evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Yct bs tx msg fence first en sender ->YcG bs recipient ->YgH t/\Ybu t bs pl rows n bo arr tx log builder msg fence first/\YNd en t bs tx msg fence first/\YfW en t tx msg/\ (forall p,scratchStart<=w2n p ->YUJ move en p ->memory t p=memory en p).
Proof.
intros D start U P Pro Whole Cut Live Journal Sender Recipient SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.QsE.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q&st&Q&Init&Path).
pose proof(Yc3 Yea _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YJ _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YA3 input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yai _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YFv input ctxt s0 k st D Init)as(buf&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(Yzz start st M(Yac _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YD block))by(apply YlH;lia).
assert(Order:Yal block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YD block)))by(rewrite(proj2(Yai _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yai _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbO)))by(rewrite(proj2(Yai _ _ CK _ _ _ _ C CapStable Path));exact Cap).
assert(Cell:YC msg 176(msg+n2w 32)%w).
{ unfold YC;rewrite Yo by(pose proof(w2n_lt h);lia);lia. }
destruct(YghF input ctxt s0 k en t v lower block pl rows n bo arr tx j builder msg fence first sender recipient D Pro Live U P Whole Cut Sponge Sender Recipient SR(or_introl RR)Order Buf Before BeforeTx Log Cap0)as((Post&_&_&Fields) &_&High&Same).
split.
- destruct Post as(hp&_&_&_&H&A&L&BT&TF&FM&MF&FH&_).
exists hp;split;[exact H|split;[change(2701132496<=w2n block)in Sponge;unfold sourceBase;lia|auto]].
- destruct(Ygnu input ctxt s0 k en t v lower block pl rows n bo arr tx j builder msg fence first sender recipient D Pro Live U P Whole Cut Sponge Sender Recipient SR(or_introl RR)Order Buf Before BeforeTx Log Cap0)as(Tables&Cov).
split;[exact Tables|split;[exact Cov|split;[|exact High]]].
split;[exact(Same _ Cell)|intros _;split;apply Fields;cbn[Qa0.tx_rows List.In];tauto].
Qed.
Theorem Ygnw input ctxt initial k main start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcC bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yj h=Yj s ->lreach opcode h site x ->YN site(strlit "move_ether")args ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->YgH z/\Ybu z bs pl rows n bo arr tx log builder msg fence first/\YNd x z bs tx msg fence first/\YfW x z tx msg/\ (forall p,scratchStart<=w2n p ->YUJ body(set_locals ls(dec_clock x))p ->memory z p=memory x p).
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yef s h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(Ygnm input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower D Sys Hit U P Mh Eq(Ygq s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Loc Floor Order Time Ih At Here)as(Ix&key&Sender&SR&Recipient&RR& ->).
pose proof(Yaa _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeX _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")Ydx opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yai _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))as Visit.
destruct(Ygnv input ctxt initial k lower y v z bs pl rows n bo arr tx log builder msg fence first key(ev+n2w 240)%w D U P Visit Call Bound(Yef x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)Jx eq_refl eq_refl(YgL x y bs tx msg fence first key(Ya4 x y bs tx msg fence first eq_refl)SR)RR)as(Range&Tables&Cov&Records&High).
exact(conj Range(conj Tables(conj(YEM x y z bs tx msg fence first(YtW x y bs tx msg fence first eq_refl eq_refl eq_refl)Cov) (conj(Yho x y z tx msg(YgV x y tx msg eq_refl)Records)High)))).
Qed.
End Qbi7.
Module Qbi8.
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
Import QjI Qbw QgL QFG QdA Qbfi QT QU Qgo QQ QbM Qn9 Qdc Qaf QRr QJ QhJ QnN QN QtL QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem Ygnx input ctxt s0 k s t ret addr bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account)s ->mapped s ->Yd7 s bs pl rows n bo arr tx log builder msg fence first ->forall key,Yct bs tx msg fence first s key ->Ya s(strlit "addr")key ->scratchStart<=w2n addr ->YUJ(Yh guestFn_get_account)s addr ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros D start Root M Tbl key Range Ka Floor Witness Run.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ C _ _ Root)as Cs.
destruct(Yd7y input ctxt s0 k s t ret D Root Run)as(args&ls&result&z&A&L&Get&HighK).
pose proof Run as Run1;rewrite YwS in Run1.
assert(R0:reached(Yh guestFn_get_account)s(DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"] (Seq(If Yro YgN panLang.Skip)(panLang.Return(loc "a"))))s)by(rewrite<-YwS;exact(reached_root _ _)).
destruct(YLE _ _ _ _ _ _ _ _ _ _ R0 Run1)as(vs&b&ls1&rt&v&mid&last&A1&L1&Visit&Get1&_&_&_).
rewrite A in A1;injection A1 as<-.
rewrite Cs,L in L1;injection L1 as Eb Els _;subst b ls1.
assert(Same:(Some(panSem.Return v),mid)=(Some(panSem.Return result),z))by(rewrite<-Get1,<-Get;reflexivity).
injection Same as<- <-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya8 _ _ _ _ _ _ _ _ Visit Run Get)as Tz.
pose proof L as L0;destruct(Yeb _ _ _ _ _ _ _ _ optional_decl_k L0)as(m0& -> &Lm&_).
assert(Em:m0=key).
{ cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ka;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Ka;rewrite Ka in A;injection A as E;exact(eq_sym E). }
subst m0.
assert(Key:Ya en(strlit "addr")key)by(unfold Ya,en;cbn[set_locals locals];exact Lm).
pose proof(Yi1 s en _ _ _ _ _ _ _ _ _ _ _ _ Tbl eq_refl eq_refl eq_refl)as Ren.
rewrite(HighK addr Floor).
destruct Range as[Sep|Own].
- assert(Mode:Yem en bs tx key).
{ destruct Sep as[Low|Hi];[exact(YpS en bs pl rows n bo arr tx log builder msg fence first _ Ren Low)|now left]. }
destruct(Ygr en bs tx _(proj2(proj2 Ren))Mode)as(Tx&Bl).
exact(Yf3e _ _ en mid key v addr bs pl rows n bo arr tx log builder msg fence first M Visit(proj1 Ren)Tx Key Floor Witness Get).
- destruct(YlY s bs tx msg fence first key Own(proj2(proj2 Tbl)))as(Tx&_).
exact(YghD _ _ en mid key v addr bs pl rows n bo arr tx log builder msg fence first M Visit(proj1 Ren) (YoN s en tx 8 20 key eq_refl Tx)Key Floor Witness Get).
Qed.
End Qbi8.
Module Qbi9.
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
Import QjI Qjc Q0e QbZR QbZE QbZS QbY9 Qbi3 QgL QbYR Qbi7 QzY Qbi0 QbZ7 QbZ1 QbZV QbYJ Qbi8 QFW QdA QbZT QbZU QbZI Qb3 QEj Qh1 QT QU Qan QaF Qaa Qm2 Qgo QaM QQ QbM Qa9 Qbz Qac Qai Qaq QJ Qab Qaj QY QN Qdf SiteTracker QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YLc input ctxt initial k main start(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->reached main start opcode h ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz o ->eval o Yaq=Some(ValWord(n2w 255)) ->Yj h=Yj o ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->YcC bs tx msg fence first o ev ->w2n YG<=w2n bs ->Yal bs tx ->lower<=clock(snd(evaluate(main,start))) ->Ybu o bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->caller_path emit_mark YgSH x opcode h ->forall addr,YgQ1 ev rec l addr ->Ybu x bs pl rows n bo arr tx log builder msg fence first/\covered_step o x tx msg/\memory x addr=memory o addr.
Proof.
intros D boot Sys Hit U P Map Site Fetch Eq Bo Loc Floor Order Time Io Journal At addr Watch.
destruct(YgQ2 input ctxt initial k main start h o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P Site Eq Bo Time addr Watch)as(High&Place&Witness).
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(Ygq o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(Yef o h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Io)as Init.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Visit.
destruct(YaL _ _ _(proj1 B))as((Fr&_) &_).
assert(Sep:YcG bs(ev+n2w 240)%w).
{ destruct Fr as(Pf&Rf&_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Early:forall q u,lreach opcode h q u ->lower<=clock u).
{ intros q u Trail.
pose proof(reached_trans _ _ _ _ _ _ Hit(Yaa _ _ _ _ Trail))as T.
destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(q,u))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Ya8 _ _ _ _ _ _ _ _ T R E)(evaluate_clock _ _ _ _ E))). }
enough(Both:Ybu x bs pl rows n bo arr tx log builder msg fence first/\covered_step h x tx msg/\memory x addr=memory h addr).
{ destruct Both as(Rx&Cov&Kept);split;[exact Rx|split].
- exact(YHg o h x tx msg(YOi o h tx msg(f_equal(@Yx _)Eq) (f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq))Cov).
- exact(eq_trans Kept(f_equal(fun u:S=>memory u addr)Eq)). }
refine(YgT2 h x ev bs pl rows n bo arr tx log builder msg fence first addr M(proj1(proj1(proj1(proj2(proj2 B)))))Fr Init Place _ At).
clear At x.
intros site x f args body ls rt z v At Here Name En Call Tables.
pose proof(Yaa _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeX _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
assert(Bound:lower<=clock z).
{ destruct(evaluate(main,start))as[r last]eqn:R.
exact(N.le_trans _ _ _ Time(Ya8 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit Into)R Call)). }
pose proof(Witness _ _ _ _ Into Call Bound)as Safe.
destruct Name as[<-|Name].
{ destruct(Ygnw input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_&T&Cov&_&Keep).
exact(conj T(conj(proj1 Cov) (Keep addr High Safe))). }
destruct Name as[<-|[<-|[<-|[]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
split;[exact(YgST x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z Mx Bx Floor Addr En Call Tables)|].
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YgT4 y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v Mx(Ygq o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)eq_refl Call)as(_&Frame&Keep).
split;[|exact(Keep addr High)].
exact(YgT1 x y z _ v bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)Mx eq_refl Tables Call Frame).
- destruct(YVj h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(_&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
split.
+exact(YgSQ input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Sep eq_refl(Yef x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)).
+pose proof(Yef x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Ty.
assert(Mode:Yem y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(transfer_low_key y bs pl rows n bo arr tx log builder msg fence first _(proj1 Ty) (proj1(proj2 Ty))Low)|now left]. }
destruct(Ygr y bs tx _(proj1(proj2 Ty))Mode)as(Tx&Bl).
destruct(YgT3 input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Tx Bl eq_refl(proj1 Ty))as(_&Frame).
split;[|exact(YgT6 y z v addr _ bs pl rows n bo arr tx log builder msg fence first Mx(proj1 Ty)Tx eq_refl High Safe Call)].
exact(YgT1 x y z _ v bs pl rows n bo arr tx log builder msg fence first(or_intror eq_refl)Mx eq_refl Tables Call Frame).
- destruct(Ygnh input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key&Key&Ix&Ax& ->).
split.
+exact(Ygnl input ctxt initial k x z key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v D(reached_trans _ _ _ _ _ _ Visit Atx)Here U P Mx Tables Ax Key Floor En Call Bound).
+destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Ax;rewrite Ax in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
pose proof(Yef x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc.
assert(Cov:YNd c z bs tx msg fence first).
{ destruct Key as[K|K].
- exact(conj(YgSi input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key D(reached_trans _ _ _ _ _ _ Visit Into)U P Call Bound Floor eq_refl K Tc) (Y7U input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key D(reached_trans _ _ _ _ _ _ Visit Into)U P Call Bound Floor eq_refl K Tc)).
- exact(proj2(Ygnq input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key D(reached_trans _ _ _ _ _ _ Visit Into)U P Call Bound Floor eq_refl(Yci x c bs tx msg fence first key(Ya4 x c bs tx msg fence first eq_refl)K)Tc)). }
split;[exact(YHg x c z tx msg(YOi x c tx msg eq_refl eq_refl eq_refl)(proj1 Cov))|].
pose proof(Yi1 x c bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Ic.
exact(Ygnx input ctxt initial k c z v addr bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Into)Mx Ic key(YgL x c bs tx msg fence first key(Ya4 x c bs tx msg fence first eq_refl)Key)eq_refl High Safe Call).
Qed.
Theorem Ygny input ctxt initial k main start(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->reached main start opcode h ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz o ->eval o Yaq=Some(ValWord(n2w 255)) ->Yj h=Yj o ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->YcC bs tx msg fence first o ev ->w2n YG<=w2n bs ->Yal bs tx ->lower<=clock(snd(evaluate(main,start))) ->Ybu o bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->forall addr,YgQ0 ev l addr ->covered_step o x tx msg/\memory x addr=memory o addr.
Proof.
intros D boot Sys Hit U P Map Site Fetch Eq Bo Loc Floor Order Time Io Journal At Here addr Watch.
exact(proj2(YLc input ctxt initial k main start h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P Map Site Fetch Eq Bo Loc Floor Order Time Io Journal(YDS h x site args At Here)addr(or_introl Watch))).
Qed.
End Qbi9.
Module QbiA.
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
Import Qjc QLN QbY9 QbZ5 QbYR Qbi7 Qbi0 QbZQ QbY6 QbY5 QbYJ Qb8R Qbi9 QdA QJD QDp Qro Qas Qcj QZ QT QG3 Qan QaF QfB QaG QQ Qa9 Qbz Qac Qai Qaq QJ Qab QY QN Qdf SiteTracker QG Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem Ygnz input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcC bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) -> (forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj s ->List.In f(List.map strlit["move_ether";"emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YN site f args ->YgH x ->YfW s x tx msg ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->YgH z/\YfW s z tx msg) ->evaluate(Yz,s)=(None,t) ->YfW s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Writers Run.
refine(YgQU input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Floor Time _ Run).
intros h site f args x body ls rt v z Hit Eq[<-|Other]At Here Hx Rx En Call Bound.
2:{ exact(Writers h site f args x body ls rt v z Hit Eq Other At Here Hx Rx En Call Bound). }
destruct(Ygni input ctxt initial k h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z D(reached_trans _ _ _ _ _ _ Sys Hit)U P(path_mapped _ _ _ _ M Hit)Eq(Ygq s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Loc Floor Order At Here En Call Bound)as(_&_&Range&Records).
exact(conj Range(Yho s x z tx msg Rx Records)).
Qed.
Theorem Ygo0 input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcC bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) -> (forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj s ->List.In f(List.map strlit["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YN site f args ->YgH x ->YfW s x tx msg ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->YgH z/\YfW s z tx msg) ->evaluate(Yz,s)=(None,t) ->YfW s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Writers Run.
refine(Ygnz input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time _ Run).
intros h site f args x body ls rt v z Hit Eq[<-|Other]At Here Hx Rx En Call Bound.
2:{ exact(Writers h site f args x body ls rt v z Hit Eq Other At Here Hx Rx En Call Bound). }
destruct(Ygnw input ctxt initial k main start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound)as(Range&_&_&Records&_).
exact(conj Range(Yho s x z tx msg Rx Records)).
Qed.
Theorem Ygo1 input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->YcC bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ysd msg tx s ->Ygm s tx -> (forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj s ->List.In f(List.map strlit["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YN site f args ->YgH x ->YfW s x tx msg ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->YgH z/\YfW s z tx msg) ->evaluate(Yz,s)=(None,t) ->YfW s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links.
destruct(YfyT base s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
exact(Ygo0 input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Init Journal).
Qed.
Theorem Ygo2 input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->YcC bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ysd msg tx s ->Ygm s tx ->YcF s ev rec ->Yko s bs tx msg fence first ev -> (forall h site args x body ls rt v z,reached main start opcode h ->Yj h=Yj s ->lreach opcode h site x ->YN site(strlit "htab_set")args ->YgH x ->YfW s x tx msg ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->YgH z/\YfW s z tx msg) ->evaluate(Yz,s)=(None,t) ->YfW s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Packet Res Setter.
refine(Ygo1 input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links _).
intros h site f args x body ls rt v z Hit Eq[<-|[<-|[]]]At Here Hx Rx En Call Bound.
2:{ exact(Setter h site args x body ls rt v z Hit Eq At Here Hx Rx En Call Bound). }
destruct(YaL _ _ _(proj1 B))as((Fr&_) &_).
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
assert(Msg:w2n msg+176<=w2n hp)by lia.
assert(Tx:w2n tx+72<=w2n hp)by lia.
pose proof(YgPQ s ev rec bs tx msg fence first hp Fr Packet Res Ptr Hi Msg Tx)as Seed.
destruct(YfyT base s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
pose proof(Ygny input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b site args lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal At Here)as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YG8 s x ev l Slot(fun p Watch=>proj2(Prefix p Watch)))as Header.
destruct(proj1(Prefix _(or_introl eq_refl))hp Ptr)as(top&_&_&Words).
pose proof(YgPU s x ev tx msg hp rec Fr Packet Ptr Seed Header Words)as Live.
assert(G:globals h=globals s)by exact(f_equal(@globals 64 _)Eq).
assert(Eh:YF h ev)by(unfold YF;rewrite G;exact Ev).
assert(Ph:Yn h hp)by(unfold Yn;rewrite G;exact Ptr).
destruct(YgT0 input ctxt initial k h x z hp ev tx msg site args body ls rt v D(reached_trans _ _ _ _ _ _ Sys Hit)Fr Eh Ph Hi Msg Tx At Here Hx Live En Call)as(Post&Keep).
exact(conj Post(Yho s x z tx msg Rx Keep)).
Qed.
Theorem Ygo3 input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->YcC bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ysd msg tx s ->Ygm s tx ->Yko s bs tx msg fence first ev -> (forall h site args x,reached main start opcode h ->Yj h=Yj s ->lreach opcode h site x ->YN site(strlit "htab_set")args ->YgH x ->YfW s x tx msg ->covered_step s x tx msg/\ (forall tab,Yl s ev 136=Word tab ->forall p,Yy1 s tab ev p ->memory x p=memory s p)) ->evaluate(Yz,s)=(None,t) ->YfW s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Prefix.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcF s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
refine(Ygo2 input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Packet Log _).
intros h site args x body ls rt v z Hit Eq At Here Hx Rx En Call Bound.
destruct(YaL _ _ _(proj1 B))as((Fr&_) &_).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
assert(Msg:w2n msg+176<=w2n hp)by lia.
assert(Tx:w2n tx+72<=w2n hp)by lia.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(G:globals h=globals s)by exact(f_equal(@globals 64 _)Eq).
assert(Eh:YF h ev)by(unfold YF;rewrite G;exact Ev).
destruct(Prefix h site args x Hit Eq At Here Hx Rx)as(Cov&Cells).
destruct(YgSP s h x z ev rec tail bs tx msg fence first hp site args body ls rt v Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr Msg Tx Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(Post&Keep&_).
exact(conj Post(Yho s x z tx msg Rx Keep)).
Qed.
End QbiA.
Module QbiB.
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
Import QjI Qjc Q0e QbZE Qbi3 QgL QbYR Qbi7 Qbi0 QbZ7 QbZ1 QbYz QFW QdA QbZI QbZZ QFl QbZa Qb3 QEj Qh1 QT QU Qan QaF Qaa Qm2 Qgo QaM QQ QbM Qa9 Qbz Qac Qai QJ Qab Qaj Qma QY QN Qat Qdf SiteTracker QG Qae Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem Y2o input ctxt initial k main start(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->reached main start opcode h ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz o ->eval o Yaq=Some(ValWord(n2w 255)) ->Yj h=Yj o ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->YcC bs tx msg fence first o ev ->w2n YG<=w2n bs ->Yal bs tx ->lower<=clock(snd(evaluate(main,start))) ->Ybu o bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->caller_path emit_mark YgSH x opcode h ->forall base len,YeO o ev base len ->forall p,YC base len p ->memory x p=memory o p.
Proof.
intros D boot Sys Hit U P Map Site Fetch Eq Bo Loc Floor Order Time Io Journal At base len Seg p Cell.
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(Ygq o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(Yef o h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Io)as Init.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Visit.
destruct(YaL _ _ _(proj1 B))as((Fr&_) &_).
assert(Sep:YcG bs(ev+n2w 240)%w).
{ destruct Fr as(Pf&Rf&_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Early:forall q u,lreach opcode h q u ->lower<=clock u).
{ intros q u Trail.
pose proof(reached_trans _ _ _ _ _ _ Hit(Yaa _ _ _ _ Trail))as T.
destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(q,u))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Ya8 _ _ _ _ _ _ _ _ T R E)(evaluate_clock _ _ _ _ E))). }
destruct(proj1(proj2(proj1(proj2 Bo))))as(owns&Rt&Res).
destruct(Res ev rec(or_introl eq_refl)base len Seg)as(I&Above).
enough(Step:YsS o x bs tx msg fence first)by exact(proj2(Step owns Rt)base len I Above p Cell).
clear I Above Cell Seg base len p Res owns Rt.
set(Pred:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first).
set(J:=fun u:S=>Pred u/\YsS o u bs tx msg fence first).
refine(proj2(YgSI h x ev J M(proj1(proj1(proj1(proj2(proj2 B)))))Fr(conj Init(YwG o h _ _ _ _ _ Eq))_ _ _ At)).
- intros u z E(T&A);split.
*exact(Yef u z _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)T).
*exact(Yq2 o u z _ _ _ _ _ A(YwG u z _ _ _ _ _ E)).
- intros u z Op _(T&A);split;[exact(YgSD u z _ _ _ _ _ _ _ _ _ _ _ _ Op T)|].
destruct Op as(G&Dm&Byte&W).
pose proof(proj1 T)as(hp&_&_&_&H&Al&Cap&_).
refine(Yq2 o u z _ _ _ _ _ A(Yxh u z _ _ _ _ _ hp hp _)).
constructor;try assumption;try now rewrite G.
*unfold Yn;now rewrite G.
*split;[apply N.le_refl|exact Cap].
*intros p E;apply W;exact(N.le_trans _ _ _ E Cap).
- clear At x.
intros site x f args body ls rt z v At Here Name En Call(Tables&Prev).
enough(Both:Pred z/\YsS x z bs tx msg fence first)by exact(conj(proj1 Both)(Yq2 o x z _ _ _ _ _ Prev(proj2 Both))).
pose proof(Yaa _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeX _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
assert(Bound:lower<=clock z).
{ destruct(evaluate(main,start))as[r last]eqn:R.
exact(N.le_trans _ _ _ Time(Ya8 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Hit Into)R Call)). }
destruct Name as[<-|Name].
{ destruct(Ygnw input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_&T&Cov&_&Keep).
exact(conj T(proj2 Cov)). }
destruct Name as[<-|[<-|[<-|[]]]].
+destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
split;[exact(YgST x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z Mx Bx Floor Addr En Call Tables)|].
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
refine(Yq2 x y z _ _ _ _ _(YwG x y _ _ _ _ _ eq_refl)_).
exact(YgTC y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v Mx(Ygq o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)eq_refl Call).
+destruct(YVj h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(_&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
split.
*exact(YgSQ input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Sep eq_refl(Yef x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)).
*pose proof(Yef x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Ty.
assert(Mode:Yem y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(transfer_low_key y bs pl rows n bo arr tx log builder msg fence first _(proj1 Ty) (proj1(proj2 Ty))Low)|now left]. }
destruct(Ygr y bs tx _(proj1(proj2 Ty))Mode)as(Tx&Bl).
refine(Yq2 x y z _ _ _ _ _(YwG x y _ _ _ _ _ eq_refl)_).
exact(YgTB input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Tx Bl eq_refl(proj1 Ty)).
+destruct(Ygnh input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key&Key&Ix&Ax& ->).
split.
*exact(Ygnl input ctxt initial k x z key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v D(reached_trans _ _ _ _ _ _ Visit Atx)Here U P Mx Tables Ax Key Floor En Call Bound).
*destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Ax;rewrite Ax in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
pose proof(Yef x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc.
assert(Cov:YNd c z bs tx msg fence first).
{ destruct Key as[K|K].
- exact(conj(YgSi input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key D(reached_trans _ _ _ _ _ _ Visit Into)U P Call Bound Floor eq_refl K Tc) (Y7U input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key D(reached_trans _ _ _ _ _ _ Visit Into)U P Call Bound Floor eq_refl K Tc)).
- exact(proj2(Ygnq input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key D(reached_trans _ _ _ _ _ _ Visit Into)U P Call Bound Floor eq_refl(Yci x c bs tx msg fence first key(Ya4 x c bs tx msg fence first eq_refl)K)Tc)). }
exact(Yq2 x c z _ _ _ _ _(YwG x c _ _ _ _ _ eq_refl) (proj2 Cov)).
Qed.
End QbiB.
Module QbiC.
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
Import QjI Qjc QbYR Qbi7 QzY Qbi0 QbY2 QbZe QbZf QbZV QFG Qbi8 QdA QbZU Qb3 Qh1 QZ QT QU Qan QaF Qaa QaG Qm2 Qgo QQ Qa9 Qbz Qac Qai Qaq QJ Qab QY QN Qdf SiteTracker QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem Ygo4 input ctxt initial k main start(o t:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz o ->eval o Yaq=Some(ValWord(n2w 255)) ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->YcC bs tx msg fence first o ev ->w2n YG<=w2n bs ->Yal bs tx ->lower<=clock(snd(evaluate(main,start))) ->Ybu o bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) -> (forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj o ->List.In f(List.map strlit["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall p,Y7H ev p ->memory z p=memory x p) ->evaluate(Yz,o)=(None,t) ->YF t ev/\Yl t ev 112=Yl o ev 112/\ (forall x,w2n ev+280<=w2n x ->memory t x=memory o x).
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal Last Run.
destruct(YaL _ _ _(proj1 Bo))as((Fr&Gap&_) &_).
refine(YgTK main start o t ev rec lower(proj1(proj1(proj1(proj1(proj2 Bo)))))Site Fetch Map Fr Gap Time _ Run).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound addr Watch.
destruct(YgTL input ctxt initial k main start h o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P Site Eq Bo Time addr Watch)as(High&Place&Witness).
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(Ygq o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Visit.
pose proof(Yaa _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeX _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
pose proof(Witness _ _ _ _ Into Call Bound)as Safe.
destruct Name as[<-|[<-|[<-|[<-|Other]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YgT4 y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v Mx(Ygq o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)eq_refl Call)as(_&Frame&Keep).
exact(Keep addr High).
- destruct(YVj h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(Ix&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Yi1 x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Ty.
assert(Sep:YcG bs(ev+n2w 240)%w).
{ destruct Fr as(Pf&Rf&_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Mode:Yem y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(YpS y bs pl rows n bo arr tx log builder msg fence first _ Ty Low)|now left]. }
destruct(Ygr y bs tx _(proj2(proj2 Ty))Mode)as(Tx&Bl).
exact(YgT6 y z v addr _ bs pl rows n bo arr tx log builder msg fence first Mx(proj1 Ty)Tx eq_refl High Safe Call).
- destruct(Ygnh input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key&Key&Ix&Ax& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Ax;rewrite Ax in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
pose proof(Yi1 x c bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Tc.
exact(Ygnx input ctxt initial k c z v addr bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Into)Mx Tc key(YgL x c bs tx msg fence first key(Ya4 x c bs tx msg fence first eq_refl)Key)eq_refl High Safe Call).
- destruct(Ygnw input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_&T&Cov&_&Keep).
exact(Keep addr High Safe).
- exact(Last h site f args x body ls rt v z Hit Eq Other At Here En Call Bound addr Watch).
Qed.
End QbiC.
Module QbiD.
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
Import Qjc QLN QbZ5 QbYH QbYK QbZ2 QbZg QbY5 QbZ1 QbYJ Qb8R QbiA Qbi9 QbiB QdA QbiC QJD QDp Qro Qas Qcj QZ QT Qan QaF Qaa QfB QaG Qch QaM QQ Qa9 Qbz Qac Qai Qaq QJ Qab Qma QY QN Qat SiteTracker QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem Ygo5 input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->YcC bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ysd msg tx s ->Ygm s tx ->Yko s bs tx msg fence first ev -> (forall h mid,reached main start opcode h ->Yj h=Yj s ->caller_path emit_mark YgSH mid opcode h ->forall b len,YeO s ev b len ->forall p,YC b len p ->memory mid p=memory s p) ->forall h site args x,reached main start opcode h ->Yj h=Yj s ->lreach opcode h site x ->YN site(strlit "htab_set")args ->YgH x/\YgPu s x ev tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log HeapKeep.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcF s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
intros h site args x Hit Eq At Here.
destruct(YaL _ _ _(proj1 B))as((Fr&_) &_).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
assert(Msg:w2n msg+176<=w2n hp)by lia.
assert(Tx:w2n tx+72<=w2n hp)by lia.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
destruct(YfyT base s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
refine(YgSM h x site args(fun u=>YgH u/\YgPu s u ev tx msg)Mh _ _ _ At Here).
- intros u v Data Dom Be(Range&Pre).
split;[apply(Yb2d u v);[now rewrite(f_equal snd Data:globals v=globals u)|exact Range]|].
exact(YgPv s u v ev tx msg Data Dom Be Pre).
- intros mid Path.
pose proof(YLc input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
split.
{ destruct(proj1(proj1(Prefix _(or_introl(or_introl eq_refl)))))as(top&_&_&_&Hp&Al&Max&BT' &TF' &FM' &MF' &FH' &_).
exists top;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|exact(conj Max Al)]]. }
split;[exact(proj1(proj2(Prefix _(or_introl(or_introl eq_refl)))))|].
intros tab Pub p Cell.
destruct(YgQ3 s ev rec l hp tab p Packet Fr Ptr Slot Pub Cell)as[Watch|(base' &len&Seg&Word)].
+exact(proj2(proj2(Prefix p Watch))).
+exact(HeapKeep h mid Hit Eq Path base' len Seg p Word).
- intros q u argv body ls rt z v Trail Name En Call(_&Pre).
pose proof(YLc input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDS h u q argv Trail Name))as Prefix.
pose proof(YG8 s u ev l Slot(fun p Watch=>proj2(proj2(Prefix p(or_introl Watch)))))as Header.
pose proof(YgPQ s ev rec bs tx msg fence first hp Fr Packet Log Ptr Hi Msg Tx)as Seed.
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
exact(YgPw input ctxt initial k s h u z hp ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first q argv body ls rt v D(reached_trans _ _ _ _ _ _ Sys Hit)Fr Eh Ptr Msg Tx Packet Seed Header(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor) (proj1(Prefix _(or_introl(or_introl eq_refl))))Trail Name En Call Pre).
Qed.
Theorem Ygo6 input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->YcC bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ysd msg tx s ->Ygm s tx ->Yko s bs tx msg fence first ev -> (forall h mid,reached main start opcode h ->Yj h=Yj s ->caller_path emit_mark YgSH mid opcode h ->forall b len,YeO s ev b len ->forall p,YC b len p ->memory mid p=memory s p) ->evaluate(Yz,s)=(None,t) ->YfW s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log HeapKeep.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcF s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
refine(Ygo3 input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log _).
intros h site args x Hit Eq At Here Hx Rx.
exact(proj2(Ygo5 input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log HeapKeep h site args x Hit Eq At Here)).
Qed.
Theorem Ygo7 input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->YcC bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ysd msg tx s ->Ygm s tx ->Yko s bs tx msg fence first ev ->evaluate(Yz,s)=(None,t) ->YfW s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log.
refine(Ygo6 input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log _).
intros h mid Hit Eq Path.
destruct(YfyT base s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
exact(Y2o input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path).
Qed.
Theorem Ygo8 input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->YcC bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ysd msg tx s ->Ygm s tx ->Yko s bs tx msg fence first ev ->evaluate(Yz,s)=(None,t) ->YfW s t tx msg/\ YF t ev/\Yl t ev 112=Yl s ev 112/\ (forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run.
split;[exact(Ygo7 input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run)|].
destruct(YfyT base s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
refine(Ygo4 input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys U P M Site Fetch B Loc Floor Order Time Init Journal _ Run).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Watch.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcF s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaL _ _ _(proj1 B))as((Fr&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
assert(Above:w2n ev<=w2n p).
{ destruct Watch as[->|Hi];[|lia].
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Name as[<-|[<-|[]]].
- pose proof(YLc input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDS h x site args At Here))as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YG8 s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
exact(YgTO input ctxt initial k s h x z ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first site args body ls rt v D(reached_trans _ _ _ _ _ _ Sys Hit)Fr Eh Packet Header(proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call p Above).
- destruct(Ygo5 input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log(fun h' mid H E Path=>Y2o input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgSP s h x z ev rec tail bs tx msg fence first hp site args body ls rt v Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(_&_&Keep).
exact(Keep p Above).
Qed.
End QbiD.
Module QbiE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbc QgS QAV QbY2 QbgW QbZd Qh1 QT QdZ Qck QaF Qaa Qao QaI Qb9 QaG QaU QzL QpM QQ QbM Qac QdK Qcn Qaq QJ QaV Qab Qaj QlW QfM QN SiteTracker Qak.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Definition Ygo9(ev rec a:word 64):= ((exists i,i<=96/\a=(rec+n2w i)%w) \/a=(ev+n2w 168)%w \/a=(ev+n2w 176)%w) /\ a<>(rec+n2w 32)%w.
Lemma YgoA ev rec a:YH ev ->w2n rec+104<=w2n ev ->Ygo9 ev rec a ->w2n rec<=w2n a/\(w2n a+8<=w2n rec+104 \/w2n ev<=w2n a) /\ Ygjd ev rec a/\Ye9 ev rec a/\YMe ev a/\w2n a+8<=w2n ev+240.
Proof.
intros(_&Roof&_)Gap(Loc&Diff);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Band:w2n rec<=w2n a/\w2n a+8<=w2n rec+104 \/w2n a=w2n ev+168 \/w2n a=w2n ev+176).
{ destruct Loc as[(i&I& ->)|[->| ->]];[rewrite Yo by(pose proof(w2n_lt ev);lia)|rewrite Off by lia|rewrite Off by lia];lia. }
split;[lia|split;[lia|split]].
- destruct Loc as[(i&I& ->)|[->| ->]];[left;exists i;split;[lia|reflexivity]|right;rewrite Off by lia;lia|right;rewrite Off by lia;lia].
- split;[split;[|exact Diff]|split;[|lia]];intros i I E;apply(f_equal w2n)in E;cbn in I;rewrite Off in E by lia;lia.
Qed.
Theorem YgoB {F}(h t:state 64 F)ev r lower a:mapped h ->YF h ev ->YH ev ->YMe ev a ->w2n a+8<=w2n ev+240 -> (forall site f args x body ls rt v z,List.In f YOm ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->memory z a=memory x a) ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->memory t a=memory h a.
Proof.
intros M Ev Fr Slots MaskRange Write Run Good Time.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(YpD _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yv8 L))Ev). }
refine(YEy opcode h(fun u=>memory u a=memory h a)YMv YA9 M _ _ _ destruct_checked r t eq_refl Run _).
- intros x y _ Eq _ _;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L Px Body Flow.
refine(eq_trans _ Px).
pose proof(proj1 M)as C.
specialize(Active q x L).
apply orb_true_iff in Check as[Check|Sq].
+assert(Read:Ymw(fun _=>false)q=true).
{ destruct q;cbn[Yqd]in Check;try discriminate Check;cbn[Qaj.Ymw Qab.Ymw];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(Ygp _ NoCalls q Read x z o(Ydb _ _ _ _ C L)Body)as Eq.
rewrite(f_equal fst Eq:memory z=memory x);reflexivity.
+destruct q;try discriminate Sq.
lazymatch type of Sq with Ywn _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YBC _ _ _ x ev dst v Sq Active A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbQ _ _ _ _ _ _ A V Body)));destruct In as[<-|[]];apply Slots;cbn;tauto.
- intros site f args Check Here x body ls rt o z L Px En Body Flow.
refine(eq_trans _ Px).
pose proof(Yaa _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YA9 in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(Yb3 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
rewrite(f_equal fst Eq:memory z=memory x);reflexivity.
+exact(YgTH x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Body Flow a Slots).
+apply bool_decide_spec in Mask;subst f.
destruct En as(vs&_&Look&_);set(en:=set_locals ls(dec_clock x))in*.
destruct o as[[| | | |v|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;rewrite(proj1 Mx)in Look.
exact(Yn2 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs body ls rt Look en z ex(proj1 Mx)Body). }
assert(D:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
apply(proj2(Yxl en z ev v(proj1 Mx)(Active site x L)ltac:(lia)Body));lia.
+apply Ym0 in W.
pose proof((proj1(List.forallb_forall _ _))YgPp f W)as Quiet.
destruct(YcN _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
pose proof(YeX _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya8 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
exact(Write site f args x body ls rt v z W L Here En Body ltac:(lia)).
- destruct r;exact Good||contradiction.
Qed.
Theorem YgoC {F} main(start s t:state 64 F)ev rec lower:Ya7 s ev rec ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->mapped start ->YH ev ->w2n rec+104<=w2n ev ->lower<=clock(snd(evaluate(main,start))) -> (forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj s ->List.In f YOm ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall a,Ygo9 ev rec a ->memory z a=memory x a) ->evaluate(Yz,s)=(None,t) ->forall a,Ygo9 ev rec a ->memory t a=memory s a.
Proof.
intros St Site Fetch M Fr Gap Time Write Call a Watch.
destruct(YgoA ev rec a Fr Gap Watch)as(_&_&_&Hand&Slots&Range).
refine(proj2(YgPI 255(or_intror(or_introl eq_refl))main start s t ev rec a St Site Fetch(path_mapped _ _ _ _ M Site)Fr Gap Hand _ Call)).
intros h y r Hit Eq Eval Good.
change(reached main start opcode h)in Hit;change(evaluate(opcode,h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Hit))as End;rewrite Eval in End.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 St)).
rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s).
refine(YgoB h y ev r lower a(path_mapped _ _ _ _ M Hit)Ev Fr Slots Range _ Eval Good End).
intros site f args x body ls rt v z W L Here En Body Bound.
exact(Write h site f args x body ls rt v z Hit Eq W L Here En Body Bound a Watch).
Qed.
End QbiE.
Module QbiF.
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
Import QjI Qjc QbZP QbYR QbYy QbYI QbZV QFG QbWk QbZU QbiE Qh1 QT QU QqA Qaw Qe0 Qan QaF Qaa Qah Qm2 Qgo QQ QbM Qa9 Qbz Qn9 Qac Qai Qaq QJ Qab QY QN Qdf SiteTracker QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Lemma YgoD input ctxt initial k main start(h o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->reached main start opcode h ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->reached main start Yz o ->Yj h=Yj o ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->lower<=clock(snd(evaluate(main,start))) ->forall p,Ygo9 ev rec p ->scratchStart<=w2n p/\w2n rec<=w2n p/\ forall q x y r,reached opcode h q x ->evaluate(q,x)=(r,y) ->lower<=clock y ->YUJ q x p.
Proof.
intros D boot Sys Hit U P Site Eq(N& ((Exec&Packet&Bank&Slot) &_) &_)Time p Watch.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D) (Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))initial D)).
assert(Cut:lower<=clock o).
{ destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(Yz,o))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Ya8 _ _ _ _ _ _ _ _ Site R E)(evaluate_clock _ _ _ _ E))). }
destruct(YvP boot o lower M(Yac _ _ _ D)U P(reached_trans _ _ _ _ _ _ Sys Site)Cut)as(hp&fp&sp& (_&Fp&Sp) &_&_&_&Ord&_).
pose proof(YcS o ev rec Exec)as Low.
destruct Exec as(_& (base&cap&top&_&_&T&Le&_) &_).
rewrite Sp in T;injection T as<-.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(YgoA ev rec p Fr Gap Watch))as Above.
assert(Hi:scratchStart<=w2n p)by lia.
assert(Below:w2n sp<=w2n p)by lia.
split;[exact Hi|split;[exact Above|]].
apply(YgPz input ctxt initial k h p lower D U P(reached_trans _ _ _ _ _ _ Sys Hit)Hi).
rewrite(f_equal(@globals 64 _)Eq:globals h=globals o);exists fp,sp;auto.
Qed.
Theorem YgoE input ctxt initial k main start(o t:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz o ->eval o Yaq=Some(ValWord(n2w 255)) ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->Yzm o ev msg bs ->w2n YG<=w2n bs ->Yal bs tx ->lower<=clock(snd(evaluate(main,start))) ->Ybu o bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) -> (forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj o ->List.In f(List.map strlit["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall p,Ygo9 ev rec p ->memory z p=memory x p) ->evaluate(Yz,o)=(None,t) ->forall p,Ygo9 ev rec p ->memory t p=memory o p.
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal Last Run.
destruct(YaL _ _ _(proj1 Bo))as((Fr&Gap&_) &_).
refine(YgoC main start o t ev rec lower(proj1(proj1(proj1(proj1(proj2 Bo)))))Site Fetch Map Fr Gap Time _ Run).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound addr Watch.
destruct(YgoD input ctxt initial k main start h o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P Site Eq Bo Time addr Watch)as(High&Place&Witness).
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(Ygq o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Visit.
pose proof(Yaa _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeX _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
pose proof(Witness _ _ _ _ Into Call Bound)as Safe.
destruct Name as[<-|[<-|[<-|[<-|Other]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YgT4 y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v Mx(Ygq o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)eq_refl Call)as(_&Frame&Keep).
exact(Keep addr High).
- destruct(YVj h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(Ix&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Yi1 x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Ty.
assert(Sep:YcG bs(ev+n2w 240)%w).
{ destruct Fr as(Pf&Rf&_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Mode:Yem y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(YpS y bs pl rows n bo arr tx log builder msg fence first _ Ty Low)|now left]. }
destruct(Ygr y bs tx _(proj2(proj2 Ty))Mode)as(Tx&Bl).
exact(YgT6 y z v addr _ bs pl rows n bo arr tx log builder msg fence first Mx(proj1 Ty)Tx eq_refl High Safe Call).
- destruct(YgS6 input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key&Key&Ix&Ax& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Ax;rewrite Ax in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
pose proof(Yi1 x c bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Tc.
assert(Mode:Yem c bs tx key).
{ destruct Key as[Low|Hi];[exact(YpS c bs pl rows n bo arr tx log builder msg fence first _ Tc Low)|now left]. }
destruct(Ygr c bs tx _(proj2(proj2 Tc))Mode)as(Tx&Bl).
exact(YgT5 input ctxt initial k c z v addr bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Into) (proj1 Tc)key Tx eq_refl High Safe Call).
- destruct(destruct_move_site input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_&T&Cov&_&Keep).
exact(Keep addr High Safe).
- exact(Last h site f args x body ls rt v z Hit Eq Other At Here En Call Bound addr Watch).
Qed.
End QbiF.
Module QbiG.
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
Import QjI Qjc QbYR Qbi7 QzY Qbi0 QbZV QFG Qbi8 QdA QbZU Qb3 QbiF QbiE Qh1 QT QU Qan QaF Qaa Qm2 Qgo QQ Qa9 Qbz Qac Qai Qaq QJ Qab QY QN Qdf SiteTracker QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YgoF input ctxt initial k main start(o t:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz o ->eval o Yaq=Some(ValWord(n2w 255)) ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->YcC bs tx msg fence first o ev ->w2n YG<=w2n bs ->Yal bs tx ->lower<=clock(snd(evaluate(main,start))) ->Ybu o bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) -> (forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj o ->List.In f(List.map strlit["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall p,Ygo9 ev rec p ->memory z p=memory x p) ->evaluate(Yz,o)=(None,t) ->forall p,Ygo9 ev rec p ->memory t p=memory o p.
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal Last Run.
destruct(YaL _ _ _(proj1 Bo))as((Fr&Gap&_) &_).
refine(YgoC main start o t ev rec lower(proj1(proj1(proj1(proj1(proj2 Bo)))))Site Fetch Map Fr Gap Time _ Run).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound addr Watch.
destruct(YgoD input ctxt initial k main start h o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P Site Eq Bo Time addr Watch)as(High&Place&Witness).
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(Ygq o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Visit.
pose proof(Yaa _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeX _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
pose proof(Witness _ _ _ _ Into Call Bound)as Safe.
destruct Name as[<-|[<-|[<-|[<-|Other]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YgT4 y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v Mx(Ygq o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)eq_refl Call)as(_&Frame&Keep).
exact(Keep addr High).
- destruct(YVj h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(Ix&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Yi1 x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Ty.
assert(Sep:YcG bs(ev+n2w 240)%w).
{ destruct Fr as(Pf&Rf&_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Mode:Yem y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(YpS y bs pl rows n bo arr tx log builder msg fence first _ Ty Low)|now left]. }
destruct(Ygr y bs tx _(proj2(proj2 Ty))Mode)as(Tx&Bl).
exact(YgT6 y z v addr _ bs pl rows n bo arr tx log builder msg fence first Mx(proj1 Ty)Tx eq_refl High Safe Call).
- destruct(Ygnh input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key&Key&Ix&Ax& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Ax;rewrite Ax in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
pose proof(Yi1 x c bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Tc.
exact(Ygnx input ctxt initial k c z v addr bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Into)Mx Tc key(YgL x c bs tx msg fence first key(Ya4 x c bs tx msg fence first eq_refl)Key)eq_refl High Safe Call).
- destruct(Ygnw input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_&T&Cov&_&Keep).
exact(Keep addr High Safe).
- exact(Last h site f args x body ls rt v z Hit Eq Other At Here En Call Bound addr Watch).
Qed.
End QbiG.
Module QbiH.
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
Import QbY6 QbXC QbXE Qb3 QJD QT Qa2 Qaa Qao QfB QaG QbDT QQ Qac Qgi QJ QeC Qqv Q3o QaK QaQ QN QG.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
  Lemma YgoG {F}(s x:state 64 F)bs tx msg fence first hp owns more base len a:Ycb s x bs tx msg fence first ->Y7 s bs tx msg fence first more ->more base len ->w2n msg+176<=w2n base ->YfOk x hp bs tx msg owns a ->w2n a+8<=w2n base \/w2n base+len<=w2n a.
Proof.
intros Pre R Own Above(old&fresh&warm&L1&L2&L3&Gr&A).
destruct(YfGh x bs tx msg fence first more base len(Pre more R)Own Above)as(h&old' &fresh' &warm' &H&B1&B2&B3&Ready&Apart).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybi x hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(YhX x hp h bs _ _ _ L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(YhX x hp h tx _ _ _ L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(YhX x hp h msg _ _ _ L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
exact(Apart a A).
Qed.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Local Example emit_keys:forallb(fun key=>call_global_check key(preserves_key key 8)emitter)[strlit "bs";strlit "ts"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgoH input ctxt s0 k s en t ev rec bs tx msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start emitter en ->YH ev ->YF en ev ->YcF s ev rec ->Yko s bs tx msg fence first ev ->YgPS s en ev ->Ycb s en bs tx msg fence first ->evaluate(emitter,en)=(Some(panSem.Return ret),t) ->Ycb s t bs tx msg fence first.
Proof.
intros D start M Enter Fr Ev Packet Res(Pub&Header)Pre Run owns R.
pose proof(Pre owns R)as Tables.
pose proof Tables as(hp&_&_&_&H&Al&Max&_).
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(YgMu en t _ hp ret(or_introl eq_refl)Me H Al Max Run)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(fun key I=>YbN key _(YbK key 8)_(proj1(forallb_forall _ _)emit_keys key I)en t _(proj1 Me)Run)as Keys.
refine(Yewi en t bs tx msg fence first hp top owns Tables H Stop Align Span(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))Dom Byte _).
intros old fresh warm Bl Tr W G a A.
assert(Fz:YfOk en hp bs tx msg owns a)by(exists old,fresh,warm;auto).
pose proof(YfOl en hp bs tx msg fence first owns Tables H a Fz)as Bound.
refine(Y1o input ctxt s0 k en t ev hp ret a D M Enter Fr Ev H Max Bound _ Run).
destruct Packet as(tab&keys&nodes&ord&max&size&stride&_&_&_& (l&data&n&cap&Slot&Vec&Low&Gap&Pos&Fit&End&_) &_).
exists l,data,n,cap;rewrite Pub;split;[exact Slot|split].
- unfold Yfa;rewrite !Header by(first[exact Slot|cbn;auto]);exact Vec.
- refine(conj Low(conj Gap(conj Pos(conj Fit(conj End _))))).
destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
change(w2n hp<=scratchStart)in Max.
assert(Off:forall i,List.In i[0;8;16] ->w2n(l+n2w i)%w=w2n l+i).
{ intros i In;apply Yo;change(dimword 64)with 18446744073709551616;cbn in In;intuition lia. }
intros p[->| ->].
+intros[(i&In& ->)|Inside];[rewrite Off in Bound by exact In;lia|].
assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Res l data cap Slot(proj1 Vec)(proj2(proj2 Vec))Small ltac:(lia))as(Above&more&Rt&O).
destruct(YgoG s en bs tx msg fence first hp owns more data _ a Pre Rt O Above Fz);lia.
+assert(Top:w2n(ev+n2w 88)%w=w2n ev+88)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
intros[(i&In&E)|Inside];[apply(f_equal w2n)in E;rewrite Off in E by exact In;cbn in In;intuition lia|lia].
Qed.
End QbiH.
Module QbiI.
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
Import QbY9 QbZ5 QAV Qb3 QbiH QYG QIr Qey Qcj QZ QT QU QG3 Q4D QbAR QDE QD7 Qck Qv8 Qaa Qao QfB QaG QzL QbDT QQ QjA Qac Qbm Qaq QJ QeC Qma Q3o QN QCE Qjq SiteTracker Qc2 QiF Qae Qak Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YgoI {F}(s x:state 64 F)h X ev rec tail bs tx msg fence first hp tab ok on oo oc size stride a:Ycx s bs tx msg fence first((ev,rec)::tail) ->Yn s hp ->Yl s ev 136=Word tab ->Ysh tab ok on oo ev stride oc ->Ynq s tab ok on oo oc size stride ->w2n a+8<=scratchStart ->Ycb s x bs tx msg fence first ->YfOk x h bs tx msg X a ->YNz s tab stride a.
Proof.
intros(owns&Rt&Res)Ptr Pub(Lo&ON&NK&KT&_)R Low Prev Watch keys nodes ord cap K N O C Small.
pose proof R as(keys' &nodes' &ord' &pos&next&root&tag&cap' & (O' &Head&Lay&Rs) &KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place).
pose proof Lay as(_&_&_&_&_&_&_&_&Ks&Ns&_&Os).
assert(V80:Yl s tab 80=panSem.Word(n2w cap'))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in*;lia);subst cap.
rewrite(proj2 Ks)in K;injection K as<-.
rewrite(proj2 Ns)in N;injection N as<-.
rewrite(proj2 Os)in O;injection O as<-.
change(w2n Yy)with scratchStart in*.
destruct Place as[(Ek&En&Eo&Ec&Hn&_)|(Sk&KE&NO&top&Pt&End&Limit)].
- subst ok on oo oc;unfold YtG;repeat split;left;lia.
- change(w2n top<=scratchStart)in Limit.
pose proof(Ydf s hp top Ptr Pt)as Id;subst top.
assert(Seg:YeO s ev keys'(w2n ord'+(cap'+1)*8-w2n keys')).
{ exists tab,keys',nodes',ord',cap'.
refine(conj Pub(conj(proj2 Ks)(conj(proj2 Ns)(conj(proj2 Os)(conj V80(conj Cb(conj _(conj eq_refl _))))))));lia. }
destruct(Res ev rec(or_introl eq_refl)_ _ Seg)as(Own&Above).
assert(Outside:w2n a+8<=w2n keys' \/w2n ord'+(cap'+1)*8<=w2n a).
{ destruct(YgoG s x bs tx msg fence first h X owns keys' _ a Prev Rt Own Above Watch);[left|right];lia. }
unfold YtG;repeat split;lia.
Qed.
Theorem YgoJ {F}(s x t:state 64 F)ev rec tail bs tx msg fence first hp tab ok on oo oc size stride key value ret:Ycx s bs tx msg fence first((ev,rec)::tail) ->Yn s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->Yl s ev 136=Word tab ->Ysh tab ok on oo ev stride oc ->Ynq s tab ok on oo oc size stride ->w2n rec+104<=w2n oo ->covered_step s x tx msg ->memaddrs x=memaddrs s -> (forall a,YSq s tab a ->memory x a=memory s a) ->mapped x ->YgH x ->Ya x(strlit "t")tab ->Ya x(strlit "key")key ->FLOOKUP(locals x)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,x)=(Some(panSem.Return ret),t) -> (Ycb s x bs tx msg fence first ->Ycb s t bs tx msg fence first) /\ (forall p,scratchStart<=w2n p ->(w2n p+8<=w2n rec+104 \/w2n ev<=w2n p) ->memory t p=memory x p).
Proof.
intros Res H Msg Tx Pub Order R BoundRec Step Dom Keep M(h&P&Lo&Max&A)T K V Run.
destruct(Step hp H)as(z&Z&Le&Cover).
pose proof(Ydf x h z P Z)as Id;subst z.
assert(Rx:Ynq x tab ok on oo oc size stride).
{ apply(YVb s x tab ok on oo oc size stride R Dom);[|exact Keep].
intros low(q&Q&Bound&_);pose proof(Ydf s hp q H Q)as Eq;subst q.
exists h;exact(conj P(conj(N.le_trans _ _ _ Bound Le)Max)). }
split.
2:{ intros p High Band.
refine(Yf5s x t tab ok on oo key p oc size stride value ret Rx M T K V Run High _).
destruct Order as(Floor&O&N&Kt&Tab);unfold YFc,YtG;lia. }
destruct(YHF(w2n h)x t _ M(ex_intro _ h(conj P(conj(N.le_refl _)Max)))Run Logic.I)as(top&Pt&More&Cap).
destruct(Y0J x t _ M(ex_intro _ h(conj P A))Run Logic.I)as(q&Q&Al);rewrite Pt in Q;injection Q as<-.
intros Pre owns R0.
pose proof(Pre owns R0)as Tables.
pose proof(YDj x t ret M Run)as Keys.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
refine(Yewi x t bs tx msg fence first h top owns Tables P Pt Al(conj More Cap) (Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))D Byte _).
intros old fresh warm Bl Tr W G a A0.
assert(Fz:YfOk x h bs tx msg owns a)by(exists old,fresh,warm;auto).
pose proof(YfOl x h bs tx msg fence first owns Tables P a Fz)as Bound.
apply(Yf7U x t tab ok on oo key a oc size stride value ret Rx M T K V Run).
- exists h;exact(conj P(conj Bound Max)).
- assert(Hd:forall off,off<88 ->Yl x tab off=Yl s tab off).
{ intros off Small;unfold Yl;apply Keep;left.
pose proof Order as(_&_&_&_&Room);pose proof(w2n_lt ev).
rewrite Yo by lia;lia. }
intros keys nodes ord cap A1 A2 A3 A4 Small.
rewrite Hd in A1,A2,A3,A4 by lia.
exact(YgoI s x h owns ev rec tail bs tx msg fence first hp tab ok on oo oc size stride a Res H Pub Order R(N.le_trans _ _ _ Bound Max)Pre Fz keys nodes ord cap A1 A2 A3 A4 Small).
Qed.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YgoK {F}(s h x t:state 64 F)ev rec tail bs tx msg fence first hp site args body ls rt ret:mapped h ->YF h ev ->YH ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yn s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->YcF s ev rec ->covered_step s x tx msg ->memaddrs x=memaddrs s -> (forall tab,Yl s ev 136=Word tab ->forall a,Yy1 s tab ev a ->memory x a=memory s a) ->YgH x ->lreach opcode h site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) -> (Ycb s x bs tx msg fence first ->Ycb s t bs tx msg fence first) /\ (forall p,scratchStart<=w2n p ->(w2n p+8<=w2n rec+104 \/w2n ev<=w2n p) ->memory t p=memory x p).
Proof.
intros M Ev Fr Res H Msg Tx(tab&ok&on&oo&oc&size&stride&Pub&R&Order&_&BoundRec&_)Step Dom Keep Heap At Here(vs&Args&Look&Tick)Run.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(YpD _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Yv8 At))Ev)as Eu.
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(Y2K _ _ _ Look)as(d&key&val& -> &T&K&V).
pose proof(Yf2 _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qey.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w& [= <-] &Arg).
assert(Slot:Yl x ev 136=Word tab).
{ unfold Yl;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(YgZ 136)=Some(ValWord d))in Arg.
rewrite(Ye4 x ev 136 tab Eu(Ycn x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as<-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YHg s x y tx msg Step(YOi x y tx msg eq_refl eq_refl eq_refl))as Sy.
destruct(YgoJ s y t ev rec tail bs tx msg fence first hp tab ok on oo oc size stride key(Word val)ret Res H Msg Tx Pub Order R BoundRec Sy Dom(fun a D=>Keep tab Pub a(or_intror(or_intror D)))Mu Heap T K V Run)as(Pres&Words).
split;[|exact Words].
intro Pre;exact(Pres(Yfc s x y _ _ _ _ _ Pre(Ya4 x y _ _ _ _ _ eq_refl))).
Qed.
End QbiI.
Module QbiJ.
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
Import QjI Qjc QAV QbYR Qbi7 Qbi0 QbZ1 QbYF QbYJ Qb8R QFG QbiD Qbi9 QbiB QbiG QdA QbZZ QFl QbZa Qb3 QJD QbiI QbiE QbiH QbgW Qbhc Qbhe QDp Qro Qh1 Qas QZ QT Qag QU Qe0 Qck Qan QaF Qaa QfB QaG Qah Qm2 Qgo QaU QQ Qa9 Qbz Qac Qai Qaq QJ QaV Qab QY Qnl QN Qdf SiteTracker QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YgoL input ctxt initial k main start(o t:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz o ->eval o Yaq=Some(ValWord(n2w 255)) ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->YcC bs tx msg fence first o ev ->w2n YG<=w2n bs ->Yal bs tx ->lower<=clock(snd(evaluate(main,start))) ->Ybu o bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) -> (forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj o ->List.In f(List.map strlit["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ycb o x bs tx msg fence first ->Ycb o z bs tx msg fence first) ->evaluate(Yz,o)=(None,t) ->Qbhc.Y2e o t bs pl rows n bo arr tx log builder msg fence first/\YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec).
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal Last Run.
destruct(YaL _ _ _(proj1 Bo))as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj2 Bo)))as X.
pose proof(proj1(proj1 X))as Stack.
assert(Body:forall h y r,reached main start opcode h ->Yj h=Yj o ->evaluate(opcode,h)=(r,y) ->Yah r ->Ycb o y bs tx msg fence first).
{ intros h out r Hit Eq Eval Good.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Hit))as End;rewrite Eval in End.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals o);exact(proj1 Stack)).
refine(YgPq h out ev(fun u=>Ycb o u bs tx msg fence first)r lower(path_mapped _ _ _ _ Map Hit)Ev Fr _ _(Ya4 o h _ _ _ _ _ Eq)Eval Good End).
- intros x z Mx(G&Dm&Byte&W)Pre owns Rt.
exact(Yje x z bs tx msg fence first owns(Pre owns Rt)Dm Byte(fun key _=>f_equal(fun gs=>FLOOKUP gs key)G)W).
- intros site f args x body ls rt v z Name At Here Prev En Call Bound.
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(Ygq o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Visit.
pose proof(Yaa _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeX _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
destruct Name as[<-|[<-|[<-|[<-|Other]]]].
5:{ exact(Last h site f args x body ls rt v z Hit Eq Other At Here En Call Bound Prev). }
3:{ destruct(Ygni input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(Pass&_).
intros owns Rt;exact(Pass owns(Prev owns Rt)). }
all:enough(Rel:YsS x z bs tx msg fence first)by(intros owns Rt;exact(proj1(Rel owns(Prev owns Rt)))).
+destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
refine(Yq2 x y z _ _ _ _ _(YwG x y _ _ _ _ _ eq_refl)_).
exact(YgTC y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v Mx(Ygq o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)eq_refl Call).
+destruct(YVj h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(Ix&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Yi1 x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Ty.
assert(Sep:YcG bs(ev+n2w 240)%w).
{ destruct Fr as(Pf&Rf&_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Mode:Yem y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(YpS y bs pl rows n bo arr tx log builder msg fence first _ Ty Low)|now left]. }
destruct(Ygr y bs tx _(proj2(proj2 Ty))Mode)as(Tx&Bl).
refine(Yq2 x y z _ _ _ _ _(YwG x y _ _ _ _ _ eq_refl)_).
exact(YgTB input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Tx Bl eq_refl(proj1 Ty)).
+destruct(Ygnw input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_&T&Cov&_&Keep).
exact(proj2 Cov).
}
refine(Ygn3 255(or_intror(or_introl eq_refl))main start o t ev rec bs pl rows n bo arr tx log builder msg fence first Stack Site Fetch(path_mapped _ _ _ _ Map Site)Fr Gap(YcS o ev rec(proj1 X))_ Run).
intros h y r Hit Eq Eval Good _;exact(Body h y r Hit Eq Eval Good).
Qed.
Theorem YgoM input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->YcC bs tx msg fence first s ev ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ysd msg tx s ->Ygm s tx ->Yko s bs tx msg fence first ev ->evaluate(Yz,s)=(None,t) ->Y2e s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ (forall p,Ygo9 ev rec p ->memory t p=memory s p).
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run.
destruct(YfyT base s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
pose proof(YcS s ev rec(proj1(proj1(proj1(proj2 B)))))as Low.
assert(Last:forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj s ->List.In f(List.map strlit["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z -> (Ycb s x bs tx msg fence first ->Ycb s z bs tx msg fence first) /\ (forall p,Ygo9 ev rec p ->memory z p=memory x p)).
{
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcF s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaL _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(YLc input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDS h x site args At Here))as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YG8 s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yaa _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeX _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yv8 Trail))Eh)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
split.
+intro Pre;exact(YgoH input ctxt initial k s y z ev rec bs tx msg fence first v D M0(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header(Yfc s x y _ _ _ _ _ Pre(Ya4 x y _ _ _ _ _ eq_refl))Call).
+intros p Watch.
destruct(YgoA ev rec p Fr Gap Watch)as(Above&Band&W&_).
destruct(proj1(proj1(Prefix _(or_introl(or_introl eq_refl)))))as(top&_&_&_&Ptr&_&Hi&_).
refine(YgPs input ctxt initial k y z ev top v p D M0(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))Fr Ex Ptr Hi(or_intror(N.le_trans _ _ _ Low Above))_ Call).
destruct Header as(Pub&Head).
destruct(Ygjf s y ev rec l(Ygje s ev rec Fr Low Packet)Slot(eq_trans Pub Slot) (Head l Slot))as(q&d&n0&cap&A&V&F&G&Pos&Fit&End&Clear).
exists q,d,n0,cap;refine(conj A(conj V(conj F(conj G(conj Pos(conj Fit(conj End _))))))).
intros a0[->| ->];apply Clear;[exact W|right].
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(Ygo5 input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log(fun h' mid H E Path=>Y2o input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgoK s h x z ev rec tail bs tx msg fence first hp site args body ls rt v Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(Keep&Words).
split;[exact Keep|intros p Watch].
destruct(YgoA ev rec p Fr Gap Watch)as(Above&Band&_);apply Words;lia.
}
destruct(YgoL input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys U P M Site Fetch B Loc Floor Order Time Init Journal(fun h site f args x body ls rt v z H E N A C I R T=>proj1(Last h site f args x body ls rt v z H E N A C I R T))Run)as(Pres&Act&Cur).
refine(conj Pres(conj Act(conj Cur _))).
exact(YgoF input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys U P M Site Fetch B Loc Floor Order Time Init Journal(fun h site f args x body ls rt v z H E N A C I R T=>proj2(Last h site f args x body ls rt v z H E N A C I R T))Run).
Qed.
End QbiJ.
Module QbiK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb8R Qpo QmI QbiD QbiJ Qbfu Q8s Qbbn QDp Qas QT Qan QaF Qaa QaG Qah Qzy Qos QsY QQ Qbd Qac Qai QJ QY QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YgoN input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Ysd msg tx s ->log_ready s bs tx msg fence first ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yfj bs pl rows n bo arr tx log builder msg fence first t ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfj bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->Ye2 bs tx msg fence first s ->Ye2 bs tx msg fence first t.
Proof.
intros D start main builder Root Site U P Time Floor Orders Res Layout Post(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved.
pose proof Saved as(Loc&Marks&_).
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YgoM input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower D Root U P Ms Site Fetch(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev)Order Floor Time Layout Orders Marks(Res ev Ev)Call)as(Pres&Et&Ct&Keep).
destruct(Ygo8 input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower D Root U P Ms Site Fetch(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev)Order Floor Time Layout Orders Marks(Res ev Ev)Call)as((Msg&Mark) &_&Slot&High).
destruct Post as(_& (et&rt&atab&ktab&_&_&_&Stt&Tables&_&Links) &_).
pose proof Stt as(Epost&Cpost&_).
unfold YF in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
rewrite Ct in Cpost;injection Cpost as Eq;subst rt.
refine(Yghf s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))N(proj1(proj2(proj1(proj2 X))))Stt _(Pres Tables)_ _ Slot Mark Saved).
- intros a([(i&I& ->)|HiA] &Diff);[|exact(High _ HiA)].
apply Keep;split;[left;exists i;split;[lia|reflexivity]|exact Diff].
- intros i I;destruct I as[<-|I];[exact Msg|].
refine(YXu s t ev msg(proj2(proj2 L))Links _ i ltac:(cbn in I;lia)).
intros j H;apply Keep;split.
+right;destruct H as[->| ->];auto.
+intro Q;apply(f_equal w2n)in Q;destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite !Yo in Q by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i Choice;apply Keep;split;[left;exists i;split;[lia|reflexivity]|exact(proj2(proj2(YBl ev rec i Fr Gap Choice)))].
Qed.
End QbiK.
Module QbiL.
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
Import Qqq Qpo QeQ Qep QbRv QmI QeO QbgV Qbfu QbgX Qbgw Qbbn QDp QbWT QcI Qas QT Qan QaF FrameIterationWork Qa4 QbT Qam Qah Qcm QaE Qos Qbq QaR QQ QaH Qb6 Qai QJ Qab QY QN QG Qay Qar.
Import Qbh1 QdJ QYJ Qbh6 QbhR Qui QbbL QnO Qd3 Qbhw QbiK Qb8R.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YgoO(op:word 8):Prop:=List.In(w2n op)YfS/\~160<=w2n op<=164/\ ~((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60).
  Lemma YgoP(op:word 8):YgoO op ->w2n op<>93 ->w2n op<>71 ->w2n op<>84 ->w2n op<>85 ->w2n op<>255 ->List.In(w2n op)[240;241;242;244;245;250].
Proof.
intros(In&Logs&Accounts)No Balance Sload Sstore Destruct.
unfold YfS in In.
repeat destruct In as[Eq|In];try contradiction;rewrite<-Eq in*;cbn[List.In];first[tauto|lia].
Qed.
Section Writers.
Context(bs tx msg fence first:word 64).
Local Abbreviation Live:=(Ye2 bs tx msg fence first).
Definition YgoQ(head:S)hi lo:Prop:=exists x y pc(op:word 8)u,let en:=Ybj(YaX(dec_clock x))pc in Qbq.driver_prefix head x/\Yan Yar x=true/\ evaluate(YR,dec_clock x)=(None,y) /\Yan Yar y=true/\ lo<=clock y/\clock y<clock x/\clock x<=hi/\Live(dec_clock x) /\~Live y/\ eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc/\eval en Yaq=Some(ValWord(w2w op)) /\ reached YR(dec_clock x)Yz en/\evaluate(Yz,en)=(None,u) /\ Yj y=Yj u/\YgWx en op/\List.In(w2n op)[240;241;242;244;245;250].
Lemma YgoR input ctxt s0 k sys head cut hi lower pl rows n bo arr log buf address lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log -> (forall en,reached QG.entry_call start Yb8 en ->cut<=clock en ->YZ en) ->Yrc head cut -> (forall z,Qbq.driver_prefix head z ->Yan Yar z=true ->cut<=clock z ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo z/\ YbZ start z/\Yfj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock z)) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs -> (forall p v,reached driver head p v ->FLOOKUP(globals v)Yeu=Some(ValWord kb)) -> (forall z,Qbq.driver_prefix head z ->cut<clock z ->Yb7 z tx/\ log_ready z bs tx msg fence first/\storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb) ->w2n YG<=w2n pl ->Ybd start pl -> (forall z,Qbq.driver_prefix head z ->cut<clock z ->YbG z msg/\YgVo(dec_clock z)bs pl rows n bo arr tx log buf address msg fence first) ->YglP bs tx msg fence first head hi cut ->YgoQ head hi cut.
Proof.
intros D start main Sys Route U P Time Floor Before After Key Arena Credit Past Kpl PL Stable Earlier SP Nib Storage(x&y&pc&op&u&Path&On&Run&Next&Low&Less&High&Old&Bad&Pc&Fetch&At&Call&End&Long&Bytes).
exists x,y,pc,op,u.
refine(conj Path(conj On(conj Run(conj Next(conj Low(conj Less(conj High(conj Old(conj Bad(conj Pc(conj Fetch(conj At(conj Call(conj End(conj Long _))))))))))))))).
set(en:=Ybj(YaX(dec_clock x))pc)in*.
destruct(Past x Path On ltac:(lia))as(Sep&Bank&J).
destruct(Earlier x Path ltac:(lia))as(Fields&Logs&Layout).
pose proof(Yt9 start x en eq_refl ltac:(change(clock x-1<=clock x);lia)Bank)as Bn.
pose proof(YA0 start start x en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl Bn Sep)as Here.
pose proof(Yog bs tx msg fence first(dec_clock x)en eq_refl Old)as Init.
assert(Stop:~Live u)by(intro K;exact(Bad(Yog bs tx msg fence first u y End K))).
pose proof(reached_trans _ _ _ _ _ _ Route(Ycl head x Path))as Loop.
destruct(Yfe x On)as(w&Enter&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(reached_trans _ _ _ _ _ _ Iter At)as Site.
pose proof(proj1(YrF x en(Credit x Path On ltac:(lia))eq_refl))as Copy.
pose proof(YpO bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl J)as Joint.
pose proof(proj2(proj2(Past y(Qbq.prefix_next head x y Path On Run)Next Low)))as AfterHead.
pose proof(YpO bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock y)u(eq_sym End)AfterHead)as Post.
apply(YgoP op).
6:{ intro Hit;apply Stop;unfold w2w in Fetch;rewrite Hit in Fetch.
exact(YgoN input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D Sys Site U P Time Floor(Y8y msg tx x en eq_refl(conj(proj1(Storage x Path ltac:(lia)))Fields)) (fun e A=>Ys3 x en bs tx msg fence first e eq_refl(Logs e A)) (YjO start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)Post Here Joint Fetch Call Init). }
5:{ intro Hit;apply Stop;unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(Storage x Path ltac:(lia))as(_&origin&cell&dir&floor&packet&stop&State&Bounds).
refine(Ygna input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D Copy Sys Site U P Time SP Nib Key _ After(Stable _ _(Ycl head x Path))Kpl PL(YjO start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)Post Here Joint Fetch Call Init).
exists origin,cell,dir,floor,packet,stop.
exact(conj(Ycv origin bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(dec_clock x)en eq_refl State)Bounds). }
4:{ intro Hit;apply Stop;unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(Storage x Path ltac:(lia))as(Warm&origin&cell&dir&floor&packet&stop&State&Bounds).
refine(YgmU input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D Copy Sys Site U P Time SP Nib Key Warm _ After Fields(Stable _ _(Ycl head x Path))Kpl PL(YjO start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)Post Here Joint Fetch Call Init).
exists origin,cell,dir,floor,packet,stop.
exact(conj(Ycv origin bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(dec_clock x)en eq_refl State)Bounds). }
3:{ intro Hit;apply Stop;unfold w2w in Fetch;rewrite Hit in Fetch.
exact(Ygld input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo D Sys Site U P Time Floor Fields Post Here Joint Fetch Call Init). }
2:{ intro Hit;apply Stop.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
exact(YglW input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D Copy Sys Site U P Cut After Fields(Stable _ _(Ycl head x Path))Kpl PL(YjO start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)Post Here Joint Fetch Call Init). }
split;[exact Bytes|];split.
- intro Hit;apply Stop.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
exact(Ygjl start en u bs pl rows n bo arr tx log buf address msg fence first lo op M(reached_trans _ _ _ _ _ _ Sys Site) (Arena x(reached_trans _ _ _ _ _ _ Sys Loop)ltac:(lia)) (fun e A=>Ys3 x en bs tx msg fence first e eq_refl(Logs e A))Here Bn Copy Hit Fetch Call Init).
- change(eval en Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
intros[Acc|Ext];apply Stop.
+exact(Ygjb input ctxt s0 k sys en u(w2n op)lower bs pl rows n bo arr tx log buf address msg fence first lo kb D Acc Sys Site U P Time Floor Before After Key Here Joint(YjO start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)Fetch Call Init).
+rewrite Ext in Fetch.
exact(Ygjc input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo D Copy Sys Site U P Time Floor Before After Key Here Joint Fetch Call Init).
Qed.
End Writers.
End QbiL.
Module QbiM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import QOz QOA QUO QdZ Qe0 QdU QaF Qaa QfB QVj Qxe Qfs QQ Qbz Qbd QwD QAt Qb5 QJ QN QG Qkj.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YgoS {F} conditional(a out:state 64 F)root stack ev rec tail l:eval a Yaq=Some(ValWord(n2w(YGK conditional))) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->evaluate(Yz,a)=(None,out) ->forall x,Yev a ev x ->memory out x=memory a x.
Proof.
intros Fetch M N Live Call.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcS a ev rec Sx)as Low.
pose proof Ps as(Act&Tl&_).
pose proof Act as(tab0&k0&n0&o0&c0&z0&st0&_&R0&_).
destruct(ready_heap a tab0 k0 n0 o0 c0 z0 st0 R0)as(hp&Hp&Hi).
set(op:=(n2w(YGK conditional)):word 8).
assert(Fop:eval a Yaq=Some(ValWord(w2w op)))by(destruct conditional;exact Fetch).
assert(Pr:Yfd a op)by(left;right;right;right;right;left;exists conditional;destruct conditional;reflexivity).
destruct(YGU a out ev rec hp op Pr Fop M Fe Low Gap(proj1 Sx)Hp Hi Call)as(_&Keys&Wlow).
pose proof(YfJn conditional a out ev rec Fetch M Fe Gap Sx Call)as(_&Obs).
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B&S&C&Size&Limit&Lw&Fit&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YuS a ev x).
{ intros x X b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;exact X. }
  assert(Kc:forall x,(w2n x+8<=scratchStart \/(w2n rec+104<=w2n x/\w2n x<w2n ev) \/x=(ev+n2w 88)%w \/x=(ev+n2w 136)%w) ->YuS a ev x ->memory out x=memory a x).
{ intros x X Bx.
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;destruct X as[X|[X|[X|X]]]; [rewrite Off in X by(cbn in I;intuition lia);lia|rewrite Off in X by(cbn in I;intuition lia);lia| |];apply(f_equal(@w2n 64))in X;rewrite !Off in X by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Nr:x<>(rec+n2w 32)%w).
{ intro E;subst x;destruct X as[X|[X|[X|X]]];[rewrite R32 in X;lia|rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
apply(YfKt conditional a out ev rec x Fetch M Fe Gap).
- split;[destruct X as[X|[X|[X|X]]];[left;exact X|right;exact(proj1 X)|right;subst x;rewrite Off by lia;lia|right;subst x;rewrite Off by lia;lia]|].
intros i I;apply Ne;cbn in I|-*;intuition.
- apply Ne;cbn;tauto.
- split;[intros i I;apply Ne;cbn in I|-*;intuition|exact Nr].
- exact(conj Sx(conj Bx eq_refl)).
- exact Call. }
intros x A.
pose proof(YTI a ev rec base(w2n cap)hp(Yfh a ev rec Act)Fe Hp Lw Fit ltac:(destruct(Pl base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
apply Kc;[|exact(Ba x Bm)].
destruct(Yf8x a ev rec hp x(Yfh a ev rec Act)Fe Hp A)as[X|[X|[->| ->]]];auto.
Qed.
Theorem YgoT input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(n2w 53)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->evaluate(Yz,a)=(None,out) ->forall x,Yev a ev x ->memory out x=memory a x.
Proof.
intros D start Site Fetch M N Live Call.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcS a ev rec Sx)as Low.
destruct calldata_nullary_route as(R&Fn).
pose proof Ps as(Act&Tl&_).
pose proof Act as(tab0&k0&n0&o0&c0&z0&st0&_&R0&_).
destruct(ready_heap a tab0 k0 n0 o0 c0 z0 st0 R0)as(hp&Hp&Hi).
set(op:=(n2w 53):word 8).
assert(Fop:eval a Yaq=Some(ValWord(w2w op)))by exact Fetch.
assert(Pr:Yfd a op)by(left;right;right;right;left;reflexivity).
destruct(YGU a out ev rec hp op Pr Fop M Fe Low Gap(proj1 Sx)Hp Hi Call)as(_&Keys&Wlow).
pose proof(proj2(YfKm input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call))as Obs.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B&S&C&Size&Limit&Lw&Fit&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YuS a ev x).
{ intros x X b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;exact X. }
assert(Kc:forall x,((w2n rec+104<=w2n x/\w2n x<w2n ev/\scratchStart<=w2n x) \/x=(ev+n2w 88)%w \/x=(ev+n2w 136)%w) ->YuS a ev x ->memory out x=memory a x).
{ intros x X Bx.
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;destruct X as[X|[X|X]]; [rewrite Off in X by(cbn in I;intuition lia);lia| |];apply(f_equal(@w2n 64))in X;rewrite !Off in X by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Nr:x<>(rec+n2w 32)%w).
{ intro E;subst x;destruct X as[X|[X|X]];[rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
assert(Sa:scratchStart<=w2n x)by(destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]).
assert(Cls:YmS ev rec x).
{ split;[right;destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]|].
intros i I;apply Ne;cbn in I|-*;intuition. }
assert(Hd:Ye9 ev rec x)by(split;[intros i I;apply Ne;cbn in I;repeat destruct I as[<-|I];cbn;tauto|exact Nr]).
exact(YfLH input ctxt s0 k a out ev rec _ _ _ x D R Fn(YfLG input ctxt s0 k ev rec x(memory a x)D Fe Gap Cls Sa)Site Fetch M Fe Gap Hd(conj Sx(conj Bx eq_refl))Call). }
intros x A.
destruct(YzO a ev rec hp x(Yfh a ev rec Act)Fe Hp A)as[X|X];[exact(Wlow x X)|].
pose proof(YTI a ev rec base(w2n cap)hp(Yfh a ev rec Act)Fe Hp Lw Fit ltac:(destruct(Pl base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
exact(Kc x X(Ba x Bm)).
Qed.
End QbiM.
Module QbiN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhU Qbas QbWY QbWX QbRu Qbau Qag Ql9 Qe0 QdU QaF FrameIterationWork Qa4 QaE Qbq QaR QQ Qbz Qbd Qb5 QCR QbD5 Qma QN Qae.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Import Parameters.
Import SourceSemantics.
Import Qbat.
Section Bank.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YgoU(s t:state 64 F)ev rec tail root stack l(op:word 8):w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yq0(w2n op)=true ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->evaluate(Yz,s)=(None,t) ->Good s ->Good t.
Proof.
intros Before After Check Fetch M N X Run Head.
pose proof(proj1 X)as Exec.
pose proof(proj1(proj1 Exec))as Ev.
pose proof(proj2(proj1 Head)ev Ev)as(prior& (rn&L&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec Exec)as Low.
destruct(YGU s t ev rec hp op(or_introl(YfKp op Check))Fetch M Fr Low Gap(proj1 Exec)H Max Run)as(_&K&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(xinv_extended_bank_byteLog s s t root stack ev rec tail l hp(w2n op)Check Fetch M N H Max(conj X(logFields_refl s ev))Run)as(Y&_&_&Logs).
destruct(xinv_extended_bank_byteQ(YeO s ev)s t root stack ev rec tail l hp(w2n op)Check Fetch M N H Max(conj X(fun b len R=>R))Run)as(_&Del).
refine(YgV6 s t ev hp hp bs pl rows n bo arr tx log buf address msg fence first lo Head Ev(proj1(proj1(proj1 Y)))_ Logs _(Yg9B s t op Check M Fetch Run)_(or_intror eq_refl)Before After).
- intros b len[S|(header&cap&Slot&Data&Size&Rest)];[left;exact(Del b len S)|].
destruct(Logs header b cap Slot Data Size)as(P&R&C).
right;exists header,cap;exact(conj P(conj R(conj C Rest))).
- constructor;[exact H|unfold Yn;rewrite K by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact D|exact B|exact W].
- exact(Yap _ _(proj1 ws_pointer_after_init) (Yz,s) (proj1 M)eq_refl _ _ Run).
Qed.
End Bank.
End QbiN.
Module QbiO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QhU QbiN Qbas QbWY QbWX QN4 QmI QbSS Q94 QUO QZ Qag Ql9 Qe0 QdU QaF Qaa Qcp FrameIterationWork Qa4 QbT QfB Qam QaG Qcm QaE Qbq QaR QQ Qbz Qbd QwD Qac Qaz Qb5 QsB QTm QN Q8V Qgp Qap Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Section Short.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YgoV(en out:state 64 F)root stack ev rec tail l(op:word 8):w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (YsF en op \/Yss en op) ->eval en Yaq=Some(ValWord(w2w op)) ->mapped en ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->evaluate(Yz,en)=(None,out) ->Good en ->Good out.
Proof.
intros Before After Short Fetch M N Live Call Head.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof Ps as(Act&Tl&_).
pose proof(YcS en ev rec Sx)as Low.
pose proof(proj1(proj1 Sx))as Ev.
pose proof(proj2(proj1 Head)ev Ev)as(prior& (rn&L&_&_&_&_& (hp&old&fresh&warm&Hp&Al&Hi&_) &_) &_).
change(w2n hp<=scratchStart)in Hi.
destruct(YfeS en out ev rec op Short Fetch M Fe Gap(proj1 Sx)Call)as(J&Cells).
assert(Foot:(forall k,List.In k Yjb ->FLOOKUP(globals out)k=FLOOKUP(globals en)k) /\ forall a,w2n a+8<=scratchStart ->memory out a=memory en a).
{ destruct Short as[E|S].
- exact(proj2(Yeqy en out ev rec op E Fetch M Fe Low Gap(proj1 Sx)Call)).
- exact(proj2(Yeqr en out ev rec op S Fetch M Fe Low Gap(proj1 Sx)Call)). }
destruct Foot as(Keys&W).
assert(Fields:forall i,i=8 \/i=88 \/i=136 \/i=232 ->Yl out ev i=Yl en ev i).
{ intros i I;destruct(YgAx ev rec i Fe Gap I);now apply Cells. }
assert(Bank:YdO en out ev rec).
{ destruct Short as[E|(other&Active&Test)].
- exact(YfeQ en out ev rec op E Fetch M Fe Gap Sx Call).
- unfold YF in Active;rewrite(proj1(proj1 Sx))in Active;injection Active as<-.
exact(Yg2K en out ev rec op M Fe Gap Sx Test Fetch Call). }
destruct Bank as(Wo&Obs).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
assert(Own:forall a,Yev en ev a ->memory out a=memory en a).
{ intros a A;destruct(YzO en ev rec hp a(Yfh en ev rec Act)Fe Hp A)as[X|X].
- apply W;lia.
- destruct(YfLi ev rec a Fe Low Gap X)as(_&Hd&_).
destruct X as[(_&Lt&_)|[->| ->]];[|apply Fields;auto|apply Fields;auto].
apply Cells;[split;[|lia]|exact Hd].
intro E;subst a;rewrite Yo in Lt by(pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia. }
refine(YgV6 en out ev hp hp bs pl rows n bo arr tx log buf address msg fence first lo Head Ev(proj1(proj1 Wo)) (YgV5 en out ev rec Act Own)_ _ J _(or_intror eq_refl)Before After).
- intros header data cap Slot Data Size.
rewrite Fields in Slot by auto.
unfold Yl in Data,Size.
rewrite Own in Data by(right;exists header;split;[exact Slot|exists 0;cbn;auto]).
rewrite Own in Size by(right;exists header;split;[exact Slot|exists 16;cbn;auto]).
exact(conj Slot(conj Data Size)).
- constructor;[exact Hp|unfold Yn;rewrite Keys by(cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Hi)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Be|intros a Bound;apply W;lia].
- exact(Yap _ _(proj1 ws_pointer_after_init) (Yz,en) (proj1 M)eq_refl _ _ Call).
Qed.
Definition log_pending(s t:state 64 F)j:Prop:=YbH s t j \/ ~YbH s t j/\exists pc(b:word 8),eval s(Ybb(strlit "ev")0)=Some pc/\ eval(Ybj(YaX s)pc)Yaq=Some(ValWord(w2w b)) /\ List.In(w2n b)YfT1/\~YsF s b/\~Yss s b.
Definition YgoW(head:state 64 F)cut(C:state 64 F->Prop):Prop:=exists x y j,Qbq.driver_prefix head x/\Yan Yar x=true/\ evaluate(YR,dec_clock x)=(None,y) /\Yan Yar y=true/\ cut<=clock y/\C x/\Good(dec_clock x) /\~Good y/\ source_work YE YR(dec_clock x)=Some j/\log_pending(dec_clock x)y j.
Lemma YgoX(start head:state 64 F)lower cut(C:state 64 F->Prop):mapped head ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->lower<cut -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->lower<clock x ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x) ->YgLX bs pl rows n bo arr tx log buf address msg fence first lo head cut C ->YgoW head cut C.
Proof.
intros M Before After Lt Past Loss.
destruct Loss as(x&y&P&On&Run&Next&Bound&Layout&H&Bad).
destruct(YaC YE YR(dec_clock x))as(j&W).
exists x,y,j;refine(conj P(conj On(conj Run(conj Next(conj Bound(conj Layout(conj H(conj Bad(conj W _))))))))).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(YXv start bs pl rows n bo arr tx log buf address msg fence first lo x(Past x P On ltac:(lia)))as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &_) &_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
assert(Mx:mapped(dec_clock x))by exact(path_mapped _ _ _ _ M(Ycl head x P)).
destruct(YlZ _ _ _(proj1 Mx)Run W)as[Finish|(pc&u&b&w&Pc&Fetch&Call&Grade&End&Cost)];[now left|].
set(en:=Ybj(YaX(dec_clock x))pc)in*.
pose proof(Ywx bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)en eq_refl H)as Hen.
destruct(Yq0(w2n b))eqn:Check.
{ exfalso;apply Bad;apply(Ywx bs pl rows n bo arr tx log buf address msg fence first lo u y End).
exact(YgoU bs pl rows n bo arr tx log buf address msg fence first lo(Ybj(YaX(dec_clock x))pc)u ev rec tail root stack l b Before After Check Fetch Mx Nest Xs Call Hen). }
destruct(classic(YbH(dec_clock x)y j))as[Cleanup|Non];[now left|right;split;[exact Non|]].
exists pc,b;split;[exact Pc|split;[exact Fetch|split]].
{ apply in_map_iff;exists(N.to_nat(w2n b));split;[apply N2Nat.id|].
apply filter_In;split;[apply List.in_seq;pose proof(w2n_lt b);change(dimword 8)with 256 in*;lia|].
now rewrite N2Nat.id,Check. }
assert(No:~(YsF en b \/Yss en b)).
{ intro Short;apply Bad;apply(Ywx bs pl rows n bo arr tx log buf address msg fence first lo u y End).
exact(YgoV en u root stack ev rec tail l b Before After Short Fetch Mx Nest Xs Call Hen). }
change(~YsF en b/\~Yss en b);tauto.
Qed.
End Short.
End QbiO.
Module QbiP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qvt QhU Qb4l Qbas QbWY QbiM QbWX QbiO QmI QUO QZ Qag Qe0 QdU QaF Qcp FrameIterationWork Qa4 QbT Qam Qah Qcm QaE Qxe Qfs Qbq QaR QQ QaH Qbz Qb6 Qbd QwD Qac Qaz Qb5 QlQ QJ QTm QY QN Qgp QG Qap Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Section LoadCases.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 HostMemory.HostMemory=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YgoY(head:state 64 HostMemory.HostMemory)cut(C:state 64 HostMemory.HostMemory->Prop):Prop:=exists x y j,Qbq.driver_prefix head x/\Yan Yar x=true/\ evaluate(YR,dec_clock x)=(None,y) /\Yan Yar y=true/\ cut<=clock y/\C x/\Good(dec_clock x) /\~Good y/\ source_work YE YR(dec_clock x)=Some j/\ (YbH(dec_clock x)y j \/ ~YbH(dec_clock x)y j/\exists pc(b:word 8),eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc/\ eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) /\ List.In(w2n b)YfT1/\~YsF(dec_clock x)b/\~Yss(dec_clock x)b/\ w2n b<>53/\w2n b<>86/\w2n b<>87).
Lemma YgoZ input ctxt s0 k head lower cut(C:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->mapped head ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->lower<cut -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->lower<clock x ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x) ->YgLX bs pl rows n bo arr tx log buf address msg fence first lo head cut C ->YgoY head cut C.
Proof.
intros D start At Mh Before After Lt Past Loss.
destruct(YgoX bs pl rows n bo arr tx log buf address msg fence first lo start head lower cut C Mh Before After Lt Past Loss)as(x&y&j&PastX&On&Step&Next&Bound&Layout&H&Bad&W&Pending).
exists x,y,j;refine(conj PastX(conj On(conj Step(conj Next(conj Bound(conj Layout(conj H(conj Bad(conj W _))))))))).
destruct Pending as[Clean|(NC&pc&b&Pc&Fetch&Other)];[now left|right;split;[exact NC|]].
exists pc,b;split;[exact Pc|split;[exact Fetch|]].
destruct(classic(w2n b=53 \/w2n b=86 \/w2n b=87))as[Cases|No];[exfalso|].
2:{ destruct Other as(O&E&S);refine(conj O(conj E(conj S _)));clear - No;tauto. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Loop:reached QG.entry_call start Yb8 x)by exact(reached_trans _ _ _ _ _ _ At(Ycl head x PastX)).
destruct(Yfe x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(Ykm _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Site.
pose proof(evaluate_clock _ _ _ _ Step)as Le;change(clock y<=clock x-1)in Le.
pose proof(YXv start bs pl rows n bo arr tx log buf address msg fence first lo x(Past x PastX On ltac:(lia)))as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &_) &_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YlZ(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(YgW(dec_clock x)pc pc b byte Pc Pc Fetch B0)as Eq.
set(en:=Ybj(YaX(dec_clock x))pc)in*.
assert(Men:mapped en)by exact Mx.
assert(Xen:xinv ev rec tail l en)by exact(Ygk(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs).
assert(Test:w2n byte=53 \/exists c,w2n byte=YGK c).
{ rewrite<-Eq;destruct Cases as[Num|[Num|Num]];[now left|right;exists false;exact Num|right;exists true;exact Num]. }
assert(Price:Yeqw byte)by(unfold Yeqw;clear - Test;tauto).
assert(Key:YTW(w2w byte)=true).
{ change(YTW(n2w(w2n byte))=true);apply Yeri;lia. }
apply Bad;apply(Ywx bs pl rows n bo arr tx log buf address msg fence first lo u y End).
pose proof(Ywx bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)en eq_refl H)as Hen.
assert(Post:xinv ev rec tail l u/\forall a,Yev en ev a ->memory u a=memory en a).
{ change(eval en Yaq=Some(ValWord(n2w(w2n byte))))in B0.
destruct Test as[D53|(c&Bc)].
- rewrite D53 in B0.
exact(conj(YfLL input ctxt s0 k en u root stack ev rec tail l D Site B0 Men Nest Xen Call) (YgoT input ctxt s0 k en u root stack ev rec tail l D Site B0 Men Nest Xen Call)).
- rewrite Bc in B0.
exact(conj(YfKy c en u root stack ev rec tail l B0 Men Nest Xen Call) (YgoS c en u root stack ev rec tail l B0 Men Nest Xen Call)). }
destruct Post as((Wo&_&_&Lout) &Own).
pose proof Xen as(Sx& (Act&_) &_&Lin).
pose proof(YcS en ev rec Sx)as Low.
pose proof(proj2(proj1 Hen)ev Ev)as(prior& (rn&L&_&_&_&_& (hp&old&fresh&warm&Hp&Al&Hi&_) &_) &_).
destruct(YGU en u ev rec hp byte(or_introl Price)B0 Men Fr Low Gap(proj1 Sx)Hp Hi Call)as(_&Keys&Wlow).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
refine(YgV6 en u ev hp hp bs pl rows n bo arr tx log buf address msg fence first lo Hen Ev(proj1(proj1 Wo)) (YgV5 en u ev rec Act Own)_ _(YT2 en u _ Men B0 Key Call)_(or_intror eq_refl)Before After).
- intros header data cap Slot Data Size.
rewrite Lout,<-Lin in Slot.
unfold Yl in Data,Size.
rewrite Own in Data by(right;exists header;split;[exact Slot|exists 0;cbn;auto]).
rewrite Own in Size by(right;exists header;split;[exact Slot|exists 16;cbn;auto]).
exact(conj Slot(conj Data Size)).
- constructor;[exact Hp|unfold Yn;rewrite Keys by(clear;cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Hi)|apply Keys;clear;cbn;tauto|apply Keys;clear;cbn;tauto|exact Dom|exact Be|exact Wlow].
- exact(Yap _ _(proj1 ws_pointer_after_init) (Yz,en) (proj1 Men)eq_refl _ _ Call).
Qed.
End LoadCases.
End QbiP.
Module QbiQ.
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
Import QbFY QcD Qb4l Qbas Qfg QbWX QbSI QbRr QDp Qas QZ QfB QaG QaE QwD Qds QN Qat Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Lemma Ygoa {F}(start s t:state 64 F)ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb:YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yg94 s bs tx msg fence first ->YF s ev ->YF t ev ->YcF s ev rec -> (forall a,Yev s ev a ->memory t a=memory s a) -> (forall k,List.In k YmU ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall k,List.In k rollback_counter_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s -> (forall hp,Yn s hp ->forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YfY t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros((Res&Pack) &Clear&Capacity) (ws&item&L&_&PW&_&Loc& (Cache&_) &_) (P&Rt&Prefix&_)E Et Pk Keep K J W D B Words PL Before After.
pose proof Rt as(hp&old&fresh&warm&Ptr&Al&Max&BT&TF&FM&_).
specialize(Words hp Ptr).
assert(Top:Yn t hp)by(unfold Yn;rewrite K by(clear;cbn;tauto);exact Ptr).
assert(Id:forall e,YF t e ->e=ev).
{ intros e A;unfold YF in A,Et;rewrite Et in A;now injection A. }
pose proof(YgV5 s t ev rec Pk Keep)as Back.
change(w2n hp<=scratchStart)in Max.
split;[split|split].
4:{ intros e Ae l0 data Slot Data Tiny;rewrite(Id e Ae)in Slot.
destruct Pk as(tab&keys&nodes&ord&max&size&stride&Name&_).
unfold Yl in Slot,Data,Tiny.
rewrite Keep in Slot by(left;exists tab;split;[exact Name|now left]).
rewrite Keep in Data by(right;exists l0;split;[exact Slot|exists 0;cbn;auto]).
rewrite Keep in Tiny by(right;exists l0;split;[exact Slot|exists 16;cbn;auto]).
exact(Capacity ev E l0 data Slot Data Tiny). }
- intros e A l data cap Slot Data Size Small Heap;rewrite(Id e A)in Slot.
destruct Pk as(tab&keys&nodes&ord&max&size&stride&Name&_).
unfold Yl in Slot,Data,Size.
rewrite Keep in Slot by(left;exists tab;split;[exact Name|now left]).
rewrite Keep in Data by(right;exists l;split;[exact Slot|exists 0;cbn;auto]).
rewrite Keep in Size by(right;exists l;split;[exact Slot|exists 16;cbn;auto]).
destruct(Res ev E l data cap Slot Data Size Small Heap)as(H&owns&R&O).
split;[exact H|exists owns;split;[|exact O]].
apply(YfZV s t bs tx msg fence first owns P(w2n bs)R Rt Prefix(N.le_refl _)); [apply K;clear;cbn;tauto|apply K;clear;cbn;tauto|apply K;clear;cbn;tauto|exact D|exact B|].
intros h Hh;unfold Yn in Hh,Ptr;rewrite Ptr in Hh;injection Hh as<-.
intros;apply Words;lia.
- intros e A;rewrite(Id e A).
apply(packet_interval s t ev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo hp hp(Pack ev E)Ptr Top Al(conj(N.le_refl _)Max)Before After D B).
+intros key Ik;destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[apply J;clear;cbn;tauto|apply K;clear;cbn;tauto].
+intros;apply Words;lia.
+intros b len U;left;exact(Back b len U).
- intros e A(w&q&b&len&c&k&Late&Alloc&Seg&Rest);rewrite(Id e A)in Alloc.
assert(Ct:Yaz t ws item).
{ destruct Cache as(h&H&_&_&Low&Ready).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
exists hp;refine(conj Top(conj Al(conj Max(conj Low _)))).
refine(YiZ s t hp hp ws item Ready(N.le_refl _)W D B _).
intros base bytes a Region Fit.
pose proof(YlI s hp ws item Low Ready base bytes Region).
unfold YC in Fit;apply Words;[|lia].
destruct Region as[(-> &_)|I];[lia|destruct(Loc base bytes I);lia]. }
destruct(live_cache_unique t ws item w q Ct Late)as(Ew&Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,k;exact(conj Cache(conj(Back b len Alloc)(conj Seg Rest))).
Qed.
End QbiQ.
Module QbiR.
Import Qae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbFY QbVh QhU QbiP Qbax QbWY QbiQ QbWX QmI QbRr Qgw QDp QbWT Qag Qe0 QdU QaF Qcp FrameIterationWork Qa4 QbT Qam Qah Qcm QaE Qbq QaR QQ QaH Qbz Qb6 Qbd Qac Qaz Qb5 Qo9 QlQ QJ QTm QeC QY QN Qgu Qgp QG Qap.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Section LogCases.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 HostMemory.HostMemory=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Layout:=(fun start kb(x:S)=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Definition Ygob(head:S)cut(C:S->Prop)(R:S->word 8->Prop):Prop:=exists x y j,Qbq.driver_prefix head x/\Yan Yar x=true/\ evaluate(YR,dec_clock x)=(None,y) /\Yan Yar y=true/\ cut<=clock y/\C x/\Good(dec_clock x) /\~Good y/\ source_work YE YR(dec_clock x)=Some j/\ (YbH(dec_clock x)y j \/ ~YbH(dec_clock x)y j/\exists pc(b:word 8),eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc/\ eval(Ybj(YaX(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) /\ R(dec_clock x)b).
Definition Ygoc(a:S)(b:word 8):Prop:=List.In(w2n b)YfT1/\~YsF a b/\~Yss a b/\ w2n b<>53/\w2n b<>86/\w2n b<>87.
Lemma Ygod(start head:S)lower cut kb(R NextR:S->word 8->Prop):mapped start ->reached QG.entry_call start driver head ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->lower<cut -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->lower<clock x ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x) -> (forall x y j pc b u root stack ev rec tail l,let en:=Ybj(YaX(dec_clock x))pc in Qbq.driver_prefix head x ->Yan Yar x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yar y=true ->cut<=clock y ->source_work YE YR(dec_clock x)=Some j ->~YbH(dec_clock x)y j ->eval(dec_clock x)(Ybb(strlit "ev")0)=Some pc ->R(dec_clock x)b ->reached QG.entry_call start Yz en ->mapped en ->eval en Yaq=Some(ValWord(w2w b)) ->evaluate(Yz,en)=(None,u) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->Ycx en bs tx msg fence first((ev,rec)::tail) ->Yg94 en bs tx msg fence first ->Layout start kb en ->Good en ->~Good u ->NextR(dec_clock x)b) ->Ygob head cut(Layout start kb)R ->Ygob head cut(Layout start kb)NextR.
Proof.
intros M At Before After Lt Past Filter(x&y&j&PastX&On&Step&Next&Bound&LayoutX&H&Bad&W&Pending).
exists x,y,j;refine(conj PastX(conj On(conj Step(conj Next(conj Bound(conj LayoutX(conj H(conj Bad(conj W _))))))))).
destruct Pending as[Clean|(NC&pc&b&Pc&Fetch&Other)];[now left|right;split;[exact NC|]].
exists pc,b;split;[exact Pc|split;[exact Fetch|]].
assert(Loop:reached QG.entry_call start Yb8 x)by exact(reached_trans _ _ _ _ _ _ At(Ycl head x PastX)).
destruct(Yfe x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YR(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(Ykm _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Site.
pose proof(evaluate_clock _ _ _ _ Step)as Le;change(clock y<=clock x-1)in Le.
pose proof(YXv start bs pl rows n bo arr tx log buf address msg fence first lo x(Past x PastX On ltac:(lia)))as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YlZ(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
set(en:=Ybj(YaX(dec_clock x))pc)in*.
apply(Filter x y j pc b u root stack ev rec tail l PastX On Step Next Bound W NC Pc Other Site Mx Fetch Call Nest).
- exact(Ygk(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs).
- exact(YiH(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl(CR ev rec tail(conj Ev(conj Cur Spill)))).
- exact(owned_packet_frame(dec_clock x)en _ _ _ _ _ eq_refl Owned).
- exact(YjO start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl LayoutX).
- exact(Ywx bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)en eq_refl H).
- intro Hu;apply Bad;exact(Ywx bs pl rows n bo arr tx log buf address msg fence first lo u y End Hu).
Qed.
Definition Ygoe(a:S)(b:word 8):Prop:=Ygoc a b/\~Yk3 b.
Lemma Ygof input ctxt s0 k head lower cut kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->Yif start pl ->w2n pl+64<=w2n bs ->mapped head ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->lower<cut -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->lower<clock x ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x) ->YgLX bs pl rows n bo arr tx log buf address msg fence first lo head cut(Layout start kb) ->Ygob head cut(Layout start kb)Ygoe.
Proof.
intros D start At Digits PL Mh Before After Lt Past Loss.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
refine(Ygod start head lower cut kb Ygoc Ygoe M At Before After Lt Past _(YgoZ bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k head lower cut(Layout start kb)D At Mh Before After Lt Past Loss)).
intros x y j pc b u root stack ev rec tail l en Pr On Step Next Bound W NC Pc Other Site Men Fetch Call Nest Xen Cen Prefix LayoutEn Hen Bad.
split;[exact Other|intro Ar;apply Bad].
destruct(YgVC b Ar)as(Check&Price).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Placed:Ycr en).
{ exists ev,rec;exact(conj Fr(conj(YcS en ev rec(proj1 Xen))(conj Gap(proj1(proj1 Xen))))). }
destruct(YgJw input ctxt s0 k en u b pl D M Site Ar Fetch Call Digits Placed)as(_&Keys&_&J&Mem).
pose proof(YfZU input ctxt s0 k en u root stack ev rec tail l _ bs tx msg fence first D Site Check Price Fetch Men Nest Xen Cen Call)as Xu.
pose proof(YgVD input ctxt s0 k en u root stack ev rec tail l _ bs tx msg fence first D Site Check Price Fetch Men Nest Xen Cen Call)as Own.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
refine(Ygoa start en u ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb Hen LayoutEn Prefix(proj1(proj1(proj1 Xen))) (proj1(proj1(proj1 Xu))) (proj1(proj1(proj2 Xen)))Own(fun key I=>Keys key(in_or_app _ _ _(or_introl I)))J(Yap _ _(proj1 ws_pointer_after_init) (Yz,en) (proj1 Men)eq_refl _ _ Call)Dom Be _ PL Before After).
intros hp Ptr a LowA HighA.
destruct Prefix as(Pw& (top&_&_&_&Pt&_&Max&_) &_).
unfold Yn in Ptr,Pt;rewrite Pt in Ptr;injection Ptr as<-.
change(w2n top<=scratchStart)in Max;apply Mem;lia.
Qed.
End LogCases.
End QbiR.
Module QbiS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import Q0J QbVc QhU QcD QbRr QDp QE4 Qag QYJ Qe0 QbW QaF Qao Qah Qa7 Qayy Qzy Qzm QQ Qbd QJ QsB QN Qat QG Qay Qby Qgr Qae QbEC Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydx Yz=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ygog input ctxt s0 k(a out:state 64 HostMemory.HostMemory)ev rec op bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a -> (op=64 \/op=92) ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->YaB a ev rec ->Yg94 a bs tx msg fence first ->storage_layout start a bs pl rows n bo arr tx log buf address msg fence first lo kb ->FLOOKUP(globals a)Yeu=Some(ValWord kb) ->evaluate(Yz,a)=(None,out) ->exists ws item,Yaz a ws item/\Yaz out ws item.
Proof.
intros D start Site Cases Fetch M Fe Gap Sx(P&Rp&Pfx&Pk) (ws&item&Ls&Work&PW&Placed&Loc& (Cache&KeyAway&BufAway&_) &_)Kb Call.
exists ws,item;split;[exact Cache|].
pose proof(Ylq a ws bs item Cache Placed)as(_&Span).
destruct Cache as(hp&Hp&Al&Max&Low&Ready).
pose proof Rp as(h&_&_&_&Ptr&_&_&BT&TF&FM&MF&FH&Bs&Ts&_).
assert(h=hp)by(unfold Yn in Ptr;rewrite Hp in Ptr;injection Ptr;auto).
subst h.
change(w2n hp<=scratchStart)in Max.
assert(Lb:w2n bs+80<=scratchStart)by lia.
pose proof(YcS a ev rec Sx)as Rec.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Effect:(forall key,List.In key Yjb ->FLOOKUP(globals out)key=FLOOKUP(globals a)key) /\ forall b len x,Yoo ws item b len ->YC b len x ->memory out x=memory a x).
{ destruct Cases as[->| ->].
- destruct(YgJm start a out ev rec _ bs Ms Site ancestor_byte_checked Fetch Fe Rec Gap(proj1 Sx)Bs Lb Call)as(_&Keys&Mem).
split;[exact Keys|].
intros b len x I Fit;pose proof(YlI a hp ws item Low Ready b len I).
unfold YC in Fit;apply Mem;[|lia].
unfold YQQ;destruct I as[(-> & ->)|I];[lia|destruct(Loc b len I);lia].
- destruct(YLM input ctxt s0 k a D Site)as(block&key&Al0&B&K&Space).
rewrite Bs in B;injection B as<-.
rewrite Kb in K;injection K as<-.
pose proof(YfP input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(change(w2n Yy)with scratchStart;lia))as(Ok1&Ok2).
assert(Sk:forall q u,reached Yz a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros q u R;destruct(Yk1 input ctxt s0 k a q u D Site R)as(b' &B' &K').
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(Y9d input ctxt s0 k a out ev rec kb(YD bs)D Site Fetch Fe Rec Gap(proj1 Sx)Kb Sk ltac:(lia)ltac:(lia)Call)as(_&Keys&Mem).
split;[exact Keys|].
intros b len x I Fit;pose proof(YlI a hp ws item Low Ready b len I).
specialize(KeyAway b len I);specialize(BufAway b len I).
unfold YC in Fit;unfold YU in KeyAway,BufAway;apply Mem;[unfold YUZ;split;lia|lia]. }
destruct Effect as(Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
exists hp;split;[unfold Yn;rewrite Keys by(clear;cbn;tauto);exact Hp|].
refine(conj Al(conj Max(conj Low(YiZ a out hp hp ws item Ready(N.le_refl _)_ Dom Be Keep)))).
exact(Yap _ _(proj1 ws_pointer_after_init) (Yz,a) (proj1 M)eq_refl _ _ Call).
Qed.
End QbiS.
Module QbiT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import asm.
Import lemmas.
Import SourceSemantics.
Import QUg Q0J QL8 Q94 QUO Qag Qe0 QdU QaF Qaa QfB Qah Qa7 Qayy Qzy Qzm QQ Qbz Qbd QwD QAt QgC QJ QeC Qma QN Qat QG Qkj Qay Qby Qgr Qae QbEC Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydx Yz=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ygoh input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l op bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->YfID op=true ->Y2j op=true ->eval a Yaq=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Ycx a bs tx msg fence first((ev,rec)::tail) ->evaluate(Yz,a)=(None,out) ->forall x,Yev a ev x ->memory out x=memory a x.
Proof.
intros D start Site Check Priced Fetch M N Live C Call.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcS a ev rec Sx)as Low.
pose proof C as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yy)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
pose proof Ps as(Act&Tl&_).
destruct(YfLh start a out ev rec op bs Ms Site Check Fetch Fe Low Gap(proj1 Sx)Bs Lb Call)as(_&Keys&Wint).
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YuS a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->YeO a p b len ->forall x,YC b len x ->w2n bs+72<=w2n x/\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_&Mb).
assert(Pp:YC4 a p r)by(destruct I as[E|I];[injection E as<- <-;exact(Yfh a ev rec Act)|exact(Yfh a p r(Tl p r I))]).
destruct(YIc a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yn in Hp;rewrite Hp in H;injection H as<-.
unfold YC in Cw;split;lia. }
intros x A.
destruct(YzO a ev rec hp x(Yfh a ev rec Act)Fe Hp A)as[X|X].
+destruct(YK6 a ev rec hp x(Yfh a ev rec Act)Fe Hp A X)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x S1 S2).
+pose proof(YTI a ev rec base(w2n cap)hp(Yfh a ev rec Act)Fe Hp Lw Fitb ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
destruct(YfLi ev rec x Fe Low Gap X)as(Cls&Hd&Sa).
assert(Rm:w2n bs+72<=w2n x)by lia.
exact(YfLe start a out ev rec x bs op Ms Site Check Fetch Fe Gap Cls Hd Bs Lb(or_intror Rm)(conj Sx(conj(Ba x Bm)eq_refl))Call).
Qed.
Theorem Ygoi input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->eval a Yaq=Some(ValWord(n2w 92)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Ycx a bs tx msg fence first((ev,rec)::tail) ->evaluate(Yz,a)=(None,out) ->forall x,Yev a ev x ->memory out x=memory a x.
Proof.
intros D start Site Fetch M N Live C Call.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcS a ev rec Sx)as Low.
pose proof C as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
change(w2n Yy)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YLM input ctxt s0 k a D Site)as(block&kb&Al0&B&Kb&Space).
rewrite Bs in B;injection B as<-.
pose proof(YfP input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(change(w2n Yy)with scratchStart;lia))as(Ok1&Ok2).
assert(Sk:forall q u,reached Yz a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros q u R;destruct(Yk1 input ctxt s0 k a q u D Site R)as(b' &B' &K').
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
assert(KF:w2n kb+32<=scratchStart)by lia.
assert(SF:w2n(YD bs)+52<=scratchStart)by lia.
pose proof Ps as(Act&Tl&_).
destruct(Y9d input ctxt s0 k a out ev rec kb(YD bs)D Site Fetch Fe Low Gap(proj1 Sx)Kb Sk KF SF Call)as(_&Keys&Wint).
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YuS a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->YeO a p b len ->forall x,YC b len x ->YUZ kb(YD bs)x/\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_&Mb).
assert(Pp:YC4 a p r)by(destruct I as[E|I];[injection E as<- <-;exact(Yfh a ev rec Act)|exact(Yfh a p r(Tl p r I))]).
destruct(YIc a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yn in Hp;rewrite Hp in H;injection H as<-.
unfold YC in Cw;split;[split;right;lia|lia]. }
intros x A.
destruct(YzO a ev rec hp x(Yfh a ev rec Act)Fe Hp A)as[X|X].
+destruct(YK6 a ev rec hp x(Yfh a ev rec Act)Fe Hp A X)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x S1 S2).
+pose proof(YTI a ev rec base(w2n cap)hp(Yfh a ev rec Act)Fe Hp Lw Fitb ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
destruct(YfLi ev rec x Fe Low Gap X)as(Cls&Hd&Sa).
exact(YfSY input ctxt s0 k a out ev rec x D Site Fetch M Fe Gap Cls Hd Sa(conj Sx(conj(Ba x Bm)eq_refl))Call).
Qed.
End QbiT.
Module QbiU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC Q0J QL8 Qb4l QbiR Qbas QbiS QbiT Qfg QbWX QbSJ QmI QbSI QDp Q94 Qas QZ QYJ QdU QaF Qa4 QaG Qah Qcm QaE Qbq QaR QQ QaH Qbz Qbd QwD QJ QN Qat QG Qay Qae QbEC.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Section LogCases.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 HostMemory.HostMemory=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Layout:=(fun start kb(x:S)=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Definition Ygoj(a:S)(b:word 8):Prop:=Ygoe a b/\~(w2n b=64 \/w2n b=92).
Lemma Ygok input ctxt s0 k head lower cut kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head -> (forall p x,reached driver head p x ->FLOOKUP(globals x)Yeu=Some(ValWord kb)) ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->lower<cut -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->lower<clock x ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x) ->Ygob bs pl rows n bo arr tx log buf address msg fence first lo head cut(Layout start kb)Ygoe ->Ygob bs pl rows n bo arr tx log buf address msg fence first lo head cut(Layout start kb)Ygoj.
Proof.
intros D start At Stable Key Before After Lt Past Loss.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
refine(Ygod bs pl rows n bo arr tx log buf address msg fence first lo start head lower cut kb Ygoe Ygoj M At Before After Lt Past _ Loss).
intros x y j pc b u root stack ev rec tail l en Pr On Step Next Bound W NC Pc Other Site Men Fetch Call Nest Xen Cen Prefix LayoutEn Hen Bad.
split;[exact Other|intro Cases;apply Bad].
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
set(op:=w2n b)in Cases.
change(eval en Yaq=Some(ValWord(n2w op)))in Fetch.
destruct(Ygog input ctxt s0 k en u ev rec op bs pl rows n bo arr tx log buf address msg fence first lo kb D Site Cases Fetch Men Fr Gap(proj1 Xen)Prefix LayoutEn(Stable _ _(Ycl head x Pr))Call)as(ws&item&Cache&Late).
destruct(lookup_effects input ctxt s0 k en u ev rec op bs tx msg fence first D Site Cases Fetch Men Fr Gap(proj1 Xen)Prefix Call)as(Order&Keys&Fields&Keep).
pose proof(YT2 en u _ Men Fetch(YgAV op Cases)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
assert(Post:xinv ev rec tail l u/\forall a,Yev en ev a ->memory u a=memory en a).
{ destruct Cases as[Eq|Eq];rewrite Eq in Fetch.
- assert(Pz:Y2j(n2w 64)=true)by(vm_compute;reflexivity).
exact(conj(YfLj input ctxt s0 k en u root stack ev rec tail l(n2w 64)bs tx msg fence first D Site ancestor_byte_checked Pz Fetch Men Nest Xen Cen Call) (Ygoh input ctxt s0 k en u root stack ev rec tail l(n2w 64)bs tx msg fence first D Site ancestor_byte_checked Pz Fetch Men Nest Xen Cen Call)).
- exact(conj(YfSk input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first D Site Fetch Men Nest Xen Cen Call) (Ygoi input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first D Site Fetch Men Nest Xen Cen Call)). }
destruct Post as(Xu&Own).
destruct Prefix as(Pw&Rt&Pfx&Pk).
pose proof Rt as(hp&_&_&_&H&A&Max&BT&TF&FM&MF&FH&_).
assert(Top:Yn u hp)by(unfold Yn;rewrite Keys by(clear;cbn;tauto);exact H).
pose proof(proj1(proj1(proj1 Xen)))as E.
pose proof(proj1(proj1(proj1 Xu)))as Et.
pose proof(proj1(proj1(proj2 Xen)))as Full.
assert(Id:forall e,YF u e ->e=ev).
{ intros e Ae;unfold YF in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(YgV5 en u ev rec Full Own)as Back.
destruct Hen as((Res&Pack) &Clear&Capacity).
split;[split|split].
4:{ intros e Ae l0 data Slot Data Tiny;rewrite(Id e Ae)in Slot.
destruct Full as(tab&keys&nodes&ord&max&size&stride&Name&_).
unfold Yl in Slot,Data,Tiny.
rewrite Own in Slot by(left;exists tab;split;[exact Name|now left]).
rewrite Own in Data by(right;exists l0;split;[exact Slot|exists 0;cbn;auto]).
rewrite Own in Tiny by(right;exists l0;split;[exact Slot|exists 16;cbn;auto]).
exact(Capacity ev E l0 data Slot Data Tiny). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
destruct Full as(tab&keys&nodes&ord&max&size&stride&Name&_).
unfold Yl in Slot,Data,Size.
rewrite Own in Slot by(left;exists tab;split;[exact Name|now left]).
rewrite Own in Data by(right;exists header;split;[exact Slot|exists 0;cbn;auto]).
rewrite Own in Size by(right;exists header;split;[exact Slot|exists 16;cbn;auto]).
destruct(Res ev E header data cap Slot Data Size Small Heap)as(High&owns&R&O).
split;[exact High|exists owns;split;[|exact O]].
apply(YfSj en u bs tx msg fence first owns Pw R Rt Pfx Pk Order); [apply Keys;clear;cbn;tauto|apply Keys;clear;cbn;tauto|apply Keys;clear;cbn;tauto|exact Dom|exact Be|exact Fields|exact Keep].
- intros e Ae;rewrite(Id e Ae).
apply(YgAU en u ev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo hp hp(Pack ev E)H Top A(conj(N.le_refl _)Max)Before After Dom Be).
+intros key Ik;destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[apply J;clear;cbn;tauto|apply Keys;clear;cbn;tauto].
+exact Fields.
+intros a Cell;apply(Keep hp H);unfold YC in Cell;lia.
+intros base len a Low Hi Cell Apart.
assert(Reg:YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first(YD bs)64)by(left;left;right;right;right;left;left;left;split;reflexivity).
specialize(Apart _ _ Reg);apply(Keep hp H);unfold YC,YU in*;lia.
+intros base len Alloc;left;exact(Back base len Alloc).
- intros e Ae(w&q&base&len&c&z&OtherCache&Alloc&Seg&Rest);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique u ws item w q Late OtherCache)as(Ew&Eq);subst w q.
apply(Clear ev E);exists ws,item,base,len,c,z;exact(conj Cache(conj(Back base len Alloc)(conj Seg Rest))).
Qed.
End LogCases.
End QbiU.
Module QbiV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb4l Qnd QbiR QbiU Qbb0 QbSP QbSQ QDp Qaw Qe0 QbW QaF FrameIterationWork Qa4 Qao QbT QaG QbE Qah Qcm QaE QQ QaH Qmg Qbz Qbd QhK Qgk Qai Qci QJ QY QN QG Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Section LogCases.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Layout:=(fun start kb(x:S)=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Definition Ygol(en u:S)ev rec(op:word 64):Prop:=YTW op=true/\YF u ev/\ (forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k) /\ (forall a,w2n a+8<=scratchStart ->memory u a=memory en a) /\YgVJ en u ev rec.
Lemma Ygom input ctxt s0 k head lower bound cut kb(R NextR:S->word 8->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->lower<=bound ->bound<cut ->YBa start head bs pl rows n bo arr tx log buf address msg fence first lo bound -> (forall x pc u ev rec(b:word 8),let en:=Ybj(YaX(dec_clock x))pc in reached QG.entry_call start Yz en ->eval en Yaq=Some(ValWord(w2w b)) ->mapped en ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaB en ev rec ->Yae en ev ->YZ en ->evaluate(Yz,en)=(None,u) ->R(dec_clock x)b ->~NextR(dec_clock x)b ->Ygol en u ev rec(w2w b)) ->Ygob bs pl rows n bo arr tx log buf address msg fence first lo head cut(Layout start kb)R ->Ygob bs pl rows n bo arr tx log buf address msg fence first lo head cut(Layout start kb)NextR.
Proof.
intros D start U P At Before After BoundLe Lt Past Acts Loss.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
refine(Ygod bs pl rows n bo arr tx log buf address msg fence first lo start head bound cut kb R NextR M At Before After Lt(fun x Pr On L=>proj1(Past x Pr On L))_ Loss).
intros x y j pc b u root stack ev rec tail l en Pr On Step Next Bound W NC Pc Other Site Men Fetch Call Nest Xen Cen Prefix LayoutEn Hen Bad.
apply NNPP;intro Fail;apply Bad.
pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
pose proof(reached_trans _ _ _ _ _ _ At(Ycl head x Pr))as Visit.
pose proof(Ymi start x Yb8 lower M(Yac guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Past x Pr On ltac:(lia))as(_& (e&r&tl&rt&st&L&_&_&_&_&Buf&_) &_).
pose proof(proj1(proj1(proj1 Xen)))as Act;change(YF x ev)in Act.
pose proof(proj1(proj1 L))as E;unfold YF in E,Act;rewrite E in Act;injection Act as ->.
destruct(Acts x pc u ev rec b Site Fetch Men Fr(YcS en ev rec(proj1 Xen))Gap(proj1 Xen)Buf Arena Call Other Fail)as(Check&Active&Keys&Low&Cells).
exact(YgVL start en u root stack ev rec tail l _ bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Men Nest Xen Fetch Call LayoutEn Hen Check Active Keys Low Cells).
Qed.
End LogCases.
Definition Ygon(a:state 64 HostMemory.HostMemory)(b:word 8):Prop:=Ygoj a b/\~(w2n b=81 \/exists rev,w2n b=YMO rev).
Lemma Ygoo input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in forall x pc u ev rec(b:word 8),let en:=Ybj(YaX(dec_clock x))pc in reached QG.entry_call start Yz en ->eval en Yaq=Some(ValWord(w2w b)) ->mapped en ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YaB en ev rec ->Yae en ev ->YZ en ->evaluate(Yz,en)=(None,u) ->Ygoj(dec_clock x)b ->~Ygon(dec_clock x)b ->Ygol en u ev rec(w2w b).
Proof.
intros D start x pc u ev rec b en Site Fetch M Fr Low Gap Sx Buf Arena Call R Fail.
assert(Kind:w2n b=81 \/exists rev,w2n b=YMO rev)by(apply NNPP;intro N;exact(Fail(conj R N))).
unfold Ygol;unfold w2w in Fetch|-*.
destruct Kind as[Eq|(rev&Eq)];rewrite Eq in Fetch|-*.
- destruct(YfM1 en u ev rec Fetch M Fr Low Gap(proj1 Sx)Buf Arena Call)as(St&Keys&W).
refine(conj YgAj(conj(proj1 St)(conj Keys(conj W _)))).
intros a Cls Hd Ra N32 N40 _ Cell.
exact(YfLz en u ev rec a Fetch M Fr Gap Cls Hd Ra N32 N40 Buf Arena Cell Call).
- destruct(YfNW input ctxt s0 k en u rev ev rec D Site Fetch M Fr Low Gap Sx Buf Arena Call)as(St&Keys&W).
refine(conj(YgAp rev)(conj(proj1 St)(conj Keys(conj W _)))).
intros a Cls Hd Ra N32 N40 Out Cell.
exact(YfNU input ctxt s0 k en u rev ev rec a D Site Fetch M Fr Gap Cls Hd Ra N32 N40 Out Buf Arena Cell Call).
Qed.
End QbiV.
Module QbiW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QhU Qb4l Qnd QbiR QbiQ Qbb0 QbiV Qbb1 Qgx QeQ Qep QeO Qgw QDp Qag Qaw Qe0 Qan QaF Qa4 QfB QaG Qah Qcm QaE QmA QQ QaH Qbz Qbd Qai Qci QJ QTm Qma QY QN Qat QG Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Definition Ygop(s:state 64 HostMemory.HostMemory)(op:word 8):Prop:=Ygon s op/\List.In(w2n op)YfS.
Lemma Ygoq s op:Ygon s op ->YH7(w2n op).
Proof.
intros((((B&_&_&F&J&I) &NA) &NL) &_).
assert(In:List.In(w2n op)YgBA).
{ refine(YgBD(fun n=>negb(existsb(N.eqb n)YgB9)) (w2n op)YfT1 B _).
apply Bool.negb_true_iff;destruct(existsb _ _)eqn:E;[|reflexivity].
apply existsb_exists in E as(v&Iv&Eq);apply N.eqb_eq in Eq;subst v;exfalso.
unfold YgB9 in Iv;apply in_app_iff in Iv as[Bytes|Ar].
- destruct Bytes as[H|[H|[H|[H|[H|[]]]]]];[exact(F(eq_sym H))|apply NL;left;exact(eq_sym H)|exact(J(eq_sym H))|exact(I(eq_sym H))|apply NL;right;exact(eq_sym H)].
- apply NA;now apply in_app_iff in Ar. }
destruct(YgBC _ In)as[H|H];[right;right;now left|].
destruct(YgB4 _ H)as[A|[A|A]];[now left|right;now left|right;right;now right].
Qed.
Section LogCases.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Layout:=(fun start kb(x:S)=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma Ygor input ctxt s0 k head lower bound cut kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->lower<=bound ->bound<cut ->YBa start head bs pl rows n bo arr tx log buf address msg fence first lo bound ->Yrc head bound ->Ygob bs pl rows n bo arr tx log buf address msg fence first lo head cut(Layout start kb)Ygon ->Ygob bs pl rows n bo arr tx log buf address msg fence first lo head cut(Layout start kb)Ygop.
Proof.
intros D start U P At Sponge PL Before After BoundLe Lt Past Credit Loss.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
refine(Ygod bs pl rows n bo arr tx log buf address msg fence first lo start head bound cut kb Ygon Ygop M At Before After Lt(fun x Pr On L=>proj1(Past x Pr On L))_ Loss).
intros x y j pc b u root stack ev rec tail l en Pr On Step Next Bound W NC Pc Other Site Men Fetch Call Nest Xen Cen Prefix LayoutEn Hen Bad.
split;[exact Other|].
destruct(classic(Ynd en(w2n b)))as[Kind|No].
2:{ destruct(YgE5 en(w2n b)No(Ygoq _ _ Other))as[In|(_&Fail)];[exact In|].
pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
exfalso;exact(proj2(proj2(YrF x en(Credit x Pr On ltac:(lia))eq_refl))_ Fail). }
exfalso;apply Bad.
pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
pose proof(reached_trans _ _ _ _ _ _ At(Ycl head x Pr))as Visit.
pose proof(Ymi start x Yb8 lower M(Yac guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Past x Pr On ltac:(lia))as(_& (e&r&tl&rt&st&L&_&_&_&_&Buf&_) &_).
pose proof(proj1(proj1(proj1 Xen)))as Act;change(YF x ev)in Act.
pose proof(proj1(proj1 L))as E;unfold YF in E,Act;rewrite E in Act;injection Act as ->.
pose proof(YUi start en M(Yac guestAst _ s0 D)Site)as KR.
pose proof(YcS en ev rec(proj1 Xen))as Low.
pose proof Prefix as(Pw& (hp&old&fresh&warm&Ptr&Al&Max&BT&TF&FM&_) &_).
destruct(YgE2 input ctxt s0 k en u(w2n b)ev rec hp D Site Kind KR Men Arena(proj1 Xen)Buf Fetch Fr Low Gap Ptr Max Call)as(St&Keys&Mem).
destruct(YgVM input ctxt s0 k en u(w2n b)ev rec D Site Kind(proj2 Other)KR Men Arena(proj1 Xen)Buf Fetch Fr Low Gap Call)as(Check&Cells).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
pose proof(proj1(proj1(proj2 Xen)))as Full.
refine(Ygoa start en u ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb Hen LayoutEn Prefix(proj1(proj1(proj1 Xen))) (proj1 St)Full _ Keys(YT2 en u _ Men Fetch Check Call) (Yap _ _(proj1 ws_pointer_after_init) (Yz,en) (proj1 Men)eq_refl _ _ Call)Dom Be _ PL Before After).
- apply(YgVK en u root stack ev rec tail l hp Nest Xen Ptr Cells).
intros a A Fit.
destruct(YK6 en ev rec hp a(Yfh en ev rec Full)Fr Ptr A Fit)as(base&len&R&Cw).
destruct Cen as(owns&_&Res).
pose proof(proj2(Res ev rec(or_introl eq_refl)base len R)).
unfold YC in Cw;apply Mem;lia.
- intros h H a Lw Hi;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-;apply Mem;lia.
Qed.
End LogCases.
End QbiW.
Module QbiX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbiR QbRv QmI Qbdf Qbbi Qbde Qbbn Qbbs QcI QOA QZ Ql9 Qe0 QaF Qaa FrameIterationWork QbT QVj Qxe QQ Qbz Qbd Qaz Qb5 QCR QJ QY QN QG Qap Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Lemma saved_load_dispatch input ctxt s0 k(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped s ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->reached QG.entry_call start Yz s -> (w2n op=53 \/exists c,w2n op=YGK c) ->eval s Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,s)=(None,t) ->YpW bs tx msg fence first s ->YpW bs tx msg fence first t.
Proof.
intros D start M(((B&X) &_) & (P&Rt&Prefix&_) &_)Site Test Fetch Run Saved.
destruct B as(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec Live)as Low.
assert(Price:Yfd s op)by(left;right;right;right;destruct Test as[Hit|Hit];[now left|right;now left]).
assert(Bank:YdO s t ev rec).
{ change(eval s Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Test as[Data|(c&Jump)].
- rewrite Data in Fetch;exact(YfKm input ctxt s0 k s t ev rec D Site Fetch M Fr Gap Live Run).
- rewrite Jump in Fetch;exact(YfJn c s t ev rec Fetch M Fr Gap Live Run). }
refine(YgWv s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest Full(proj1(proj1 Bank)) (proj2 Bank)_ _ _ Saved).
- intros owns R;exact(proj1(YfKo s t ev rec op bs tx msg fence first owns Price Fetch M Fr Low Gap(proj1 Live)Run R)).
- destruct Rt as(h&_&_&_&Hp&_&Max&_&_&_&Msg&Bound&_).
intros i I;unfold Yl;apply(proj2(proj2(YGU s t ev rec h op Price Fetch M Fr Low Gap(proj1 Live)Hp Max Run))).
assert(i<=160)by(cbn in I;lia);rewrite Yo by(pose proof(w2n_lt h);lia);lia.
- intros i I;destruct(YBl ev rec i Fr Gap I)as(A&Hand).
set(a:=(rec+n2w i)%w).
assert(Off:w2n a=w2n rec+i)by(apply Yo;pose proof(w2n_lt ev);lia).
assert(Watch:saved_observation ev rec a)by(left;exists i;split;[lia|reflexivity]).
change(eval s Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Test as[Data|(c&Jump)].
+rewrite Data in Fetch;destruct calldata_nullary_route as(R&Fn).
exact(YgcI input ctxt s0 k s t ev rec _ _ _ a D R Fn(YgcH input ctxt s0 k ev rec a(memory s a)D Fr Gap Watch ltac:(lia))Site Fetch M Fr Gap Hand(conj Live eq_refl)Run).
+rewrite Jump in Fetch.
refine(YgcF c s t ev rec a Fetch M Fr Gap Watch _ Hand(conj Live eq_refl)Run).
intro Eq;apply(f_equal w2n)in Eq;rewrite Off,Yo in Eq by(pose proof(w2n_lt ev);lia);lia.
Qed.
Theorem Ygos input ctxt s0 k(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped s ->reached QG.entry_call start YR s ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbZ start s ->YZ s ->evaluate(YR,s)=(None,t) ->source_work YE YR s=Some j ->YpW bs tx msg fence first s -> ~YpW bs tx msg fence first(dec_clock t) ->Yr6 s t j Ygoc.
Proof.
intros D start M At Sep Bank Arena Run Work Saved Bad.
destruct(YgWy start s t bs pl rows n bo arr tx log buf address msg fence first lo j M Sep Bank Arena Run Work Saved Bad)as[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other&Early&Short)];[now left|right].
set(en:=Ybj(YaX s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other(conj Early(conj Short _)))))))).
assert(No:~(w2n op=53 \/exists c,w2n op=YGK c)).
{ intro Test;apply Bad;apply(YKm bs tx msg fence first t(dec_clock t)eq_refl).
apply(YKm bs tx msg fence first u t End).
exact(saved_load_dispatch input ctxt s0 k en u bs pl rows n bo arr tx log buf address msg fence first lo op D M(YA0 start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Yt9 start s en eq_refl(N.le_refl _)Bank)Sep) (reached_trans _ _ _ _ _ _ At Site)Test Fetch Call(YKm bs tx msg fence first s en eq_refl Saved)). }
exact(conj(fun E=>No(or_introl E))(conj(fun E=>No(or_intror(ex_intro _ false E)))(fun E=>No(or_intror(ex_intro _ true E))))).
Qed.
End QbiX.
Module QbiY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbFY QbEB Qzq Qbax QbiR QbRv QmI Qgw Qbgq Qbbi QbiX Qbbn Qbbs QcI QZ Qe0 QaF Qaa FrameIterationWork QbT QlC QQ Qbz Qbd Qaz QJ QY QN QG Qap Qae Qar Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Lemma Ygot input ctxt s0 k(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped s ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->reached QG.entry_call start Yz s ->Yk3 op ->eval s Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,s)=(None,t) ->YpW bs tx msg fence first s ->YpW bs tx msg fence first t.
Proof.
intros D start M(((B&X) &_) & (P&Rt&Prefix&_) &_)Site Test Fetch Run Saved.
destruct B as(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec Live)as Low.
destruct(YgVC op Test)as(Check&Priced).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Max&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yy)with scratchStart in Max.
destruct(Y73 input ctxt s0 k s D Site)as(bsg&ws&Bsg&W&Fit).
rewrite Bs in Bsg;injection Bsg as<-.
destruct(YfZT input ctxt s0 k s t ev rec _ ws D Site Check Fetch Fr Low Gap(proj1 Live)W Run)as(_&Keys&Keep).
pose proof(YU8 input ctxt s0 k s t ev rec(w2w op)D Site Priced Fetch M Fr Gap Live Run)as Bank.
refine(YgWv s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest Full(proj1(proj1 Bank)) (proj2 Bank)_ _ _ Saved).
- intros owns R;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
apply(YfSS s t bs tx msg fence first owns P(w2n bs)R Rt Prefix(N.le_refl _)); [apply Keys;cbn;tauto|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Be|].
intros h H a L A;unfold Yn in H,Hp;rewrite Hp in H;injection H as<-;apply Keep;lia.
- intros i I;unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
- intros i I;destruct(YBl ev rec i Fr Gap I)as(A&Hand).
set(a:=(rec+n2w i)%w).
assert(Off:w2n a=w2n rec+i)by(apply Yo;pose proof(w2n_lt ev);lia).
assert(Watch:saved_observation ev rec a)by(left;exists i;split;[lia|reflexivity]).
exact(Ygl9 input ctxt s0 k s t ev rec a _ D Site Check Fetch Fr Gap Watch Hand ltac:(lia) (conj Live eq_refl)Run).
Qed.
Theorem Ygou input ctxt s0 k(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped s ->reached QG.entry_call start YR s ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbZ start s ->YZ s ->evaluate(YR,s)=(None,t) ->source_work YE YR s=Some j ->YpW bs tx msg fence first s -> ~YpW bs tx msg fence first(dec_clock t) ->Yr6 s t j Ygoe.
Proof.
intros D start M At Sep Bank Arena Run Work Saved Bad.
destruct(Ygos input ctxt s0 k s t bs pl rows n bo arr tx log buf address msg fence first lo j D M At Sep Bank Arena Run Work Saved Bad)as[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybj(YaX s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Test;apply Bad;apply(YKm bs tx msg fence first t(dec_clock t)eq_refl).
apply(YKm bs tx msg fence first u t End).
exact(Ygot input ctxt s0 k en u bs pl rows n bo arr tx log buf address msg fence first lo op D M(YA0 start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Yt9 start s en eq_refl(N.le_refl _)Bank)Sep) (reached_trans _ _ _ _ _ _ At Site)Test Fetch Call(YKm bs tx msg fence first s en eq_refl Saved)).
Qed.
End QbiY.
Module QbiZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q0J Qzq QbiU QbSJ QbRv QmI QbiY Qbbi Qbgs Qbbn Qbbs QcI QZ Ql9 Qe0 QaF Qaa FrameIterationWork QbT Qah QQ Qbz Qbd Qaz QJ QY QN QG Qap QU3 QbEC Qar Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Lemma Ygov input ctxt s0 k(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped s ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->reached QG.entry_call start Yz s -> (w2n op=64 \/w2n op=92) ->eval s Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,s)=(None,t) ->YpW bs tx msg fence first s ->YpW bs tx msg fence first t.
Proof.
intros D start M(((B&X) &_) &Pre&_)Site Test Fetch Run Saved.
destruct B as(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec Live)as Low.
change(eval s Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
destruct(lookup_effects input ctxt s0 k s t ev rec _ bs tx msg fence first D Site Test Fetch M Fr Gap Live Pre Run)as(Order&Keys&Fields&Keep).
destruct Pre as(P&Rt&Prefix&Key).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Max&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yy)with scratchStart in Max.
assert(Bank:YdO s t ev rec).
{ destruct Test as[E|E];rewrite E in Fetch.
- exact(YU8 input ctxt s0 k s t ev rec(n2w 64)D Site ltac:(vm_compute;reflexivity)Fetch M Fr Gap Live Run).
- exact(YfSU input ctxt s0 k s t ev rec D Site Fetch M Fr Gap Live Run). }
refine(YgWv s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest Full(proj1(proj1 Bank)) (proj2 Bank)_ _ _ Saved).
- intros owns R;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
refine(YfSj s t bs tx msg fence first owns P R Rt Prefix Key Order _ _ _ Dom Be Fields Keep);apply Keys;cbn;tauto.
- intros i I;destruct Order as(Lo&Hi);unfold Yl;apply(Keep hp Hp);rewrite Yo by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;try right;lia.
- intros i I;destruct(YBl ev rec i Fr Gap I)as(A&Hand).
set(a:=(rec+n2w i)%w).
assert(Off:w2n a=w2n rec+i)by(apply Yo;pose proof(w2n_lt ev);lia).
assert(Watch:saved_observation ev rec a)by(left;exists i;split;[lia|reflexivity]).
destruct Test as[E|E];rewrite E in Fetch.
+exact(YglD start s t ev rec a bs _ M0 Site ancestor_byte_checked Fetch Fr Gap Watch Hand Bs ltac:(lia)ltac:(right;lia) (conj Live eq_refl)Run).
+exact(YglF input ctxt s0 k s t ev rec a D Site Fetch M Fr Gap Watch Hand ltac:(lia) (conj Live eq_refl)Run).
Qed.
Theorem Ygow input ctxt s0 k(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped s ->reached QG.entry_call start YR s ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbZ start s ->YZ s ->evaluate(YR,s)=(None,t) ->source_work YE YR s=Some j ->YpW bs tx msg fence first s -> ~YpW bs tx msg fence first(dec_clock t) ->Yr6 s t j Ygoj.
Proof.
intros D start M At Sep Bank Arena Run Work Saved Bad.
destruct(Ygou input ctxt s0 k s t bs pl rows n bo arr tx log buf address msg fence first lo j D M At Sep Bank Arena Run Work Saved Bad)as[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybj(YaX s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Test;apply Bad;apply(YKm bs tx msg fence first t(dec_clock t)eq_refl).
apply(YKm bs tx msg fence first u t End).
exact(Ygov input ctxt s0 k en u bs pl rows n bo arr tx log buf address msg fence first lo op D M(YA0 start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Yt9 start s en eq_refl(N.le_refl _)Bank)Sep) (reached_trans _ _ _ _ _ _ At Site)Test Fetch Call(YKm bs tx msg fence first s en eq_refl Saved)).
Qed.
End QbiZ.
Module Qbia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbEB QbiV QbRv QmI Qbbi QbiZ Qbdg Qbbn QcI QZ Ql9 Qe0 QaF Qaa FrameIterationWork QbT QaG QQ QWg Qmg Qbz Qbd QhK Qgk Qaz QJ QY QN QG Qap Qae Qar Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Lemma Ygox input ctxt s0 k(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped s ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->reached QG.entry_call start Yz s ->YbZ start s ->YZ s ->(w2n op=81 \/exists rev,w2n op=YMO rev) ->eval s Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,s)=(None,t) ->YpW bs tx msg fence first s ->YpW bs tx msg fence first t.
Proof.
intros D start M(((B&X) &_) & (P&Rt&Prefix&_) &_)Site BufHead Arena Test Fetch Run Saved.
destruct B as(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec Live)as Low.
destruct BufHead as(e&r&tl&rt&st&L&_&_&_&_&Buf&_).
pose proof(proj1(proj1 L))as E;unfold YF in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
change(eval s Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Max&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yy)with scratchStart in Max.
assert(Facts:YdO s t ev rec/\ (forall key,List.In key[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ forall a,w2n a+8<=scratchStart ->memory t a=memory s a).
{ destruct Test as[Hit|(rev&Hit)];rewrite Hit in Fetch.
- exact(conj(YfLb s t ev rec Fetch M Fr Gap Live Buf Arena Run) (proj2(YfM1 s t ev rec Fetch M Fr Low Gap(proj1 Live)Buf Arena Run))).
- exact(conj(YfNY input ctxt s0 k s t rev ev rec D Site Fetch M Fr Gap Live Buf Arena Run) (proj2(YfNW input ctxt s0 k s t rev ev rec D Site Fetch M Fr Low Gap Live Buf Arena Run))). }
destruct Facts as(Bank&Keys&Keep).
refine(YgWv s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest Full(proj1(proj1 Bank)) (proj2 Bank)_ _ _ Saved).
- intros owns R;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
apply(YfSS s t bs tx msg fence first owns P(w2n bs)R Rt Prefix(N.le_refl _)); [apply Keys;cbn;tauto|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Be|].
intros h H a _ A;unfold Yn in H,Hp;rewrite Hp in H;injection H as<-;apply Keep;lia.
- intros i I;unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
- intros i I;destruct(YBl ev rec i Fr Gap I)as(A&Hand).
set(a:=(rec+n2w i)%w).
assert(Off:w2n a=w2n rec+i)by(apply Yo;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
pose proof(YLh s ev rec a(memory s a)Slot(conj Live eq_refl))as Cell.
assert(Ne:forall j,j<=40 ->a<>(ev+n2w j)%w).
{ intros j J Eq;apply(f_equal w2n)in Eq;pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Test as[Hit|(rev&Hit)];rewrite Hit in Fetch.
+exact(YgcM s t ev rec a Fetch M Fr Gap Slot Hand ltac:(lia) (Ne 32 ltac:(lia)) (Ne 40 ltac:(lia))Buf Arena Cell Run).
+refine(YgcO input ctxt s0 k s t rev ev rec a D Site Fetch M Fr Gap Slot Hand ltac:(lia) (Ne 32 ltac:(lia)) (Ne 40 ltac:(lia))_ Buf Arena Cell Run).
intros j _;left;lia.
Qed.
Theorem Ygoy input ctxt s0 k(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped s ->reached QG.entry_call start YR s ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbZ start s ->YZ s ->evaluate(YR,s)=(None,t) ->source_work YE YR s=Some j ->YpW bs tx msg fence first s -> ~YpW bs tx msg fence first(dec_clock t) ->Yr6 s t j Ygon.
Proof.
intros D start M At Sep Bank Arena Run Work Saved Bad.
destruct(Ygow input ctxt s0 k s t bs pl rows n bo arr tx log buf address msg fence first lo j D M At Sep Bank Arena Run Work Saved Bad)as[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybj(YaX s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Test;apply Bad;apply(YKm bs tx msg fence first t(dec_clock t)eq_refl).
apply(YKm bs tx msg fence first u t End).
exact(Ygox input ctxt s0 k en u bs pl rows n bo arr tx log buf address msg fence first lo op D M(YA0 start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Yt9 start s en eq_refl(N.le_refl _)Bank)Sep) (reached_trans _ _ _ _ _ _ At Site) (Yt9 start s en eq_refl(N.le_refl _)Bank)Arena Test Fetch Call(YKm bs tx msg fence first s en eq_refl Saved)).
Qed.
End Qbia.
Module Qbib.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbEB QbiV QbiW Qgx QbRv QmI QeO Qbbi Qbia Qbdg Qbgo Qbbn QcI QZ Qaw Qe0 Qan QaF Qaa FrameIterationWork QbT QaG Qah QmA QQ Qbz Qbd Qaz QJ Qab QY QN QG Qap Qae Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Lemma Ygoz input ctxt s0 k(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped s ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->reached QG.entry_call start Yz s ->YbZ start s ->YZ s ->w2n YG<=w2n bs ->Ynd s(w2n op) ->Ygon s op ->eval s Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,s)=(None,t) ->YpW bs tx msg fence first s ->YpW bs tx msg fence first t.
Proof.
intros D start M(((B&X) &_) & (P&Rt&Prefix&_) &_)Site BufHead Arena Sponge Test Filter Fetch Run Saved.
destruct B as(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS s ev rec Live)as Low.
destruct BufHead as(e&r&tl&rt&st&L&_&_&_&_&Buf&_).
pose proof(proj1(proj1 L))as E;unfold YF in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
change(eval s Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Max&BT&TF&FM&MF&FH&Bs&_).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YUi start s M0(Yac guestAst _ s0 D)Site)as KR.
destruct(YgE2 input ctxt s0 k s t(w2n op)ev rec hp D Site Test KR M Arena Live Buf Fetch Fr Low Gap Hp Max Run)as(_&Keys&Keep).
destruct(Ygl6 input ctxt s0 k s t(w2n op)ev rec D Site Test(proj2 Filter)KR M Arena Live Buf Fetch Fr Low Gap Run)as(Bank&Cells).
refine(YgWv s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest Full(proj1(proj1 Bank)) (proj2 Bank)_ _ _ Saved).
- intros owns R;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
apply(YfSS s t bs tx msg fence first owns P(w2n bs)R Rt Prefix(N.le_refl _)); [apply Keys;cbn;tauto|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Be|].
intros h H a Bound A;unfold Yn in H,Hp;rewrite Hp in H;injection H as<-;apply Keep;lia.
- intros i I;unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
- intros i I;destruct(YBl ev rec i Fr Gap I)as(A&Hand).
set(a:=(rec+n2w i)%w).
assert(Off:w2n a=w2n rec+i)by(apply Yo;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
pose proof(YLh s ev rec a(memory s a)Slot(conj Live eq_refl))as Cell.
assert(Ne:forall j,j<=40 ->a<>(ev+n2w j)%w).
{ intros j J Eq;apply(f_equal w2n)in Eq;pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(Cells a Slot Hand ltac:(lia) (Ne 32 ltac:(lia)) (Ne 40 ltac:(lia))Cell).
Qed.
Theorem Ygp0 input ctxt s0 k(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped s ->reached QG.entry_call start YR s ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbZ start s ->YZ s ->evaluate(YR,s)=(None,t) ->source_work YE YR s=Some j ->YpW bs tx msg fence first s -> ~YpW bs tx msg fence first(dec_clock t) ->w2n YG<=w2n bs ->(forall en:S,Yj en=Yj s ->forall op,~YgB5 en op) ->Yr6 s t j Ygop.
Proof.
intros D start M At Sep Bank Arena Run Work Saved Bad Sponge Safe.
destruct(Ygoy input ctxt s0 k s t bs pl rows n bo arr tx log buf address msg fence first lo j D M At Sep Bank Arena Run Work Saved Bad)as[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybj(YaX s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
destruct(classic(Ynd en(w2n op)))as[Test|No].
2:{ destruct(YgE5 en(w2n op)No(Ygoq _ _ Other))as[In|(_&Fail)];[exact In|].
exfalso;exact(Safe en eq_refl _ Fail). }
exfalso;apply Bad;apply(YKm bs tx msg fence first t(dec_clock t)eq_refl).
apply(YKm bs tx msg fence first u t End).
exact(Ygoz input ctxt s0 k en u bs pl rows n bo arr tx log buf address msg fence first lo op D M(YA0 start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Yt9 start s en eq_refl(N.le_refl _)Bank)Sep) (reached_trans _ _ _ _ _ _ At Site) (Yt9 start s en eq_refl(N.le_refl _)Bank)Arena Sponge Test Other Fetch Call(YKm bs tx msg fence first s en eq_refl Saved)).
Qed.
End Qbib.
Module Qbic.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbiW QbRv QmI Q8s Qbbi Qbbn QDp QbWT QcI Qas QT Qan QaF FrameIterationWork QbT QaE Qos Qbd Qai QJ Qab QY QN QG Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Definition Ygp1(s:S)(op:word 8):=Ygop s op/\~(w2n op=49 \/w2n op=63 \/w2n op=59).
Lemma Ygp2(s t:S)j bs tx msg fence first(R:S->word 8->Prop)(test:N->Prop):YpW bs tx msg fence first s ->~YpW bs tx msg fence first(dec_clock t) ->Yr6 s t j R -> (forall en u op,Yj en=Yj s ->clock en<=clock s ->reached YR s Yz en ->R en op ->test(w2n op) ->eval en Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,en)=(None,u) ->YpW bs tx msg fence first en ->YpW bs tx msg fence first u) ->Yr6 s t j(fun en op=>R en op/\~test(w2n op)).
Proof.
intros Saved Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)]Step;[now left|right].
set(en:=Ybj(YaX s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Test;apply Bad;apply(YKm bs tx msg fence first t(dec_clock t)eq_refl).
apply(YKm bs tx msg fence first u t End).
exact(Step en u op eq_refl(N.le_refl _)Site Other Test Fetch Call(YKm bs tx msg fence first s en eq_refl Saved)).
Qed.
Theorem Ygp3 input ctxt s0 k sys lower(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbZ start s ->Yfj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YpW bs tx msg fence first s ->~YpW bs tx msg fence first(dec_clock t) ->Yr6 s t j Ygop ->Yr6 s t j Ygp1.
Proof.
intros D start main Sys At U P Time Floor Before After Key Sep Bank Live Layout Saved Bad Pending.
refine(Ygp2 s t j bs tx msg fence first Ygop(fun v=>v=49 \/v=63 \/v=59)Saved Bad Pending _).
intros en u op Eq Clock Site _ Kind Fetch Call S0.
exact(YgcS input ctxt s0 k sys en u(w2n op)lower bs pl rows n bo arr tx log buf address msg fence first lo kb D Kind Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Floor Before After Key(YA0 start start s en bs pl rows n bo arr tx log buf address msg fence first lo Eq(Yt9 start s en Eq Clock Bank)Sep) (YpO bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live) (YjO start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)Fetch Call S0).
Qed.
End Qbic.
Module Qbid.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qlz Q3x Qbad Qbaq QmI Q8s Qbbi QbgU Qbdg Qbbn Qas QZ QT Qan QaF Qaa QaG Qzy QaE Qos QsY Qbd Qai QJ QY QN QG Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem Ygp4 input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in Yer s ->reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfj bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 60)) ->evaluate(Yz,s)=(None,t) ->YpW bs tx msg fence first s ->YpW bs tx msg fence first t.
Proof.
intros D start main builder Copy Root Site U P Time Floor Before After KeyGap(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
destruct(YgE1 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call)as(((Xt&_&Obs) &_) &_&et&rt&atab&ktab&_&_&_&Stt&_&_&Links).
pose proof(proj1(proj1 Xt))as(Et&_);pose proof(proj1 Stt)as Epost.
unfold YF in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros;apply Yo;pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
change(dimword 64)with 18446744073709551616;lia. }
assert(Watch:forall j,j=168 \/j=176 ->Yfm s t bs tx msg fence first/\Yl t ev j=Yl s ev j).
{ intros j Choice;destruct(YgcR s ev rec j Fr Gap Live Choice)as(Cls&Hand&Unt&Rx&Cell).
refine(YgUh input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak _ D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After(conj Cls(conj Unt(conj Rx _)))Hand Cell).
split;intro Q;apply(f_equal w2n)in Q;rewrite !Off in Q by lia;lia. }
refine(YgWv s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))N(proj1(proj2(proj1(proj2 X)))) (proj1(proj1 Xt))Obs _ _ _ Saved).
- apply Y4z;exact(proj1(Watch 168(or_introl eq_refl))).
- intros i I;destruct I as[<-|I].
+exact(proj1(proj2(YgV2 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call))).
+exact(YXu s t ev msg(proj2(proj2 L))Links(fun j H=>proj2(Watch j H))i ltac:(cbn in I;lia)).
- intros i Choice;destruct(YBl ev rec i Fr Gap Choice)as(Unt&Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply Yo;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
assert(Clear:YUM ev rec a).
{ refine(conj Slot(conj Unt(conj(proj1 Slot)_))).
split;intro Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;lia. }
exact(proj2(Ygja input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak a D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After Clear Hand(YLh s ev rec a _ Slot(conj Live eq_refl)))).
Qed.
End Qbid.
Module Qbie.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QbRv QmI Qbic Qbbi Qbid Qbbn QcI Qas QT Qan FrameIterationWork QaE Qos Qbd Qai QJ Qab QY QN QG Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Definition Ygp5(s:S)(op:word 8):=Ygp1 s op/\w2n op<>60.
Theorem Ygp6 input ctxt s0 k sys lower(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbZ start s ->Yfj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s -> (forall en:S,Yj en=Yj s ->Yer en) ->YpW bs tx msg fence first s ->~YpW bs tx msg fence first(dec_clock t) ->Yr6 s t j Ygp1 ->Yr6 s t j Ygp5.
Proof.
intros D start main Sys At U P Time Floor Before After Key Sep Bank Live Copy Saved Bad Pending.
refine(Ygp2 s t j bs tx msg fence first Ygp1(fun v=>v=60)Saved Bad Pending _).
intros en u op Eq Clock Site _ Kind Fetch Call S0.
unfold w2w in Fetch;rewrite Kind in Fetch.
exact(Ygp4 input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo D(Copy en Eq)Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Floor Before After Key(YA0 start start s en bs pl rows n bo arr tx log buf address msg fence first lo Eq(Yt9 start s en Eq Clock Bank)Sep) (YpO bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)Fetch Call S0).
Qed.
End Qbie.
Module Qbif.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qlz QzC QmI Q8s Qbbi QbgU Qbdg Qbbn Qbh0 QDp QbbK Qas QZ QT Qaw QYJ Ql9 Qcl QaF Qaa QaG Qah QaE Qos QQ Qbd Qai QJ QN QG QdJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem Ygp7 input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in Yer s ->reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock sys ->w2n log+YP<=w2n tx ->Yb7 s tx ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yfj bs pl rows n bo arr tx log builder msg fence first t ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfj bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->YpW bs tx msg fence first s ->YpW bs tx msg fence first t.
Proof.
intros D start main builder Copy Root Site U P Cut After Fields Key Kpl PL Layout Post(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yac guestAst _ s0 D)as Base.
assert(Align:Yid s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold Yzr in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybt s ev 32)A). }
assert(Watch:forall i,i=72 \/i=80 ->YdO s t ev rec/\Yfm s t bs tx msg fence first/\Yl t rec i=Yl s rec i).
{ intros i Choice;destruct(YBl ev rec i Fr Gap Choice)as(Unt&Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply Yo;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
assert(Clear:YUM ev rec a).
{ refine(conj Slot(conj Unt(conj(proj1 Slot)_))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite Yo in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YglV input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb a D M Base Root Site Cut U P After Fr Gap Lo Align Fields Key Kpl PL Layout Fetch Call Clear Hand(YLh s ev rec a _ Slot(conj Live eq_refl))). }
destruct(Watch 72(or_introl eq_refl))as((Xt&Obs) &Reg&_).
destruct Post as(_& (et&rt&atab&ktab&_&_&_&Stt&_&_&Links) &_).
pose proof(proj1 Xt)as(Et&_);pose proof(proj1 Stt)as Epost.
unfold YF in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
refine(YgWv s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))N(proj1(proj2(proj1(proj2 X)))) (proj1 Xt)Obs(Y4z _ _ _ _ _ _ _ Reg)_(fun i Ch=>proj2(proj2(Watch i Ch)))Saved).
destruct Layout as(ws&item&items&_&_&_&_&_&_&Rows).
intros i I;destruct I as[<-|I].
- destruct(YgVn input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items D M Base Root Site Cut U P After Fr Gap Lo Live Fields Rows Fetch Call _(or_introl eq_refl))as((_&Rec) &_).
exact(proj1 Rec).
- refine(YXu s t ev msg(proj2(proj2 L))Links _ i ltac:(cbn in I;lia)).
intros j H;destruct(YgcR s ev rec j Fr Gap Live H)as(Cls&Hand&Unt&Rx&Cell).
exact(proj2(proj2(YgVm input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items _ D M Base Root Site Cut U P After Fr Gap Lo St Fields Rows Fetch Call(conj Cls Rx)Hand Cell))).
Qed.
End Qbif.
Module Qbig.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QbRv QmI Qbbi Qbie Qbbn Qbif QDp QbWT QcI Qas QT QYJ FrameIterationWork QbT QaE Qos Qbd Qai QJ Qab QY QN QG QdJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Definition Ygp8(s:S)(op:word 8):=Ygp5 s op/\w2n op<>93.
Theorem Ygp9 input ctxt s0 k sys lower(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yb7 s tx ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yfj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t) ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbZ start s ->Yfj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s -> (forall en:S,Yj en=Yj s ->Yer en) ->YpW bs tx msg fence first s ->~YpW bs tx msg fence first(dec_clock t) ->Yr6 s t j Ygp5 ->Yr6 s t j Ygp8.
Proof.
intros D start main Sys At U P Time Before After Fields Key Kpl PL Layout Post Sep Bank Live Copy Saved Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybj(YaX s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Hit;apply Bad;apply(YKm bs tx msg fence first t(dec_clock t)eq_refl).
apply(YKm bs tx msg fence first u t End).
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
exact(Ygp7 input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D(Copy en eq_refl)Sys(reached_trans _ _ _ _ _ _ At Site)U P Cut After Fields Key Kpl PL(YjO start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout) (YpO bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t)u(eq_sym End)Post) (YA0 start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Yt9 start s en eq_refl(N.le_refl _)Bank)Sep) (YpO bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en eq_refl Live)Fetch Call(YKm bs tx msg fence first s en eq_refl Saved)).
Qed.
End Qbig.
Module Qbih.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qlz QCi QmI Q8s Qbbi QbgU Qbdg Qbh2 Qbbn QbbD QbY3 Qas QZ QT Ql9 Qan QaF Qaa QaG Qzy Qos QsY Qbd Qai QJ QY QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YgpA input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yww s msg bs ->Yfj bs pl rows n bo arr tx log builder msg fence first t ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfj bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->YpW bs tx msg fence first s ->YpW bs tx msg fence first t.
Proof.
intros D start main builder Root Site U P Time Floor Loc Post(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(Loc ev Ev)as PlaceEv.
destruct PlaceEv as(cm&target&Ptr&Tgt&TK&Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
pose proof(YglY input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak)as W.
assert(Watch:forall i,i=72 \/i=80 ->YdO s t ev rec/\Yfm s t bs tx msg fence first/\Yl t rec i=Yl s rec i).
{ intros i Choice;destruct(YBl ev rec i Fr Gap Choice)as(Unt&Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply Yo;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
assert(Clear:YUM ev rec a).
{ refine(conj Slot(conj Unt(conj(proj1 Slot)_))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite Yo in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(W a D Root Site U P Time Floor Order N Lim Ptr Tgt TK Lo J Ix L Fetch Call(or_introl Clear)Hand(YLh s ev rec a _ Slot(conj Live eq_refl))). }
destruct(Watch 72(or_introl eq_refl))as((Xt&Obs) &Reg&_).
destruct Post as(_& (et&rt&atab&ktab&_&_&_&Stt&_&_&Links) &_).
pose proof(proj1 Xt)as(Et&_);pose proof(proj1 Stt)as Epost.
unfold YF in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
refine(YgWv s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))N(proj1(proj2(proj1(proj2 X)))) (proj1 Xt)Obs(Y4z _ _ _ _ _ _ _ Reg)_(fun i Ch=>proj2(proj2(Watch i Ch)))Saved).
intros i I;destruct I as[<-|I].
- exact(proj1(proj2(proj1(YgVd input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Root Site U P Time Floor Order N(Loc ev Ev)Lo J Ix L Fetch Call _(or_introl eq_refl))))).
- refine(YXu s t ev msg(proj2(proj2 L))Links _ i ltac:(cbn in I;lia)).
intros j H;destruct(YgcR s ev rec j Fr Gap Live H)as(Cls&Hand&Unt&Rx&Cell).
assert(Clear:YeR ev rec(ev+n2w j)%w).
{ refine(conj Cls(conj Unt(conj Rx _))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite !Yo in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(proj2(proj2(W _ D Root Site U P Time Floor Order N Lim Ptr Tgt TK Lo J Ix L Fetch Call(or_intror Clear)Hand Cell))).
Qed.
End Qbih.
Module Qbii.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbRv QmI Qbbi Qbih Qbbn Qbig QbY3 QcI Qas QT Qan FrameIterationWork QbT Qos Qbd Qai QJ QY QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Definition saved_self_left(s:S)(op:word 8):=Ygp8 s op/\w2n op<>71.
Theorem YgpB input ctxt s0 k sys lower(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yww s msg bs ->Yfj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t) ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbZ start s ->Yfj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->YpW bs tx msg fence first s ->~YpW bs tx msg fence first(dec_clock t) ->Yr6 s t j Ygp8 ->Yr6 s t j saved_self_left.
Proof.
intros D start main Sys At U P Time Floor Loc Post Sep Bank Live Saved Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybj(YaX s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Hit;apply Bad;apply(YKm bs tx msg fence first t(dec_clock t)eq_refl).
apply(YKm bs tx msg fence first u t End).
unfold w2w in Fetch;rewrite Hit in Fetch.
exact(YgpA input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo D Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Floor Loc(YpO bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t)u(eq_sym End)Post) (YA0 start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Yt9 start s en eq_refl(N.le_refl _)Bank)Sep) (YpO bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en eq_refl Live)Fetch Call(YKm bs tx msg fence first s en eq_refl Saved)).
Qed.
End Qbii.
Module Qbij.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QjI BBCopy QbZl QzC QmI Q8s Qbbi Qbdg Qbbn Qbh7 QbbL QoP QbaR QbhH QbaS QbaW QDp QbY3 Qro Qas QT Qaw QYJ Qan Qcl QaF Qaa QaG Qah QaE Qos QQ QnO Qbd Qai QJ QN QG Qay QdJ Qd3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YgpC input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in Yer s ->reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybd start pl ->w2n(YD bs)+64<=w2n log ->Yww s msg bs ->Ygm s tx ->YbG s msg ->YgVo s bs pl rows n bo arr tx log buf address msg fence first ->w2n log+YP<=w2n tx ->Yb7 s tx ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yfj bs pl rows n bo arr tx log builder msg fence first t ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfj bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->YpW bs tx msg fence first s ->YpW bs tx msg fence first t.
Proof.
intros D start main builder Copy Root Site U P Time Sponge Nib KeyGap Loc Marks Warm(head&cell&dir&floor&packet&stop&G&O&BA&Low&_)After Fields Key Kpl PL Layout Post(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yac guestAst _ s0 D)as Base.
assert(Align:Yid s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold Yzr in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybt s ev 32)A). }
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout)as Head.
destruct(YgEE input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first aa ak lower D M Base Root Site Fr Gap Align L Time U P Head Fetch Call)as((Xt&Obs) &_).
destruct Post as(_& (et&rt&atab&ktab&_&_&_&Stt&_&_&Links) &_).
pose proof(proj1 Xt)as(Et&_);pose proof(proj1 Stt)as Epost.
unfold YF in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
refine(YgWv s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))N(proj1(proj2(proj1(proj2 X)))) (proj1 Xt)Obs _ _ _ Saved).
- destruct Layout as(ws&cache&items&Work&_&_&CacheLoc&Prefix&Sep&Rows).
destruct(YgTU s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (Loc ev Ev))as(cm&target&Ptr&Cell&Slot&Lookup).
pose proof(proj2(Ygr s bs tx target(proj2(proj2(proj1 Ix)))Lookup))as Account.
exact(Yglq input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec aa ak ws kb cache items cm target D M Base Root Site Time U P Sponge Nib(or_intror Kpl)PL KeyGap After O BA Low Fr Gap Align L Key(or_introl Slot)Ptr Cell Account Work Prefix Sep CacheLoc Rows G Fetch Call).
- intros i I;destruct I as[<-|I].
+exact(proj1(YgUV input ctxt s0 k lower sys s t bs pl rows n bo arr tx log buf address msg fence first lo ev rec aa ak kb D M Base Root Site Time U P Sponge Nib Kpl PL Fr Gap Align L(proj1 Ix) (Loc ev Ev)Fields Warm Marks Key Layout Fetch Call)).
+refine(YXu s t ev msg(proj2(proj2 L))Links _ i ltac:(cbn in I;lia)).
intros j H;destruct(YgcR s ev rec j Fr Gap Live H)as(Cls&Hand&Unt&Rx&Cell).
exact(YgUR input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first aa ak lower _ D M Base Root Site Fr Gap Align L Time U P Head Fetch Call Cls Rx Hand Cell).
- intros i Choice;destruct(YBl ev rec i Fr Gap Choice)as(Unt&Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply Yo;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
exact(Yglf input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first aa ak lower a D M Base Root Site Fr Gap Align L Time U P Head Fetch Call Slot(proj1 Slot)Hand(YLh s ev rec a _ Slot(conj Live eq_refl))).
Qed.
End Qbij.
Module Qbik.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QbRv QmI Qbbi Qbie Qbbn QbXB Qbij Qbii QbY3 QbbL Qro QnO Qd3 Qan Qay Qui QDp QbWT QcI Qas QT QYJ FrameIterationWork QbT QaE Qos Qbd Qai QJ Qab QY QN QG QdJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Definition YgpD(s:S)(op:word 8):=saved_self_left s op/\w2n op<>84.
Theorem YgpE input ctxt s0 k sys lower(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybd start pl ->w2n(YD bs)+64<=w2n log ->Yww s msg bs ->Ygm s tx ->YbG s msg ->YgVo s bs pl rows n bo arr tx log buf address msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yb7 s tx ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yfj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t) ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbZ start s ->Yfj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s -> (forall en:S,Yj en=Yj s ->Yer en) ->YpW bs tx msg fence first s ->~YpW bs tx msg fence first(dec_clock t) ->Yr6 s t j saved_self_left ->Yr6 s t j YgpD.
Proof.
intros D start main Sys At U P Time Sponge Nib KeyGap Loc Marks Warm G Before After Fields Key Kpl PL Layout Post Sep Bank Live Copy Saved Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybj(YaX s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Hit;apply Bad;apply(YKm bs tx msg fence first t(dec_clock t)eq_refl).
apply(YKm bs tx msg fence first u t End).
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Ge:YgVo en bs pl rows n bo arr tx log buf address msg fence first).
{ destruct G as(head&cell&dir&floor&packet&stop&State&Bounds).
exists head,cell,dir,floor,packet,stop;exact(conj(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl State)Bounds). }
exact(YgpC input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D(Copy en eq_refl)Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Sponge Nib KeyGap Loc(Y8h s en tx eq_refl eq_refl eq_refl Marks)Warm Ge After Fields Key Kpl PL(YjO start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout) (YpO bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t)u(eq_sym End)Post) (YA0 start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Yt9 start s en eq_refl(N.le_refl _)Bank)Sep) (YpO bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en eq_refl Live)Fetch Call(YKm bs tx msg fence first s en eq_refl Saved)).
Qed.
End Qbik.
Module Qbil.
Import Qno QzT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QbaN QbZl QzC QmI Q8s Qbbi Qbbn Qbhu QbbL QbaP QDp QbY3 Qro Qas QZ QT Qaw QYJ Qan Qcl QaF Qaa QaG Qah QaE Qos QQ Qbd Qai QJ QN QG Qay Qd3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YgpF input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in Yer s ->reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybd start pl ->w2n(YD bs)+64<=w2n log ->Yww s msg bs ->Ygm s tx ->YgVo s bs pl rows n bo arr tx log buf address msg fence first ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yfj bs pl rows n bo arr tx log builder msg fence first t ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfj bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->YpW bs tx msg fence first s ->YpW bs tx msg fence first t.
Proof.
intros D start main builder Copy Root Site U P Time Sponge Nib KeyGap Loc Marks(head&cell&dir&floor&packet&stop&G&O&BA&Low&Older)After Key Kpl PL Layout Post(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yac guestAst _ s0 D)as Base.
assert(Align:Yid s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold Yzr in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybt s ev 32)A). }
pose proof(Yka input ctxt s0 k sys _ s D Root Site)as HandlerOrigin.
assert(LocalG:Ybz s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s).
{ exact(conj(proj1 G)(conj(proj1(proj2 G))(fun _ _=>eq_refl))). }
destruct(YgnX input ctxt s0 k lower sys s s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec aa ak kb D M Base Root Site Time U P Sponge Nib HandlerOrigin Kpl PL Fr Gap Align L(proj1 Ix) (Loc ev Ev)LocalG KeyGap After O BA Low Older Marks Key Layout Fetch Call)as(Pres&Et&Ct).
pose proof(proj1(YgUP input ctxt s0 k lower sys s s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec aa ak kb D M Base Root Site Time U P Sponge Nib HandlerOrigin Kpl PL Fr Gap Align L(proj1 Ix) (Loc ev Ev)LocalG KeyGap After O BA Low Older Marks Key Layout Fetch Call))as Msg.
destruct Post as(_& (et&rt&atab&ktab&_&_&_&Stt&Tables&_&Links) &_).
pose proof Stt as(Epost&Cpost&_).
unfold YF in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
rewrite Ct in Cpost;injection Cpost as Eq;subst rt.
destruct Layout as(ws&cache&items&Work&PW&Placed&Location&Prefix&Sep&Rows).
destruct(YgTU s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (Loc ev Ev))as(cm&target&Ptr&Cell&Slot&Lookup).
destruct(Loc ev Ev)as(pm&addr&Ep&Ec&Position&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall a,w2n rec<=w2n a ->a<>(rec+n2w 32)%w -> (forall i,i<=192 ->i<>168 ->i<>176 ->a<>(ev+n2w i)%w) ->memory t a=memory s a).
{ intros a H Diff Ne.
refine(proj2(YgUN input ctxt s0 k lower sys s s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec aa ak kb cm target items ws cache a D M Base Root Site Time U P Sponge Nib HandlerOrigin Kpl PL KeyGap After O BA Low Marks(proj2(proj2(proj1 Ix)))Fr Gap Align L Key Slot Ptr Cell Position Work PW Placed Location Prefix Sep Rows LocalG Fetch Call _ ltac:(lia)H(conj _ Diff)));intros i I;apply Ne;cbn in I;lia. }
refine(YgWv s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))N(proj1(proj2(proj1(proj2 X))))Stt _(Pres Tables)_ _ Saved).
- intros a(Obs&Diff).
assert(Bound:w2n rec<=w2n a/\(w2n a<w2n ev \/w2n ev+280<=w2n a)).
{ destruct Obs as[(i&I& ->)|Hi];[rewrite Yo by(pose proof(w2n_lt ev);lia)|];lia. }
apply Keep;[lia|exact Diff|].
intros i I _ _ Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;lia.
- intros i I;destruct I as[<-|I];[exact Msg|].
refine(YXu s t ev msg(proj2(proj2 L))Links _ i ltac:(cbn in I;lia)).
intros j H;unfold Yl;apply Keep.
+rewrite Off by lia;lia.
+intro Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;rewrite Yo in Q by(pose proof(w2n_lt ev);lia);lia.
+intros m Im A Bm Q;apply(f_equal w2n)in Q;rewrite !Off in Q by lia;lia.
- intros i Choice;unfold Yl;apply Keep.
+rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
+intro Q;apply(f_equal w2n)in Q;rewrite !Yo in Q by(pose proof(w2n_lt ev);lia);lia.
+intros m Im _ _ Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;rewrite Yo in Q by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Qbil.
Module Qbim.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QbXB QbRv QmI Qui Qbbi Qbbn Qbik Qbil QbbL QDp QbWT QbY3 Qro QcI Qas QT QYJ Qan FrameIterationWork QbT QaE Qos Qbd Qai QJ Qab QY QN QG Qay Qd3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Definition YgpG(s:S)(op:word 8):=YgpD s op/\w2n op<>85.
Theorem YgpH input ctxt s0 k sys lower(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybd start pl ->w2n(YD bs)+64<=w2n log ->Yww s msg bs ->Ygm s tx ->YgVo s bs pl rows n bo arr tx log buf address msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yfj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t) ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbZ start s ->Yfj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s -> (forall en:S,Yj en=Yj s ->Yer en) ->YpW bs tx msg fence first s ->~YpW bs tx msg fence first(dec_clock t) ->Yr6 s t j YgpD ->Yr6 s t j YgpG.
Proof.
intros D start main Sys At U P Time Sponge Nib KeyGap Loc Marks G Before After Key Kpl PL Layout Post Sep Bank Live Copy Saved Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybj(YaX s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Hit;apply Bad;apply(YKm bs tx msg fence first t(dec_clock t)eq_refl).
apply(YKm bs tx msg fence first u t End).
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Ge:YgVo en bs pl rows n bo arr tx log buf address msg fence first).
{ destruct G as(head&cell&dir&floor&packet&stop&State&Bounds).
exists head,cell,dir,floor,packet,stop;exact(conj(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl State)Bounds). }
exact(YgpF input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D(Copy en eq_refl)Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Sponge Nib KeyGap Loc(Y8h s en tx eq_refl eq_refl eq_refl Marks)Ge After Key Kpl PL(YjO start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout) (YpO bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t)u(eq_sym End)Post) (YA0 start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Yt9 start s en eq_refl(N.le_refl _)Bank)Sep) (YpO bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en eq_refl Live)Fetch Call(YKm bs tx msg fence first s en eq_refl Saved)).
Qed.
End Qbim.
Module Qbin.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbRv QmI Qbbi Qbih Qbbn Qbig QbY3 QcI Qas QT FrameIterationWork QbT Qos Qbd QJ QY QN QG.
Import Qbim QbgW Qbdg Qqq Qpo QbSo QbSr BBCopy Qcl Qaa QaG QbE QQ Qbz Qar QAt Q3o Qab.
Import Qat Qac Qem.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Definition saved_log_left(s:S)(op:word 8):=YgpG s op/\~160<=w2n op<=164.
Theorem YgpI(start s t:S)bs pl rows n bo arr tx log buf address msg fence first lo j:mapped start ->reached QG.entry_call start YR s ->YZ s ->log_ready s bs tx msg fence first ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbZ start s -> (forall en:S,Yj en=Yj s ->Yer en) ->YpW bs tx msg fence first s ->~YpW bs tx msg fence first(dec_clock t) ->Yr6 s t j YgpG ->Yr6 s t j saved_log_left.
Proof.
intros M At Arena Res Sep Bank Copy Saved Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybj(YaX s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Hit;apply Bad;apply(YKm bs tx msg fence first t(dec_clock t)eq_refl).
apply(YKm bs tx msg fence first u t End).
pose proof(reached_trans _ _ _ _ _ _ At Site)as R.
pose proof(path_mapped _ _ _ _ M R)as Men.
pose proof(Yt9 start s en eq_refl(N.le_refl _)Bank)as Bn.
destruct(YA0 start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl Bn Sep)as(((B&Xs) &_) & (P&Rt&_) &_).
destruct B as(ev&rec&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
assert(Buf:Yae en ev).
{ destruct Bn as(e&r&tl&rt&st&L' &_&_&_&_&Buf&_).
pose proof(proj1(proj1 L'))as E;unfold YF in E,Ev.
rewrite Ev in E;injection E as<-;exact Buf. }
destruct(Yvw en ev Buf Arena(Copy en eq_refl ev Ev))as(H32&H64&Gas&Align&_).
pose proof(Ybt en ev 16)as H16.
pose proof(ex_intro _ _(conj H32 Align):YdK en ev)as Al.
destruct(YgCr start en u root stack ev rec tail l(w2n op)_ _ M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as((St&Obs) &_).
refine(YgWv en u ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))N(proj1(proj2(proj1(proj2 X)))) (proj1 St)Obs _ _ _(YKm bs tx msg fence first s en eq_refl Saved)).
3:{ intros i Choice;refine(Ygjk start en u root stack ev rec tail l(w2n op)_ _ _ M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al _(proj2(YBl ev rec i Fe Gap Choice))Call).
unfold saved_slot;rewrite Yo by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]. }
  all:assert(Pen:Yu1 en ev rec[])by(split;[exact(proj1(proj1(proj2 X)))|split;[intros p r[]|intros tab stride _ _ _ p r b len[]]]).
all:assert(Tail:YVH en ev[])by(intros l' d c _ _ _ _ _ p r b len[]).
all:pose proof(Ys3 s en bs tx msg fence first ev eq_refl(Res ev Ev))as ResE.
- intros owns O.
pose proof O as(hp&_&_&_&Ptr&_&Hi&_).
pose proof(YgD8 en ev rec[]l bs tx msg fence first hp owns Pen(proj2(proj2(proj2 X)))ResE Tail O Ptr Hi)as Storage.
destruct(Y8f start en u root stack ev rec tail l(w2n op)_ _ hp _ Storage M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as(_&Bs&Ts&Keep&_&stop&Top&Alg&Span).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
apply(Yewi en u bs tx msg fence first hp stop owns O Ptr Top Alg Span Bs Ts Dom Be).
intros old fresh warm Bl Tr W G a A;apply Keep;left;exists old,fresh,warm;auto.
- pose proof Rt as(hp&old&fresh&warm&Ptr&_&Hi&_&_&_&Top&First&_&_&Bl&Tr&W&Gr&_).
pose proof(YgD8 en ev rec[]l bs tx msg fence first hp P Pen(proj2(proj2(proj2 X)))ResE Tail Rt Ptr Hi)as Storage.
destruct(Y8f start en u root stack ev rec tail l(w2n op)_ _ hp _ Storage M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as(_&_&_&Keep&_).
intros i I;apply Keep;left;exists old,fresh,warm;refine(conj Bl(conj Tr(conj W(conj Gr _)))).
right;right;left;unfold YC;cbn in I;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qbin.
Module Qbio.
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
Import QjI Qjc QAV QbZP QbYR QbYy QFG QbWk QbZI QbZZ QFl QbZa Qb3 Qbhc Qbhe Qh1 QT QU Qe0 Qan QaF Qaa QaG Qm2 Qgo QaU QQ Qa9 Qbz Qac Qai Qaq QJ QaV Qab QY Qnl QN Qdf SiteTracker QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YgpJ input ctxt initial k main start(o t:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz o ->eval o Yaq=Some(ValWord(n2w 255)) ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->Yzm o ev msg bs ->w2n YG<=w2n bs ->Yal bs tx ->lower<=clock(snd(evaluate(main,start))) ->Ybu o bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) -> (forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj o ->List.In f(List.map strlit["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ycb o x bs tx msg fence first ->Ycb o z bs tx msg fence first) ->evaluate(Yz,o)=(None,t) ->Qbhc.Y2e o t bs pl rows n bo arr tx log builder msg fence first/\YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec).
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal Last Run.
destruct(YaL _ _ _(proj1 Bo))as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj2 Bo)))as X.
pose proof(proj1(proj1 X))as Stack.
assert(Body:forall h y r,reached main start opcode h ->Yj h=Yj o ->evaluate(opcode,h)=(r,y) ->Yah r ->Ycb o y bs tx msg fence first).
{ intros h out r Hit Eq Eval Good.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Hit))as End;rewrite Eval in End.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals o);exact(proj1 Stack)).
refine(YgPq h out ev(fun u=>Ycb o u bs tx msg fence first)r lower(path_mapped _ _ _ _ Map Hit)Ev Fr _ _(Ya4 o h _ _ _ _ _ Eq)Eval Good End).
- intros x z Mx(G&Dm&Byte&W)Pre owns Rt.
exact(Yje x z bs tx msg fence first owns(Pre owns Rt)Dm Byte(fun key _=>f_equal(fun gs=>FLOOKUP gs key)G)W).
- intros site f args x body ls rt v z Name At Here Prev En Call Bound.
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(Ygq o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Visit.
pose proof(Yaa _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeX _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
destruct Name as[<-|[<-|[<-|[<-|Other]]]].
5:{ exact(Last h site f args x body ls rt v z Hit Eq Other At Here En Call Bound Prev). }
all:enough(Rel:YsS x z bs tx msg fence first)by(intros owns Rt;exact(proj1(Rel owns(Prev owns Rt)))).
+destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
refine(Yq2 x y z _ _ _ _ _(YwG x y _ _ _ _ _ eq_refl)_).
exact(YgTC y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v Mx(Ygq o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)eq_refl Call).
+destruct(YVj h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(Ix&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Yi1 x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Ty.
assert(Sep:YcG bs(ev+n2w 240)%w).
{ destruct Fr as(Pf&Rf&_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Mode:Yem y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(YpS y bs pl rows n bo arr tx log builder msg fence first _ Ty Low)|now left]. }
destruct(Ygr y bs tx _(proj2(proj2 Ty))Mode)as(Tx&Bl).
refine(Yq2 x y z _ _ _ _ _(YwG x y _ _ _ _ _ eq_refl)_).
exact(YgTB input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Tx Bl eq_refl(proj1 Ty)).
+destruct(YgS6 input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key&Key&Ix&Ax& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Ax;rewrite Ax in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
pose proof(Yi1 x c bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Tc.
assert(Mode:Yem c bs tx key).
{ destruct Key as[Low|Hi];[exact(YpS c bs pl rows n bo arr tx log builder msg fence first _ Tc Low)|now left]. }
destruct(Ygr c bs tx _(proj2(proj2 Tc))Mode)as(Tx&Bl).
refine(Yq2 x c z _ _ _ _ _(YwG x c _ _ _ _ _ eq_refl)_).
exact(YgSp input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Tx Bl eq_refl(proj1 Tc)).
+destruct(destruct_move_site input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_&T&Cov&_&Keep).
exact(proj2 Cov).
}
refine(Ygn3 255(or_intror(or_introl eq_refl))main start o t ev rec bs pl rows n bo arr tx log builder msg fence first Stack Site Fetch(path_mapped _ _ _ _ Map Site)Fr Gap(YcS o ev rec(proj1 X))_ Run).
intros h y r Hit Eq Eval Good _;exact(Body h y r Hit Eq Eval Good).
Qed.
End Qbio.
Module Qbip.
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
Import Qjc QAV QbZc QbZW QbZ1 QbYF QbYJ Qb8R QbWk QbZb Qb3 QJD QbiI Qbio QbiF QbiE QbiH QbgW Qbhc QDp Qro Qh1 Qas QZ QT Qag Qe0 Qck Qan QaF Qaa QfB QaG Qah QQ Qa9 Qbz Qac Qai Qaq QJ Qab QY QN SiteTracker QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YgpK input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yaq=Some(ValWord(n2w 255)) ->Yck s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->Yzm s ev msg bs ->Yal bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ysd msg tx s ->Ygm s tx ->Yko s bs tx msg fence first ev ->evaluate(Yz,s)=(None,t) ->Y2e s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ (forall p,Ygo9 ev rec p ->memory t p=memory s p).
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run.
destruct(YfyT base s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
pose proof(YcS s ev rec(proj1(proj1(proj1(proj2 B)))))as Low.
assert(Last:forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj s ->List.In f(List.map strlit["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z -> (Ycb s x bs tx msg fence first ->Ycb s z bs tx msg fence first) /\ (forall p,Ygo9 ev rec p ->memory z p=memory x p)).
{
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcF s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaL _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(YgT7 input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDS h x site args At Here))as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YG8 s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YQ guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yaa _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeX _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yai _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)Yv8 Trail))Eh)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yh guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
split.
+intro Pre;exact(YgoH input ctxt initial k s y z ev rec bs tx msg fence first v D M0(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header(Yfc s x y _ _ _ _ _ Pre(Ya4 x y _ _ _ _ _ eq_refl))Call).
+intros p Watch.
destruct(YgoA ev rec p Fr Gap Watch)as(Above&Band&W&_).
destruct(proj1(proj1(Prefix _(or_introl(or_introl eq_refl)))))as(top&_&_&_&Ptr&_&Hi&_).
refine(YgPs input ctxt initial k y z ev top v p D M0(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit Into))Fr Ex Ptr Hi(or_intror(N.le_trans _ _ _ Low Above))_ Call).
destruct Header as(Pub&Head).
destruct(Ygjf s y ev rec l(Ygje s ev rec Fr Low Packet)Slot(eq_trans Pub Slot) (Head l Slot))as(q&d&n0&cap&A&V&F&G&Pos&Fit&End&Clear).
exists q,d,n0,cap;refine(conj A(conj V(conj F(conj G(conj Pos(conj Fit(conj End _))))))).
intros a0[->| ->];apply Clear;[exact W|right].
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(YgTE input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log(fun h' mid H E Path=>YgTD input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgoK s h x z ev rec tail bs tx msg fence first hp site args body ls rt v Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(Keep&Words).
split;[exact Keep|intros p Watch].
destruct(YgoA ev rec p Fr Gap Watch)as(Above&Band&_);apply Words;lia.
}
destruct(YgpJ input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys U P M Site Fetch B Loc Floor Order Time Init Journal(fun h site f args x body ls rt v z H E N A C I R T=>proj1(Last h site f args x body ls rt v z H E N A C I R T))Run)as(Pres&Act&Cur).
refine(conj Pres(conj Act(conj Cur _))).
exact(YgoE input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys U P M Site Fetch B Loc Floor Order Time Init Journal(fun h site f args x body ls rt v z H E N A C I R T=>proj2(Last h site f args x body ls rt v z H E N A C I R T))Run).
Qed.
End Qbip.
Module Qbiq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbZh Qb8R Qqq Qpo QbXB QbRv QmI Q8s Qbbi Qbip Qbin Qbbn QDp QbWT QbY3 Qro QcI Qas QT Qan QaF Qaa FrameIterationWork QbT QaG Qah Qzy QaE Qos QsY QQ Qbd Qac Qai QJ QY QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YgpL input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yww s msg bs ->Ygm s tx ->Ysd msg tx s ->log_ready s bs tx msg fence first ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yfj bs pl rows n bo arr tx log builder msg fence first t ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfj bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->YpW bs tx msg fence first s ->YpW bs tx msg fence first t.
Proof.
intros D start main builder Root Site U P Time Floor Loc Marks Orders Res Layout Post(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YgpK input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower D Root U P Ms Site Fetch(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev)Order Floor Time Layout Orders Marks(Res ev Ev)Call)as(Pres&Et&Ct&Keep).
destruct(YgTP input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower D Root U P Ms Site Fetch(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev)Order Floor Time Layout Orders Marks(Res ev Ev)Call)as((Msg&_) &_&_&High).
destruct Post as(_& (et&rt&atab&ktab&_&_&_&Stt&Tables&_&Links) &_).
pose proof Stt as(Epost&Cpost&_).
unfold YF in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
rewrite Ct in Cpost;injection Cpost as Eq;subst rt.
refine(YgWv s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))N(proj1(proj2(proj1(proj2 X))))Stt _(Pres Tables)_ _ Saved).
- intros a([(i&I& ->)|HiA] &Diff);[|exact(High _ HiA)].
apply Keep;split;[left;exists i;split;[lia|reflexivity]|exact Diff].
- intros i I;destruct I as[<-|I];[exact Msg|].
refine(YXu s t ev msg(proj2(proj2 L))Links _ i ltac:(cbn in I;lia)).
intros j H;apply Keep;split.
+right;destruct H as[->| ->];auto.
+intro Q;apply(f_equal w2n)in Q;destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite !Yo in Q by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i Choice;apply Keep;split;[left;exists i;split;[lia|reflexivity]|exact(proj2(proj2(YBl ev rec i Fr Gap Choice)))].
Qed.
Definition YgpM(s:S)(op:word 8):=saved_log_left s op/\w2n op<>255.
Theorem YgpN input ctxt s0 k sys lower(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yww s msg bs ->Ygm s tx ->Ysd msg tx s ->log_ready s bs tx msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yfj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t) ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbZ start s ->Yfj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->YpW bs tx msg fence first s ->~YpW bs tx msg fence first(dec_clock t) ->Yr6 s t j saved_log_left ->Yr6 s t j YgpM.
Proof.
intros D start main Sys At U P Time Floor Loc Marks Orders Res Before After Layout Post Sep Bank Live Saved Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybj(YaX s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Hit;apply Bad;apply(YKm bs tx msg fence first t(dec_clock t)eq_refl).
apply(YKm bs tx msg fence first u t End).
unfold w2w in Fetch;rewrite Hit in Fetch.
exact(YgpL input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Floor Loc(Y8h s en tx eq_refl eq_refl eq_refl Marks) (Y8y msg tx s en eq_refl Orders) (fun e A=>Ys3 s en bs tx msg fence first e eq_refl(Res e A)) (YjO start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout) (YpO bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t)u(eq_sym End)Post) (YA0 start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Yt9 start s en eq_refl(N.le_refl _)Bank)Sep) (YpO bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en eq_refl Live)Fetch Call(YKm bs tx msg fence first s en eq_refl Saved)).
Qed.
End Qbiq.
Module Qbir.
Import Base Classical.
Import words.
Import panSem.
Import SourceSemantics.
Import Qbiq Qbbn Qcp QbbM QeO Qxe QEL Qff QeU QTm Ql9 Qwg QCs.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma YgpO(test:N->bool)bytes x:List.In x(List.map N.of_nat(List.filter(fun i=>negb(test(N.of_nat i)))bytes)) ->negb(test x)=true.
Proof.
intros M;apply List.in_map_iff in M as(i&E&Hit).
apply List.filter_In in Hit as(_&No);now rewrite E in No.
Qed.
Local Lemma YgpP x:List.In x YfT1 ->negb(Yq0 x)=true.
Proof.
unfold YfT1.
exact(YgpO Yq0 Qbd.YAT x).
Qed.
Lemma YgpQ(op:word 8):w2n op=240 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=245 \/w2n op=250 ->Yxy YcP 3(w2w op)=true ->False.
Proof.
intros Launch Test.
assert(InBank:List.In(w2n op)YfT1).
{ rewrite remaining_bank_bytes_checked.
destruct Launch as[H|[H|[H|[H|[H|H]]]]];rewrite H;repeat(first[left;reflexivity|right]). }
pose proof(YgpP _ InBank)as No.
unfold Yq0,YdC0,YdBG in No.
unfold w2w in Test;rewrite Test in No.
repeat rewrite Bool.orb_true_r in No;discriminate No.
Qed.
Lemma YgpR(s t:S)j:Yr6 s t j YgpM ->YbH s t j \/YV2 s t.
Proof.
intros[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
destruct Other as((((((((Filter&Accounts) &Ext) &Store) &Self) &LoadNo) &Sstore) &Logs) &Kill).
destruct Filter as(After&Bytes).
destruct After as((((B&Early&Short&_) &_) &_) &_).
assert(Launch:w2n op=240 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=245 \/w2n op=250).
{ clear - Bytes Accounts Ext Store Self LoadNo Sstore Logs Kill.
unfold YfS in Bytes;cbn[List.In]in Bytes;lia. }
exists pc,op,u;refine(conj Pc(conj Fetch(conj _(conj Launch(conj Site(conj Call End)))))).
intros[Paid|[E|Sh]];[|exact(Early E)|exact(Short Sh)].
clear - Paid Launch.
destruct Paid as[Test|[A|[A|[A|[([] &J)|([] &Sw)]]]]];try(cbn[YGK YMy]in*;lia).
exact(YgpQ op Launch Test).
Qed.
End Qbir.
Module Qbis.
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
Import QeU Q9e QgP QZ QT Qaa Qao QaG QaU QaY QQ QdM Qej Qcn QJ QCf QmL QN Qa3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YAp(s t:S)ev rec: (forall i,List.In i[8;16;232] ->Yl t ev i=Yl s ev i) ->Yl3 s ev rec ->Yl3 t ev rec.
Proof.
intros Keep(Fit&Side);split.
- unfold Yi5,Ybn;rewrite !Keep by(cbn;tauto);exact Fit.
- intros base cap;rewrite !Keep by(cbn;tauto);apply Side.
Qed.
Lemma YgpS(s t:S)ev rec r:mapped s ->YH ev ->YF s ev ->Yg8 s ev ->w2n rec+104<=w2n ev ->Yl3 s ev rec -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->forall i,i<=80 ->Yl t rec i=Yl s rec i.
Proof.
intros M Fr Ev(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&Rest)Bound(Fit&Side)Width Run Flow i Small.
specialize(Side base cap B Cap);unfold Yi5,Ybn in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- unfold Yl;apply(Y0x s t ev base cap sp rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)ltac:(pose proof(w2n_lt ev);lia)Width Run).
+unfold YmA;rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
+intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YRo s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq).
unfold Yl;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma YgpT(s t:S)args ev rec r:mapped s ->YH ev ->Ya7 s ev rec ->w2n rec+104<=w2n ev ->Yl3 s ev rec ->evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->forall i,i<=80 ->Yl t rec i=Yl s rec i.
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Bound Bank Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YEj s args p ls sh(proj1 M)Enter)as(-> &Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yh guestFn_stack_push,en))as[[res|]z]eqn:Body in Run; [destruct res|];try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate|injection Run as<- <-].
exact(YgpS en z ev rec _ M Fr Ev Stack Bound Bank Width Body Logic.I).
- injection Run as<- <-;destruct Flow as[Bad|(exn&Eq)];[discriminate|injection Eq as -> ->].
exact(YgpS en z ev rec _ M Fr Ev Stack Bound Bank Width Body eq_refl).
Qed.
End Qbis.
Module Qbit.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qb3 Qbbb Qbgb Q9e Qbis Qas QZ QBm QT8 Q7t QC5 Qyh Qaa Qao Qake QqO QaY Qbn QUD QeG QQ QUm QWx QzF Qjh QuO QSy QsB QbEA Qnl QN QLm Qae QR7 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Result.
Context(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Lemma YgpU(s t:S)ev rec:mapped s ->YH ev ->Yew s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yl s ev 216=Word(n2w 0) ->evaluate(YpE,s)=(None,t) ->Ycb s t bs tx msg fence first/\ (forall i,List.In i[32;152;160] ->Yl t msg i=Yl s msg i).
Proof.
intros M Fr Ix Zero Run.
destruct(YfRg s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)as(hp&top&Ptr&Hst&Al&Span&BG&TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(YB4 s _ _ _ _ _ _ _ _ _ _ _ _(proj2 Ix))as(h&o&f&w&L).
pose proof(proj1 L)as Layout;pose proof Layout as(H&_&Max&_&_&_&MF&FH&_).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
enough(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ split.
- refine(Y1N s t bs pl rows n bo arr tx log builder msg fence first hp top o f w Layout Hst Al Span BG TG D B _).
intros a Cell;apply Keep;exact(Yt4 s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Cell).
- intros i J;unfold Yl;apply Keep;pose proof(w2n_lt hp);rewrite Yo by(cbn in J;lia);cbn in J;lia. }
intros a Bound.
destruct Ix as((Ev&Cur& (empty&Empty) &Pl) &Ix).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct(Ydf5 s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply Yq3;[exact Fr|destruct J as[<-|[<-|[<-|[]]]];lia|change(w2n Yy)with scratchStart in Span;lia]. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcNK s t ev empty(proj1 M)Len Ev Empty Run)as(_&Keep);exact(Keep a Sep).
- pose proof(YUG s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite<-(n2w_w2n len),E;reflexivity);lia. }
destruct(YdeM s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_&_&_&_&_&Keep).
exact(Keep a(or_introl Bound)Sep).
Qed.
Theorem YgpV(s t:S)p ev rec r: (p=YBc \/p=YuW) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yl3 s ev rec ->Yew s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yl s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->YJv s t ev rec bs tx msg fence first.
Proof.
intros Q M Fr Low Gap Bank Ix Zero Run Flow.
pose proof(YgWR s t p ev rec r _ _ _ _ _ _ _ _ _ _ _ _ Q M Fr Ix Zero Run Flow)as High.
assert(Shape:p=Seq YpE(YAk p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(Yqu YpE(YAk p)s t r ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&SetData&Push).
destruct(YgpU s u ev rec M Fr Ix Zero SetData)as(Pres&Slots).
pose proof(YfRf s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as Scratch.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Bu:Yl3 u ev rec).
{ apply(YAp s u ev rec);[|exact Bank].
intros i I;unfold Yl;apply Scratch.
- rewrite Yo by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;cbn in I,J;lia);cbn in I,J;lia. }
pose proof(YI _ _ _ _ SetData M)as Mu.
destruct(YdfG s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu&Vu).
assert(Flow':YaZ r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Yub(YAk p)u t ev rec 1 r(Ydez p Q)Mu Fr(proj1 Iu)Push Flow')as((Et&Ct&_) &Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
assert(Prev:forall i,i<=80 ->Yl t rec i=Yl s rec i).
{ intros i Small;transitivity(Yl u rec i).
- destruct Q as[->| ->];[change(evaluate(discard "stack_push"[YZ1 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[YZ1 1],u)=(r,t))in Push];eapply(YgpT u t _ ev rec r Mu Fr(proj1 Iu)Gap Bu);eassumption.
- unfold Yl;apply Scratch.
+rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
+intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;cbn in J;lia);lia. }
refine(conj Et(conj Ct(conj _(conj _(conj _ _))))).
- intros a([(i&Small& ->)|Hi] &_);[apply Prev;lia|exact(High _(or_intror Hi))].
- intros owns Rt;refine(Yje u t _ _ _ _ _ _(Pres owns Rt)D B _ Keep).
intros k H;apply Keys;unfold YSs;apply List.in_or_app;now right.
- intros i J;rewrite<-(Slots i J);unfold Yl;apply Keep.
destruct(proj1(proj1(proj2 Iu)))as(h&o&f&w&_&_&Max&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Max;pose proof(w2n_lt h);rewrite Yo by(cbn in J;lia);cbn in J;lia.
- intros i H;apply Prev;lia.
Qed.
End Result.
Lemma YgpW(s u t:S)p r bs tx msg fence first:YJv s u p r bs tx msg fence first ->YJv u t p r bs tx msg fence first ->YJv s t p r bs tx msg fence first.
Proof.
intros(_&_&Obs&Pres&Slots&Prev)(A&C&Obs' &Pres' &Slots' &Prev').
refine(conj A(conj C(conj _(conj(Yfc s u t _ _ _ _ _ Pres Pres')(conj _ _))))).
- intros a H;exact(eq_trans(Obs' a H)(Obs a H)).
- intros i H;exact(eq_trans(Slots' i H)(Slots i H)).
- intros i H;exact(eq_trans(Prev' i H)(Prev i H)).
Qed.
End Qbit.
Module Qbiu.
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
Import QaC Qb3 Qbgb Q9e Qbit Qbis Qas Qjm Qb0 QH5 QZ QT QBm QVc Q8d QU QxH QC5 Qaa Qao QaG QbE QqO Qos QQ Qjh QuO QbDo Qaz Qkf QaK Qnl QaQ QN Qat Qap QPy QUX QcN QR7.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import alignment.
Lemma YgpX {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child bound account storage:mapped s ->Ya s(strlit "child")child ->YH child ->Yfs s bound child account storage ->Ybh s child msg ->evaluate(Yiw,s)=(None,t) ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Ycb s t bs tx msg fence first/\ (forall i,List.In i[32;152;160] ->Yl t msg i=Yl s msg i).
Proof.
intros M Ch Fr Access Links Call L.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YXH s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaC YE(Yh guestFn_rollback_child_access)en)as(k&Debit).
set(R:=YS bs pl rows n bo arr tx log builder fence first).
assert(All:forall owns:word 64->N->Prop,Y7 s bs tx msg fence first owns ->Y7(set_locals(locals s)last)bs tx msg fence first owns/\ (forall i,List.In i[32;152;160] ->Yl last msg i=Yl s msg i)).
{ intros owns Rt.
pose proof(Yrm s bs tx msg fence first owns R Rt L)as Rc.
destruct(YfQi en last bs tx msg fence first _ child bound account storage ret k M Name Fr(Yi2 s en bound child account storage eq_refl Access)Links(Yje s en bs tx msg fence first _ Rc eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))ltac:(right;left;left;left;split;reflexivity)ltac:(right;left;right;split;reflexivity)ltac:(right;right;split;reflexivity)Body Debit)as(_&Post&Keep&_).
split.
- apply(Yd3 _ _ _ _ _ _(fun b len=>owns b len \/R b len)owns(fun _ _ O=>or_introl O)).
exact(Yje last(set_locals(locals s)last)bs tx msg fence first _ Post eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl)).
- intros i J;destruct Rt as(h&o&f&w&_&_&_&_&_&FM&MF&FH&_).
unfold Yl;apply(Keep fence(w2n first-w2n fence)_ ltac:(right;right;split;reflexivity)).
unfold YC;pose proof(w2n_lt h);rewrite Yo by(cbn in J;lia);cbn in J;lia. }
split;[intros owns Rt;exact(proj1(All owns Rt))|exact(proj2(All R L))].
Qed.
Theorem YgpY(s u t:state 64 HostMemory.HostMemory)child parent previous r bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in Yfj bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybh s parent msg ->mapped u ->Ya u(strlit "child")child ->Yew u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yae u parent ->Yl3 u parent previous ->Yl u parent 216=Word(n2w 0) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->evaluate(Yki,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->YJv u t parent previous bs tx msg fence first.
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Active Buf Bank Zero View Run Flow.
assert(Valid:Yzn u parent bs pl rows n bo arr tx log builder msg fence first)by(now left).
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(Yqu Yiw _ _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
destruct(YaC YE Yiw u)as(k&W).
destruct(Yf6L s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Roll W)as(_&Ja&Ia&Va&High&_).
pose proof(YI _ _ _ _ Roll M)as Ma.
destruct(Yqu YWO _ _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(Yqu Yqy _ _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(YoR,a)=(None,c)).
{ unfold YoR;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(Ydf1 a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(Yf63 a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account)as Vc.
pose proof(YI _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.
assert(FC:Yl c parent 216=Word(n2w 0)).
{ pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->Yl c parent i=Yl u parent i).
{ intros i I;unfold Yl;rewrite(YNE a c parent None(proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
rewrite(Keep 216 ltac:(tauto));exact Zero. }
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YF in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Ru:Yfs u bound child x y).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold Yfs;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(Yij s u bound x Mem Dom Be Ra)(conj(Yij s u bound y Mem Dom Be Rb)Sep)))))). }
destruct(YgpX u a bs pl rows n bo arr tx log builder msg fence first child bound x y M Name Fc Ru(Yox s u child msg Mem Links)Roll(proj1(proj1(proj2 Active))))as(Ra&Sa).
destruct(evaluate_invariants _ _ _ _ Account)as(D&_&B&_).
assert(Word:forall q,scratchStart<=w2n q ->YB8 parent q ->memory c q=memory u q).
{ intros q H Away;rewrite(YNE a c parent None(proj1 Ma)Act Account q Away).
rewrite High by exact H;now rewrite Mem. }
assert(Heap:forall q,w2n q+8<=scratchStart ->memory c q=memory a q).
{ intros q H;apply(YNE a c parent None(proj1 Ma)Act Account).
intros i I;apply Yq3;[exact Fr|destruct I as[<-|[<-|[<-|[<-|[]]]]];lia|lia]. }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Prev:forall i,i<=80 ->Yl c previous i=Yl u previous i).
{ intros i Small;unfold Yl;apply Word.
- rewrite Yo by(pose proof(w2n_lt parent);lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Bc:Yl3 c parent previous).
{ apply(YAp u c parent previous);[|exact Bank].
intros i J;unfold Yl;apply Word.
- rewrite Yo by(change(dimword 64)with 18446744073709551616;cbn in J;lia);lia.
- intros j H Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct J as[<-|[<-|[<-|[]]]];destruct H as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
refine(YgpW u c t parent previous bs tx msg fence first _(YgpV bs pl rows n bo arr tx log builder msg fence first c t YBc parent previous r(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC End Flow)).
refine(conj(proj1(proj1 Ic))(conj(proj1(proj2(proj1 Ic)))(conj _(conj _(conj _ _))))).
- intros q([(i&Small& ->)|Hi] &_);[apply Prev;lia|apply Word;[lia|]].
intros j H Eq;subst q;destruct H as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo in Hi by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros owns Rt;exact(Yje a c _ _ _ _ _ _(Ra owns Rt)D B(fun key _=>Y92 a c None key(proj1 Ma)Account)Heap).
- intros i J;rewrite<-(Sa i J);unfold Yl;apply Heap.
destruct(proj1(proj1(proj2 Ia)))as(h&o&f&w&_&_&Max&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Max;pose proof(w2n_lt h);rewrite Yo by(cbn in J;lia);cbn in J;lia.
- intros i H;apply Prev;lia.
Qed.
End Qbiu.
Module Qbiv.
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
Import Qbgk Qbgi QbRb Qbgc QbQu Qui Qbgb Qbiu Q9e Qbit Qbis QXd Qas QZ Qaa QaG QbE QqO Qos QQ QLb QP8 Qcn Qab QaQ QN QdS QLN Qbbc Qbbe Q62.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YgpZ(before s z head:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address child rec parent prev message result rest:mapped s ->Yl3 s parent prev ->YDD bs pl rows n bo arr tx log buf msg fence first s ->YsA before s child rec parent prev(n2w 2)message rest -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->Ygke head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result -> ~YRT head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result ->Ygkl s bs tx msg fence first parent prev z.
Proof.
intros M Bank(Joint&ev&r&p&pr&k&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&_) (_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink)Flow(en&mid&Path&Frame&K&Ch&Ms&Pre&Le&Ge&Failed)Fail.
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Pl);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
destruct(Failed Fail)as(Gm&Protection&Records&Flag&Pres&Replay&u&last&At&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer&Initial).
pose proof(YgkZ s en mid child Frame Protection)as Safe.
pose proof Safe as(Keep&Keys).
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(Keep a H(YMY child a Fc(or_intror L)))).
assert(St:Ya7 mid child rec).
{ split;[unfold YF;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(Ygkb s mid child child Safe Fc(or_introl eq_refl)Pl). }
set(builder:=BuilderKeyBuffer buf)in*.
destruct(YAX s en mid bs tx msg(Yz0 s en bs tx msg Frame)Replay(YRL s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads&Cells).
assert(Jm:Yfj bs pl rows n bo arr tx log builder msg fence first mid).
{ pose proof(Yqf mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
refine(Yg5q mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YF in E;rewrite A in E;injection E as<-.
exact(recovery_buffer s mid child child Safe Fc(or_introl eq_refl)B).
- destruct Joint as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YF in E;rewrite A in E;injection E as<-.
exact(Ygkc s mid child child Safe Fc(or_introl eq_refl)msg Cells Links). }
pose proof(Ygkc s mid child parent Safe Fr(or_intror Above)msg Cells Parent)as Pm.
assert(Mid:mapped mid)by(exact(YI _ _ _ _ Pre ltac:(change(mapped(Yj en));rewrite Frame;exact M))).
assert(Um:mapped u)by(change(mapped(Yj u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yl mid parent i=Yl s parent i).
{ intros i L;unfold Yl;apply Hi;destruct Fr as(H&EndP&_);rewrite Yo by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YWm mid parent).
{ apply(Ydev s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YRX mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(YfO mid parent prev)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yl u child 160<>panSem.Word(n2w 0)).
{ unfold Yl;rewrite Mem;exact Flag. }
refine(Ygkm s bs tx msg fence first parent prev last z(eq_sym End)_).
refine(proj1(Ygkn s bs tx msg fence first parent prev Low Gap Limit u last child ew result Um Ku Cu Eu Fu Fr(proj1 Initial)_ Flow Dispatch)).
intros x y o Eq Name Arm Ok.
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yew x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Bx:Yae x parent).
{ apply(Yjs mid x parent);[rewrite(f_equal(@globals _ _)X:globals x=globals(YfO mid parent prev));unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yl;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr(or_intror Above)Buf). }
assert(Rx:Yl3 x parent prev).
{ apply(YAp s x parent prev);[|exact Bank].
intros i I;unfold Yl;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Zero:Yl x parent 216=panSem.Word(n2w 0)).
{ unfold Yl;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal(@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal(@be _ _)X:be x=be mid);reflexivity. }
destruct(YgWa mid x y child parent prev o bs pl rows n bo arr tx log buf msg fence first Jm(proj1 St)Fr Low Gap Pm Mx Name Ix Bx Zero View Arm Ok)as(Ky&Ry&Hy).
assert(Kx:YfW mid x tx msg).
{ pose proof(YgWT bs pl rows n bo arr tx log builder msg fence first mid(proj1(proj1(proj1 Jm))))as Room.
refine(proj1(YgWS tx msg mid x Room(f_equal(@memaddrs _ _)X) (f_equal(@be _ _)X)_ _)).
- rewrite(f_equal(@globals _ _)X:globals x=globals(YfO mid parent prev)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros;now rewrite MemX. }
split;[|exact Ry].
refine(conj _(conj(Yho s en y tx msg(YgV s en tx msg Frame) (Yho en mid y tx msg Records(Yho mid x y tx msg Kx Ky)))_)).
2:{ intros a W;rewrite(Hy a W),MemX;apply Hi;destruct Fr as(L&Roof&_);destruct W as[->|H];try rewrite Yo by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
exact(YgpW s x y _ _ _ _ _ _ _(Ygjy s u x _ _ _ _ _ _ _ Eq Initial) (YgpY mid x y child parent prev o bs pl rows n bo arr tx log buf msg fence first Jm(proj1 St)Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok)).
Qed.
End Qbiv.
Module Qbiw.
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
Import QzT QbOU Qas Qb0 QZ QU Qmo Qaa Qao QaG Qsy QbE QaP QqO Qos QUD QQ QbA9 QzF QuO QRn QB6 Qaz QtH QJ Qbu Q4M QN QSd Qap QdS Q8T QAc QUX QbRc QR7.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem Ygpa {F}(head s u v:state 64 F)child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in Yfj bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybh s parent msg ->mapped u ->Ya u(strlit "child")child ->Yew u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yae u parent ->holds(suspended_output parent rec)(memory s) -> (memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G u ->w2n child+280<=w2n parent -> (forall hp old fresh warm,YYq u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->let P:=Yfyy bs tx msg((old++fresh)++warm)parent fence in Yjl u parent P/\YvC u P) ->Ya u(strlit "out_start")(Y8(memory s)rec 72) ->Ya u(strlit "out_size")(Y8(memory s)rec 80) -> (p=Yki \/p=YlU) ->evaluate(p,u)=(None,v) ->w2n child+280<=w2n previous ->Yae s parent ->YxU v scratchStart(w2n previous).
Proof.
intros builder G Joint Ch Fr Low Gap Parent M Name Active Buf SO View Pl Bo Gu Above Sites Hoff Hsize Which Arm Ahead Original.
pose proof View as View';injection View' as Mem Dom Be.
destruct SO as(Zero&_&Win).
assert(Valid:Yzn u parent bs pl rows n bo arr tx log builder msg fence first)by(left;unfold Yl;rewrite Mem;exact Zero).
assert(Prefix:forall f z,(f=Yiw \/f=Ydm) ->evaluate(f,u)=(None,z) ->Yew z parent previous bs pl rows n bo arr tx log builder msg fence first/\ Yzn z parent bs pl rows n bo arr tx log builder msg fence first/\Yf6M u z parent).
{ intros f z Case Run.
assert(Post:Yew z parent previous bs pl rows n bo arr tx log builder msg fence first/\ Yzn z parent bs pl rows n bo arr tx log builder msg fence first/\ (forall i,YnG i ->Yl z parent i=Yl u parent i)).
{ destruct Case as[->| ->].
- destruct(YaC YE Yiw u)as(k&W).
destruct(Yf6L s u z child parent previous k bs pl rows n bo arr tx log builder msg fence first Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Run W)as(_&_&Iz&Vz&High&_).
split;[exact Iz|split;[exact Vz|]].
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
intros i Off;unfold Yl;rewrite Mem;apply High;destruct Off as[->|[->| ->]];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(Yfyz head u z child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop M Fr Above Name Active Pl Bo Gu Sites Run)as(_&Iz&Fields).
split;[exact Iz|split].
+left;rewrite Fields by(unfold YBp;cbn;tauto);unfold Yl;rewrite Mem;exact Zero.
+intros i Off;apply Fields;destruct Off as[->|[->| ->]];unfold YBp;cbn;tauto. }
destruct Post as(Iz&Vz&B);split;[exact Iz|split;[exact Vz|split;[exact B|]]].
apply(Yjs u z parent);[|exact B].
exact(pre_keys f u z None(proj1 M)ltac:(destruct Case as[->| ->];cbn;tauto)Run _(or_introl eq_refl)). }
destruct(Yf6P u v p parent previous None bs pl rows n bo arr tx log builder msg fence first Which M Fr Prefix Arm(or_introl eq_refl))as(Fields&Transfer).
assert(Pair:Yew v parent previous bs pl rows n bo arr tx log builder msg fence first/\Yzn v parent bs pl rows n bo arr tx log builder msg fence first).
{ refine(Yg8V p u u v p child parent previous None bs pl rows n bo arr tx log builder msg fence first Which M M Fr Name(reached_root _ _)Active Valid _ Arm(or_introl eq_refl)).
intros f z Case _ Run;destruct(Prefix f z ltac:(tauto)Run)as(A&B&_);auto. }
destruct Pair as(((Ev&Cur&Emp&StackP) &Handles) &Vw).
assert(Words:forall key,(key=strlit "out_start" \/key=strlit "out_size") ->FLOOKUP(locals v)key=FLOOKUP(locals u)key).
{ intros key Keys;refine(Ymy key p _ u v None Arm Logic.I);destruct Keys as[->| ->],Which as[->| ->];vm_compute;reflexivity. }
refine(YfSH v parent previous(Y8(memory s)rec 80) (Y8(memory s)rec 72) (YI _ _ _ _ Arm M)Fr Ev _ _ _ _).
- unfold buffer_below_rec,Y8;unfold Yl in Fields.
rewrite !Fields by(unfold YnG;auto);rewrite Mem.
destruct Original as(fp&Fp&Lo&Room&End).
destruct Joint as(_& (e&rr&aa&ak&_&_&_& (Ac&_&_&Stack0) &_) &_).
unfold YF in Ac,Ch;rewrite Ch in Ac;injection Ac as<-.
destruct Stack0 as(base&sp&cap&cursor&top&_&_&_&_&_&_&_&_&Fc&_&Ct&Bound).
rewrite Fp in Fc;injection Fc as<-.
exact(conj Lo(conj Room(N.le_trans _ _(w2n previous)End ltac:(lia)))).
- unfold Ya;rewrite Words by auto;exact Hsize.
- unfold Ya;rewrite Words by auto;exact Hoff.
- destruct Win as[Z|Fit];[now left|right;right].
unfold Y8;unfold Yl in Fields;rewrite Fields by(unfold YnG;auto);rewrite Mem;exact Fit.
Qed.
End Qbiw.
Module Qbix.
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
Import Qb3 Q97 QbbU QZ QU Qmo Qaa Qao QfB QqO QUD QeG QQ QX4 QeC QN Qat QbAB QbAC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem Ygpb {F}(u t:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first frames:Ycx u bs tx msg fence first frames ->List.In(parent,previous)frames ->YcF u parent previous ->mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yew u parent previous bs pl rows n bo arr tx log builder msg fence first ->YJ8 u parent bs pl rows n bo arr tx log builder msg fence first ->Yvl u parent fence ->evaluate(Ydm,u)=(None,t) ->Ycb u t bs tx msg fence first/\ (forall i,List.In i[32;152;160] ->Yl t msg i=Yl u msg i).
Proof.
intros C In Pk M Fr Above Ch I Logs Floor Run.
destruct(YB4 u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_&_&_&MF&FH&_).
destruct(Yf6V u t hp M Ptr Al Limit Run)as(top&P&A&Span).
assert(Keep:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory u a).
{ intros a Cell.
exact(YgW9 u t child parent previous bs pl rows n bo arr tx log builder msg fence first frames C In Pk M Fr Above Ch I Logs Floor hp old fresh warm L Run a(or_introl(or_introl(or_introl(or_introl Cell))))). }
split.
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Y1N u t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm(proj1 L)P A Span _ _ D B Keep);refine(Yf6R u t None _ _(proj1 M)Run);cbn;auto.
- intros i Off;unfold Yl;apply Keep;right;right;left.
pose proof(w2n_lt hp);unfold YC;rewrite Yo by(cbn in Off;lia);cbn in Off;lia.
Qed.
End Qbix.
Module Qbiy.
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
Import Qlk Qbgb Qbix Q97 Qbba QIr QZ QT QbAW QbAT QU QDE QD7 Q8K Qmo Qaa Qao QfB QaG QaP QqO QUD QQ Q3Z QRn QB6 QwD QgC Qaz QX4 QJ Qbu Q4E QeC QN QBx QbRR Qap QbAB QPy Qae Qba Qad.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem Ygpc {F}(s t:state 64 F)parent child hp(P:footprint):mapped s ->YH parent ->w2n child+280<=w2n parent ->YF s parent ->Ya s(strlit "child")child ->Yn s hp ->w2n hp<=w2n Yy ->(forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a) ->P(parent+n2w 88)%w ->(forall a,P a ->YB8 parent a/\a<>(parent+n2w 96)%w) ->Yjl s parent P ->YvC s P ->evaluate(Ydm,s)=(None,t) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Gap Ev Ch Hp Hi Band Pub Away Own Union Run.
pose proof(YbO4 Ydm s s t child None(proj1 M)Ch(reached_root _ _)Run(or_introl eq_refl))as Visit.
destruct(YaC YE Ydm s)as(k&W).
destruct(YBE _ _ _ _ _ Run W)as(vs&body&ls&sh&rv&z&cost&Args&L&Call&Work& -> &_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
set(en:=YaxU s child)in*;change(evaluate(Yh guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z))in Call.
exact(Yg7V s en z parent child hp rv P M Visit Fr Gap Ev Ev eq_refl Hp Hi Band Pub Away Own Union Call).
Qed.
Theorem Ygpd {F}(u t:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first frames:Ycx u bs tx msg fence first frames ->List.In(parent,previous)frames ->YcF u parent previous ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yew u parent previous bs pl rows n bo arr tx log builder msg fence first ->YJ8 u parent bs pl rows n bo arr tx log builder msg fence first ->Yvl u parent fence ->evaluate(Ydm,u)=(None,t) ->forall i,i<=80 ->Yl t previous i=Yl u previous i.
Proof.
intros C In Pk Low Gap Mu Fr Above Ch I Logs Floor Run i Small.
destruct(YB4 u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&_&Limit&_).
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
set(P:=fun a=>a=(parent+n2w 88)%w \/a=(previous+n2w i)%w).
assert(Where:forall a,P a ->w2n a=w2n parent+88 \/w2n a=w2n previous+i).
{ intros a[->| ->];rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);tauto. }
assert(High:forall a,P a ->scratchStart<=w2n a)by(intros a A;specialize(Where a A);lia).
assert(Away:forall a,P a ->YB8 parent a/\a<>(parent+n2w 96)%w).
{ intros a A;specialize(Where a A);split;[intros j J Eq|intro Eq];subst a.
- destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo in Where by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Yo in Where by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof Pk as(tab&kk&nn&oo&cc&sz&st&Htab&Ready&Order0&OwnLog&Bound&Later&Clear).
pose proof Order0 as(_&O0&N0&K0&Tb).
assert(Log:Yjl u parent P).
{ destruct OwnLog as(l&data&count&cap&Slot&Vec&Ll&Top&Pos&Fit&Span&Apart).
exists l,data,count,cap;repeat first[split;[assumption|]].
specialize(Later l Slot).
destruct(Clear l data cap Slot(proj1 Vec) (proj2(proj2 Vec))ltac:(pose proof(w2n_lt l);lia))as(Higher&Lower).
intros a A[(j&J& ->)|Cell];specialize(Where _ A).
- cbn in J;rewrite Yo in Where by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
- destruct(N.lt_ge_cases(w2n data)scratchStart)as[Heap|Scratch];[|specialize(Higher Scratch);lia].
destruct(Lower Heap(cap-1)ltac:(lia))as((h&_&Edge&Max) &_).
change(w2n h<=scratchStart)in Max;pose proof(High a A);lia. }
assert(Union:YvC u P).
{ pose proof(Yf8E u parent previous(Yfh u parent previous Pk))as Own0.
assert(Etab:Y8(memory u)parent 136=tab)by(unfold Y8;unfold Yl in Htab;now rewrite Htab).
assert(D0:QbAW.parent_deletion_sites u bs tx msg((old++fresh)++warm)parent).
{ apply(Yf86 u parent hp bs tx msg((old++fresh)++warm)Mu Fr(proj1(proj1 I))Ptr Limit).
destruct(Yf87 u u parent Own0 eq_refl eq_refl(fun _ A=>A))as(Own&keys&nodes&ord&cap&size&stride&R&Order).
split;[exact Own|split;[exact(YfQc u parent child Mu(proj1(proj1 I))Ch Above Fr)|]].
exists keys,nodes,ord,cap,size,stride;split;[exact R|split;[exact Order|]].
rewrite Etab in R|- *;intros ns Ns Lo a A.
exact(YfGi u bs pl rows n bo arr tx log builder msg fence first frames parent previous hp old fresh warm C In L tab Htab keys nodes ord cap size stride R ns Ns Lo a A). }
intros en dst src At D S;right;right;right.
destruct(Yf7x u en parent dst(proj1 Mu)(proj1(proj1 I))At D)as(caller&Call&Mem2&Dom2& ->).
destruct(D0 caller Call Dom2)as(Field&keys&nodes&ord&cap&size&stride&R&Order&Keep&_).
assert(E:Y8(memory caller)parent 136=tab)by(rewrite<-Etab;unfold Y8;now rewrite Field).
rewrite E in D|- *;rewrite Etab in R,Order,Keep.
destruct(Yf7s u en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Mu L At)as(stop&Ptr' &Lo&Hi).
assert(Re:Ynq en tab kk nn oo cc sz st).
{ refine(YVb u en tab kk nn oo cc sz st Ready(YbJ _ _ _ _ At)_ _).
- intros low(h&H&B&_);change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Ptr;rewrite Ptr in H;injection H as<-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
exists kk,nn,oo,cc,sz,st;split;[exact Re|].
intros a A;specialize(Where _ A).
split;[change(w2n Yy)with scratchStart;lia|unfold YFc,YtG;lia]. }
exact(Ygpc u t parent child hp P Mu Fr Above(proj1(proj1 I))Ch Ptr Limit(fun a A=>or_intror(High a A)) (or_introl eq_refl)Away Log Union Run _(or_intror eq_refl)).
Qed.
Theorem Ygpe(u t:state 64 HostMemory.HostMemory)child parent previous bs pl rows n bo arr tx log builder msg fence first frames:Ycx u bs tx msg fence first frames ->List.In(parent,previous)frames ->YcF u parent previous ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yew u parent previous bs pl rows n bo arr tx log builder msg fence first ->YJ8 u parent bs pl rows n bo arr tx log builder msg fence first ->Yvl u parent fence ->evaluate(Ydm,u)=(None,t) ->YJv u t parent previous bs tx msg fence first.
Proof.
intros C In Pk Low Gap M Fr Above Ch I Logs Floor Run.
destruct(Ygpb u t child parent previous bs pl rows n bo arr tx log builder msg fence first frames C In Pk M Fr Above Ch I Logs Floor Run)as(Pres&Slots).
pose proof(Ygpd u t child parent previous bs pl rows n bo arr tx log builder msg fence first frames C In Pk Low Gap M Fr Above Ch I Logs Floor Run)as Words.
pose proof(proj1 I)as(Ev&Cur&_).
refine(conj _(conj _(conj _(conj Pres(conj Slots _))))).
- unfold YF;rewrite(Yf6R u t None(strlit "ev")ltac:(cbn;auto) (proj1 M)Run);exact Ev.
- rewrite(Yf6R u t None(strlit "cur_cont")ltac:(cbn;auto) (proj1 M)Run);exact Cur.
- intros a([(i&Small& ->)|Hi] &_);[apply Words;lia|].
exact(YgWM u t child parent previous bs pl rows n bo arr tx log builder msg fence first frames C In Pk M Fr Above Ch I Logs Floor Run a(or_intror Hi)).
- intros i J;apply Words;lia.
Qed.
End Qbiy.
Module Qbiz.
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
Import QzT Qbgb Q9e Qbit Qbis Qbiy QbOU Q97 Qas QZ QBm QU QC5 Qyh Qmo Qao QfB QqO QQ QzF QX4 QeC QN Q8T.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Ygpf(head u v:state 64 HostMemory.HostMemory)child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yew u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yl3 u parent previous ->Yl u parent 216=Word(n2w 0) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->Ycx u bs tx msg fence first[(parent,previous)] ->YcF u parent previous ->YJ8 u parent bs pl rows n bo arr tx log builder msg fence first ->Yvl u parent fence ->evaluate(YlU,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->YJv u v parent previous bs tx msg fence first.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu Logs Fu Arm Ok.
pose proof(Y9y u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
unfold YlU in Arm.
destruct(Yqu Ydm YuW _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
destruct(Yfyz head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_&Ic&Fields).
assert(ZeroC:Yl c parent 216=Word(n2w 0))by(rewrite Fields by(unfold YBp;cbn;tauto);exact Zero).
assert(Bc:Yl3 c parent previous).
{ apply(YAp u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold YBp;cbn in Hit|- *;tauto. }
exact(YgpW u c v parent previous bs tx msg fence first(Ygpe u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Low Gap Mu Fr Above Ch Iu Logs Fu Succ) (YgpV bs pl rows n bo arr tx log builder msg fence first c v YuW parent previous o(or_intror eq_refl) (YI _ _ _ _ Succ Mu)Fr Low Gap Bc Ic ZeroC Tail Ok)).
Qed.
End Qbiz.
Module Qbj0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import Qbbb Qbgb Q9e Qbis Qas QZ Qaa Qao Qbn QQ QzF QsB Qnl QN QLm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Qbc7 Qbgk QbY2 Qbbc Qbit Qcn QaG Qab Qbc6.
Theorem creation_result(s t:S)ev rec r bs tx msg fence first:mapped s ->YH ev ->Ya7 s ev rec ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yl3 s ev rec ->record_room tx msg s ->evaluate(YJR,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->Ygkl s bs tx msg fence first ev rec t/\record_room tx msg t.
Proof.
intros M Fr(Act&Cur& (empty&Emp) &Stack)Low Gap Bank Room Run Flow.
destruct(YgY8 s t r ev empty(proj1 M)Act Emp Run Flow M)as(x&z&Mx&G&Dx&Bx&Clear&Push&End).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yl x ev i=Yl s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yo in Eq by lia;lia. }
pose proof(YAp s x ev rec Slots Bank)as Bk.
assert(Sx:Ya7 x ev rec).
{ split;[unfold YF;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base&sp&cap&fp&top&L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
assert(Flow':YaZ r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Yub push_address x z ev rec 1 r ltac:(vm_compute;reflexivity)Mx Fr Sx Push Flow')as((Ez&Cz&_) &Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
assert(W:forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros a A;rewrite(Keep a A);apply Clear;intros i I Eq;subst a;cbn in I;rewrite Yo in A by lia;lia. }
assert(Prev:forall i,i<=80 ->Yl z rec i=Yl s rec i).
{ intros i Small;rewrite(YgpT x z[Var Local(strlit "av")]ev rec r Mx Fr Sx Gap Bk Push Flow i Small).
apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Yo in Eq by lia;lia. }
assert(High:forall a,Y7H ev a ->memory z a=memory s a).
{ intros a A;rewrite(YgWP x z[Var Local(strlit "av")]ev rec r Mx Fr Sx Push Flow a A).
apply Clear;intros i I;apply(proj2(YgWN ev a Fr A));cbn in I;lia. }
destruct(YgWS tx msg s z Room(eq_trans D Dx)(eq_trans B Bx)ltac:(rewrite G in Keys;apply Keys;cbn;tauto)W)as(Calls&RoomZ).
apply(good_frame s bs tx msg fence first ev rec z t End).
refine(conj(conj _(conj Calls High))RoomZ).
refine(conj Ez(conj Cz(conj _(conj _(conj _ _))))).
- intros a([(i&Small& ->)|Hi] &_);[apply Prev;lia|exact(High _(or_intror Hi))].
- intros owns Rt;refine(Yje s z _ _ _ _ _ _ Rt(eq_trans D Dx)(eq_trans B Bx)_ W).
intros k H;rewrite G in Keys;apply Keys;unfold YSs;apply List.in_or_app;now right.
- intros i J;unfold Yl;apply W.
destruct Room as(h&_&Max&EndM&_);pose proof(w2n_lt h);cbn in J;rewrite Yo by lia;lia.
- intros i I;apply Prev;lia.
Qed.
End Qbj0.
Module Qbj1.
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
Import QzT Q9e Qbit Qbis Qbiy QbOU Q97 Qas QBm QU QC5 Qmo Qao QfB QqO QQ QzF QX4 QeC QN Q8T Qbj0 Qbgk Qbbc QLN Qbbd Qbba Qbc6 QXw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Ygpg(head u v:state 64 HostMemory.HostMemory)child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yew u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yl3 u parent previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->Ycx u bs tx msg fence first[(parent,previous)] ->YcF u parent previous ->YJ8 u parent bs pl rows n bo arr tx log builder msg fence first ->Yvl u parent fence ->evaluate(YAw,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Ygkl u bs tx msg fence first parent previous v/\record_room tx msg v.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Pl Bo Gu Cu Pu Logs Fu Arm Ok.
pose proof(Y9y u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(Yqu Ydm YJR _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
destruct(Yfyz head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_&Ic&Fields).
assert(Bc:Yl3 c parent previous).
{ apply(YAp u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold YBp;cbn in Hit|- *;tauto. }
destruct(creation_result c v parent previous o bs tx msg fence first(YI _ _ _ _ Succ Mu)Fr(proj1 Ic)Low Gap Bc(YgWT bs pl rows n bo arr tx log builder msg fence first c(proj1(proj1(proj2 Ic))))Tail Ok)as((Exit&Calls&High) &Room).
pose proof(YgWY u c child parent previous bs pl rows n bo arr tx log buf msg fence first Mu Fr Above Ch Iu Sites Succ)as Records.
refine(conj(conj(YgpW u c v parent previous bs tx msg fence first(Ygpe u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Low Gap Mu Fr Above Ch Iu Logs Fu Succ)Exit) (conj(Yho u c v tx msg Records Calls)_))Room).
intros a W;rewrite(High a W).
exact(YgWM u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu Succ a W).
Qed.
End Qbj1.
Module Qbj2.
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
Import Qb3 QJD QZ Qao QfB QwD QgC QaS QeC Qma QN Qat.
Open Scope N_scope.
Local Opaque Yi evaluate.
Lemma Ygph {F}(x s:state 64 F)bs tx msg fence first p r:YH p ->memaddrs s=memaddrs x -> (forall low,YaK low(globals x) ->YaK low(globals s)) ->Ycb x s bs tx msg fence first ->Ycx x bs tx msg fence first[(p,r)] ->YcF x p r ->Yko x bs tx msg fence first p -> (forall a,w2n r+104<=w2n a ->memory s a=memory x a) -> (forall b len,YeO x p b len ->forall a,YC b len a ->Yev x p a ->memory s a=memory x a) ->Ycx s bs tx msg fence first[(p,r)] /\YcF s p r/\Yko s bs tx msg fence first p.
Proof.
intros Fr D Mono Pres(owns&R&Seg)Full Log High Low.
assert(K:forall a,Yev x p a ->memory s a=memory x a).
{ intros a A;pose proof R as(hp&os&fs&ws&H&_).
pose proof(Yfh x p r Full)as Pair.
destruct(Yf8H x p r hp Pair H Fr a A)as[Bound|Above];[|exact(High a Above)].
destruct(YK6 x p r hp a Pair Fr H A Bound)as(b&len&Rg&Cont).
exact(Low b len Rg a Cont A). }
split.
- exists owns;split;[exact(Pres owns R)|].
intros q u[Eq|[]]b len T;injection Eq as<- <-.
exact(Seg p r(or_introl eq_refl)b len(YfGp x s p r b len Full K T)).
- split;[exact(Yop x s p r Full D Mono K)|].
intros l data cap Slot Data Cap Small Heap.
destruct Full as(tab&keys&nodes&ord&max&size&stride&Tab&_).
assert(P:Yl x p 88=panSem.Word l).
{ rewrite<-Slot;unfold Yl;symmetry;apply K;left;exists tab;split;[exact Tab|now left]. }
assert(Hd:forall i,List.In i[0;8;16] ->Yl s l i=Yl x l i).
{ intros i I;unfold Yl;apply K;right;exists l;split;[exact P|exists i;auto]. }
rewrite Hd in Data,Cap by(cbn;auto).
destruct(Log l data cap P Data Cap Small Heap)as(B&X&T&O).
split;[exact B|exists X;exact(conj(Pres X T)O)].
Qed.
End Qbj2.
Module Qbj3.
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
Import Qbgb Qbgj QZ Qta Qag QU QXw Qck QsL Qyh Qao QaG QK6 QQ Qab QN QcG Qbbc Qbbf Qbgk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(base:S)(bs tx msg fence first parent prev:word 64).
Context(Low:scratchStart<=w2n prev)(Gap:w2n prev+104<=w2n parent)(Limit:w2n msg+176<=scratchStart).
Let Good:=fun s=>Ygkl base bs tx msg fence first parent prev s/\record_room tx msg s.
Lemma normal_creation_choice(s t:S)child empty o:Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yl s child 160=panSem.Word(n2w 0) -> (forall x u,Yj x=Yj s ->Ya x(strlit "child")child ->Ya x(strlit "empty")empty ->evaluate(YAw,x)=(o,u) ->Good u) ->evaluate(YjG,s)=(o,t) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros Kind Child Empty Flag Arm Body GoodFlow.
set(x:=set_var(strlit "empty")(ValWord empty)s).
assert(G:eval s YVf=Some(ValWord(n2w 1)))by(unfold YVf;cbn[eval];rewrite Kind;reflexivity).
let other:=eval cbv delta[YjG Yeo]iota beta zeta in(match YjG with If _ _ b=>b|_=>panLang.Skip end)in change(evaluate(If YVf YbOI other,s)=(o,t))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite G in Body.
change(evaluate(YbOI,s)=(o,t))in Body;rewrite(proj1 create_choice_shape)in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
change(eval s(Var Global(strlit "evm_empty")))with(FLOOKUP(globals s)(strlit "evm_empty"))in Body;rewrite Empty in Body.
assert(Sh:bool_decide(One=shape_of(ValWord empty))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in Body.
change(set_locals(locals s|+ (strlit "empty",ValWord empty))s)with x in Body.
destruct(evaluate(YbOJ,x))as[r v]eqn:Choice;injection Body as<- <-.
assert(Cx:Ya x(strlit "child")child)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
set(test:=Cmp NotEqual(YlC 160)(panLang.Const(n2w 0)):exp 64).
rewrite(proj2 create_choice_shape),evaluate_eqn in Choice;cbn[evaluate_body]in Choice;fold test in Choice.
assert(Read:exists err,eval x(YlC 160)=Some(ValWord err)).
{ unfold test in Choice;cbn[eval]in Choice;destruct(eval x(YlC 160))as[[[w]| | ]|]eqn:R;try(eexists;reflexivity);injection Choice as<- <-;destruct GoodFlow as[Bad|[val Bad]];discriminate Bad. }
destruct Read as(err&E).
pose proof(YmE _ _ _ _(QU.Ybg x _ _(n2w 160)Cx)E)as Cell.
change(Yl s child 160=panSem.Word err)in Cell.
rewrite Flag in Cell;injection Cell as<-.
assert(T:eval x test=Some(ValWord(n2w 0)))by(unfold test;cbn[eval];rewrite E;reflexivity).
rewrite T in Choice;change(evaluate(YAw,x)=(r,v))in Choice.
assert(Ex:Ya x(strlit "empty")empty)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
eapply good_frame with(s:=v);[reflexivity|exact(Arm x v eq_refl Cx Ex Choice)].
Qed.
Theorem Ygpi(s t:S)child empty r:mapped s ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yl s child 160=panSem.Word(n2w 0) ->YH parent ->YF s parent -> (forall x u o,Yj x=Yj s ->Ya x(strlit "child")child ->Ya x(strlit "empty")empty ->evaluate(YAw,x)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u) -> ((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->evaluate(Yeo,s)=(Some r,t) ->Good t.
Proof.
intros M K Ch Empty Flag Fr Act Arms Flow Run.
assert(Keep:forall u o,evaluate(YjG,s)=(o,u) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u).
{ intros u o B F;exact(normal_creation_choice s u child empty o K Ch Empty Flag(fun x z E C Emp R=>Arms x z o E C Emp R F)B F). }
change(evaluate(Seq YjG YjE,s)=(Some r,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YjG,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiD YjG eq_refl _ _ _ Prefix).
+exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YI _ _ _ _ Prefix M)as Mu.
assert(Ev:YF u parent).
{ unfold YF;rewrite(Yap _ _(proj1 active_writer_table)(YjG,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
destruct(Keep u None Prefix(or_introl eq_refl))as((X&C&W) &Room).
destruct(YgWd base tx msg parent u t _ Mu Fr Ev Run(conj C(conj Room W)))as(Ct&Rt&Wt).
exact(conj(conj(Ygki base bs tx msg fence first parent prev Low Gap Limit u t _ Mu Fr Ev Run X) (conj Ct Wt))Rt).
Qed.
End Dispatch.
End Qbj3.
Module Qbj4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnK Qb8t Qb8u Qui Qas QZ QT QU Qaa QaE QQ Qac QJ Qcy QkY QDq Qj1 Qajc QN Qat QB7 Qau QrE QG Qae Qfk QcN Qab QbgJ QbC Qb8f QjN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Ygpj {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first(packet:word 64)address off tab key value ret:let builder:=BuilderKeyBuffer buf in mapped start ->YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->List.In off[16;48;64] ->Yl s tx off=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->reached QG.entry_call start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->YkQ s t/\YrU s t bs tx msg/\YFN s t bs tx msg fence first.
Proof.
intros builder Ms(prior& (rn&L&N&_&D&_& (hp&old&fresh&warm&Lay) &O&Ext&Cv) &_)Before After Field Slot T K V At Run.
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&Gr&_).
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&Journal&Cap&_) &_).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YEG QG.entry_call start s t hp log tab key value ret M H Lim Fit Journal Cap T K V At Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
pose proof(path_mapped _ _ _ _ Ms AtE)as Me.
destruct(Yf1R s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior L tab Lay Ext Cv ltac:(left;exists off;split;[cbn in Field;cbn;tauto|exact Slot]))as(r&Addr&Ready&Apart).
destruct(O hp rn H N off Field)as(q&Sq&Tr&Far&_).
assert(q=r)by(apply(Ya9 s hp hp q r(proj1 Tr)Ready);congruence).
subst q.
assert(Hen:Yn en next).
{ unfold Yn;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Rs:YaR en next r).
{ apply(YY8 en hp next r);[|exact(proj1 Span)].
apply(YeU s en hp r Tr De Be).
intros b len a Seg C.
pose proof(Yjm s hp r b len Tr Seg).
pose proof(Far log YP b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold YC,YU in*;lia. }
rewrite<-Addr in Te.
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byt&_).
destruct(YpX en fin next rv Me Hen Aln(proj2 Span)Ev)as(Keys&top&P&_&Grow).
split.
{ refine(Ypz s fin t _(Ynr fin t Ft)).
split.
- intros a Hi;rewrite(YM2 en fin next r key value rv(proj1 Rs)Hen(proj2 Span)Me Te Ke Ve Ev a Hi).
apply Jf;[right;lia|lia].
- split.
+intros k I;rewrite Keys by(cbn[YxW map List.In];cbn[List.In]in I;tauto).
rewrite Ge,!FLOOKUP_UPDATE.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];repeat destruct(decide _);congruence.
+split;[exact(eq_trans Dom De)|].
intros low(h&Ph&Rg);unfold Yn in H;rewrite H in Ph;injection Ph as<-.
exists top;split;[exact P|lia]. }
split;[|].
2: { intros owns(h&os&fs&ws&Ph&_&_&_&_&_&_&_&_&_&_&Tx&_&Group&_&Bounds)b len Own Low a Cell.
unfold Yn in H,Ph;rewrite H in Ph;injection Ph as<-.
destruct(YYw off ltac:(cbn in Field;cbn;tauto))as(spec&Tin&Mut&Eq);subst off.
destruct(Ybq s tx _ _ spec Tx Tin)as(pre&item&post&Fresh& ((_&Sl) &_)).
rewrite Slot in Sl;injection Sl as S.
assert(I:List.In item((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Fresh;apply in_elt).
destruct(proj1 Group item I)as(Rd&Clear).
assert(item=r)by(apply(Ya9 s hp hp item r Rd Ready);congruence).
subst item;destruct(Bounds b len Own)as(Lo&Sz&Roof).
change(memory(Yj t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply(YIf en fin next r key value rv a(proj1 Rs)Hen(proj2 Span)Me Te Ke Ve Ev).
exists b,len;exact(conj Lo(conj Sz(conj(N.le_trans _ _ _ Roof(proj1 Span))(conj(proj1(YfK _ r)Clear b len Own)Cell)))).
- apply Jf;unfold YC in Cell;[left;lia|lia]. }
refine(YAX s fin t bs tx msg _(Yz0 fin t bs tx msg Ft)).
intros Reads.
assert(Keep:forall a,Yf1L s bs tx msg old fresh warm a ->memory fin a=memory s a).
{ intros a A.
destruct(Yf1S s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Lay A)as(b&len&R&Low&Sz&End&C).
transitivity(memory en a).
- apply(YIf en fin next r key value rv a(proj1 Rs)Hen(proj2 Span)Me Te Ke Ve Ev).
exists b,len;exact(conj Low(conj Sz(conj(N.le_trans _ _ _ End(proj1 Span))(conj(proj1(YfK _ r)Apart b len R)C)))).
- apply Jf;[left;unfold YC in C;lia|].
destruct A as[B|[X|[Y|(u&c&k&J&Peer&Seg&Cont)]]];try(unfold YC in*;lia).
pose proof(proj2(proj1 Gr u J)log YP c k ltac:(left;left;right;right;right;left;right;auto)Seg).
unfold YC,YU in*;lia. }
split.
- exact(Yf1P s fin bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay P(N.le_trans _ _ _(proj1 Span)(proj1 Grow)) (eq_trans Dom De)(eq_trans Byt Be)Reads Keep).
- intros i J;unfold Yl;apply Keep;right;right;left;unfold YC;pose proof(w2n_lt hp);destruct J as[->| ->];rewrite Yo by lia;lia.
Qed.
End Qbj4.
Module Qbj5.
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
Import Qb8t Qui QbgI Qb0 QZ Qaa Qao QaG QbE Qcn Qbu QN QdS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YCG {F}(s:state 64 F)child rec bs tx msg:Prop:=Ya7 s child rec/\Yae s child/\Ybh s child msg/\ YLD s bs tx msg.
Lemma Ygpk {F}(s t:state 64 F)child rec bs tx msg:YH child ->Ygiv s t ->YrU s t bs tx msg ->YCG s child rec bs tx msg ->YCG t child rec bs tx msg.
Proof.
intros Fr Prot R((A&Cur& (ew&Empty) &base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&High&Bottom&Floor&Ordered&Top) &Buf&Links&Reads).
destruct(Prot top High)as(W&K&_).
destruct(R Reads)as(Rt&Cells).
assert(H:forall i,i<=232 ->Yl t child i=Yl s child i).
{ intros i L;unfold Yl;apply W;destruct Fr as(Lo&Hi&_);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);rewrite Yo by lia;lia. }
split.
- split;[unfold YF;rewrite K by(cbn;tauto);exact A|].
split;[rewrite K by(cbn;tauto);exact Cur|].
split;[exists ew;rewrite K by(cbn;tauto);exact Empty|].
exists base,sp,cap,fp,top;rewrite !H by lia.
rewrite(K(strlit "scratch_ptr")), (K(strlit "frame_mem_ptr"))by(cbn;tauto).
exact(conj B(conj Sp(conj Cap(conj Size(conj Limit(conj Low(conj Gap(conj High(conj Bottom(conj Floor(conj Ordered Top))))))))))).
- split;[apply(Yjs s t child);[apply K;cbn;tauto|intros i I;apply H;unfold YnG in I;lia|exact Buf]|].
split;[|exact Rt];unfold Ybh,Y8;unfold Yl in H,Cells.
rewrite !H by lia;rewrite !Cells by auto;exact Links.
Qed.
End Qbj5.
Module Qbj6.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qit QeG Qab QJ Qae Qad Qbi Qbl QbC Qdi Qa0 Qa8 QaQ QaT.
Import Base Classical.
Import panSem.
Import SourceSemantics Parameters.
Import Qau Qa8 QlD Qad Qae QJ Q6M QT.
Import extra.
Import panLang.
Import lemmas.
Import QT Qae Qad Qab QJ Qau Qi7 Qdi Qbl.
Import alignment.
Import words.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QaX Qae Qad.
Import SourceSemantics.
Import Qbl QaT Qhf QbY Qab Qau Qfw Qa0 Qa8 QbC Qae Qbi Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import QT QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QbC Qa0 Qbl QaT Qau QLw QaM QaX Qhf QbY Qa8 Qdi QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae Qeg.
Import Classical.
Import QJ Qad QbL Qkm QeL Qo3.
Import Qo7 Qbl QDD Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker.
Import Qab QaQ.
Import Qit QSM QaP QaT Qa0 QjN QCF QRz Qau Qae QeG Qv8.
Import Qbs Qbi QbC Qao.
Import ffi.
Import QBs Qb12 Qb14 Q8c Qc7 QaM Qiz QlD QeG Qa0 Qdi QbC QaT Qbl.
Import QdB Qau Qa8 Qbi Qae QJ Qad Qab QT QaP.
Import QaQ Qln.
Import pan_commonProps.
Import Qas Qfw Qit Qln.
Import SiteTracker ProtectedGlobal.
Import Q0d.
Import Qa6 Qmk Qrl QaP Qab Qhl.
Import Qarr.
Import QatS QdB QBR Qbb Qbl Qdi QaT QbC Qa0 QeG QWO QaQ QlD Qau Qa8 Qae Qad QT QJ QbMw QbJH Qbi.
Open Scope N_scope.
  Theorem Ygpl {F}(s t:state 64 F)bs tx msg fence first hp stop owns:Y7 s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp+24<=w2n stop ->w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Y7 t bs tx msg fence first(YkK owns hp).
Proof.
intros RT Pre Ptr Stop Al Lo Hi BG TG Dom Byte Band.
pose proof RT as(h&old&fresh&warm&H&Ah&Hh&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
pose proof(YmI _ h hp H Ptr)as E;subst h.
assert(Keep:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a C;destruct(YYD s bs tx msg fence first hp owns old fresh warm RT Pre Ptr Gr a C)as(La&Ha);exact(Band a La Ha). }
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[exact Hi|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len[O|[-> ->]];[specialize(Bounds b len O);lia|split;[lia|split;[lia|lia]]]]].
pose proof(Ylx s t hp stop _ _ Gr ltac:(lia)Dom Byte(fun r b len a I Seg Word=>Keep a(or_intror(or_intror(or_intror(ex_intro _ r(ex_intro _ b(ex_intro _ len(conj I(conj Seg Word))))))))))as G2.
split;[|exact(proj2 G2)].
intros r I;destruct(proj1 G2 r I)as(R&A);split;[exact R|].
intros b n c k[O|[-> ->]]Seg;[exact(A b n c k O Seg)|].
destruct(proj1 Gr r I)as((Src&_&Str&Cont) &_).
destruct(YcI s hp _ _ _ _ Cont Src Str c k Seg)as(_&_&Ck).
right;exact Ck.
Qed.
End Qbj6.
Module Qbj7.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QT Qit QeG Qab QJ Qae Qad Qbi Qbl QbC Qdi Qa0 Qa8 QaQ QaT.
Import Base Classical.
Import panSem.
Import SourceSemantics Parameters.
Import Qau Qa8 QlD Qad Qae QJ Q6M QT.
Import extra.
Import panLang.
Import lemmas.
Import QT Qae Qad Qab QJ Qau Qi7 Qdi Qbl.
Import alignment.
Import words.
Import QT QJ QaM Qc7 ProtectedGlobal.
Import Parameters.
Import QaX Qae Qad.
Import SourceSemantics.
Import Qbl QaT Qhf QbY Qab Qau Qfw Qa0 Qa8 QbC Qae Qbi Qao.
Import asm.
Import Qko QkC.
Import list.
Import alist.
Import QT QaP Qao.
Import Qex QaH FrameIterationWork QJ Qab.
Import Qbs ProtectedGlobal Qae Qad.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhQ QIy QK9 QKL QbL QsC QDT Qw4 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QbC Qa0 Qbl QaT Qau QLw QaM QaX Qhf QbY Qa8 Qdi QLx QqP QKW.
Import panProps.
Import finite_map alist.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBV Qtb QzD Qa4 QBy QBW QCD QBF QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe9 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDK RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qae Qeg.
Import Classical.
Import QJ Qad QbL Qkm QeL Qo3.
Import Qo7 Qbl QDD Qow QL7 Qbb QCO.
Import Qw5 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker.
Import Qab QaQ.
Import Qit QSM QaP QaT Qa0 QjN QCF QRz Qau Qae QeG Qv8.
Import Qbs Qbi QbC Qao.
Import ffi.
Import QBs Qb12 Qb14 Q8c Qc7 QaM Qiz QlD QeG Qa0 Qdi QbC QaT Qbl.
Import QdB Qau Qa8 Qbi Qae QJ Qad Qab QT QaP.
Import QaQ Qln.
Import pan_commonProps.
Import Qas Qfw Qit Qln.
Import SiteTracker ProtectedGlobal.
Import Q0d.
Import Qa6 Qmk Qrl QaP Qab Qhl.
Import Qarr.
Import QatS QdB QBR Qbb Qbl Qdi QaT QbC Qa0 QeG QWO QaQ QlD Qau Qa8 Qae Qad QT QJ QbMw Qbi.
Open Scope N_scope.
  Theorem Ygpm {F}(s t:state 64 F)bs tx msg fence first hp stop owns(sz:N):24<=sz ->Y7 s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp+sz<=w2n stop ->w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Y7 t bs tx msg fence first(fun b n0=>owns b n0 \/(b=hp/\n0=sz)).
Proof.
intros L24 RT Pre Ptr Stop Al Lo Hi BG TG Dom Byte Band.
pose proof RT as(h&old&fresh&warm&H&Ah&Hh&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
pose proof(YmI _ h hp H Ptr)as E;subst h.
assert(Keep:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a C;destruct(YYD s bs tx msg fence first hp owns old fresh warm RT Pre Ptr Gr a C)as(La&Ha);exact(Band a La Ha). }
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[exact Hi|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len[O|[-> ->]];[specialize(Bounds b len O);lia|split;[lia|split;[lia|lia]]]]].
pose proof(Ylx s t hp stop _ _ Gr ltac:(lia)Dom Byte(fun r b len a I Seg Word=>Keep a(or_intror(or_intror(or_intror(ex_intro _ r(ex_intro _ b(ex_intro _ len(conj I(conj Seg Word))))))))))as G2.
split;[|exact(proj2 G2)].
intros r I;destruct(proj1 G2 r I)as(R&A);split;[exact R|].
intros b n c k[O|[-> ->]]Seg;[exact(A b n c k O Seg)|].
destruct(proj1 Gr r I)as((Src&_&Str&Cont) &_).
destruct(YcI s hp _ _ _ _ Cont Src Str c k Seg)as(_&_&Ck).
right;exact Ck.
Qed.
End Qbj7.
Module Qbj8.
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
Import QaC QLN Qb8t Qui QZ Q8d Qv8 Qaa Qlb QeG Qkf QvW Qbj7 QaK QaQ QN Qat Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Ygpn {F}(s t:state 64 F)bs tx msg fence first hp:Prop:=forall owns,Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first(fun b len=>owns b len \/(b=hp/\len=32)).
Lemma Ygpo {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp top:let Tables:=fun u:state 64 F=>Yam u bs pl rows n bo arr tx log builder msg fence first in Tables s ->Tables t ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp+32<=w2n top<=w2n Yy ->globals t=globals s|+ (strlit "heap_ptr",ValWord top) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Ygpn s t bs tx msg fence first hp/\YfW s t tx msg/\YrU s t bs tx msg.
Proof.
intros Tables Ts Tt H P A Span Gl D B W.
split.
{ intros owns R.
pose proof(Yrm s bs tx msg fence first owns(YS bs pl rows n bo arr tx log builder fence first)R Ts)as Both.
pose proof(Ygpm s t bs tx msg fence first hp top _ 32 ltac:(lia)Both(or_intror(YkW bs pl rows n bo arr tx log builder fence first))H P A(proj1 Span)(proj2 Span)ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)D B W)as Extended.
refine(Yd3 _ _ _ _ _ _ _ _ _ Extended).
intros b len[I|I];[left;now left|now right]. }
split;[exact(YgMt s t bs pl rows n bo arr tx log builder msg fence first hp Ts Tt H D B W)|].
destruct Ts as(h&old&fresh&warm&Lay).
pose proof(Ydf s hp h H(proj1 Lay))as E;subst h.
assert(K:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a I;apply W.
- exact(YJm s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay a I).
- exact(Yt4 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay a I). }
intros Reads;split.
- refine(Yf1P s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay P ltac:(lia)D B Reads _).
intros a I;apply K;destruct I as[C|[C|[C|(r&b&len&R&_&Seg&Cell)]]];[now left|right;now left|right;right;now left|].
do 3 right;exists r,b,len;auto.
- intros i I;unfold Yl;apply K;right;right;left.
destruct Lay as(_&_&_&_&_&_&M&L&_).
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qbj8.
Module Qbj9.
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
Import QLN Qbgf Qxw QbXF QbWk Qb8t Q5m Q62 Qb3 Qui QbRC QZ Qv8 Qaa Qao QbAb Qm2 Qbi QaK QN Qat Qae Qbs Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YZH {F}(en c x:state 64 F)child hp top:YH child ->YTT en c child ->table_heap_frame c x hp top ->table_heap_frame en x hp top.
Proof.
intros Fr(G&D&B&Fee)[H T Al Span Bs Ts Dom Byte Words].
assert(Low:forall a,w2n a+8<=scratchStart ->memory c a=memory en a).
{ apply(YgkM en c child Fr);refine(conj G(conj D(conj B _))).
intros a A;apply Fee;intros i I;apply A;cbn in I|-*;tauto. }
constructor.
- unfold Yn in H;now rewrite G in H.
- exact T.
- exact Al.
- exact Span.
- now rewrite Bs,G.
- now rewrite Ts,G.
- now rewrite Dom,D.
- now rewrite Byte,B.
- intros a A;rewrite(Words a A);apply Low;change(w2n Yy)with scratchStart in Span;lia.
Qed.
Lemma Ygpp {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp top:table_heap_frame s t hp top ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Ycb s t bs tx msg fence first/\YfW s t tx msg/\YrU s t bs tx msg.
Proof.
intros Frame(h&old&fresh&warm&L).
destruct Frame as[Ptr P Al Span Bs Ts D B W].
pose proof L as(H&_&Max&O1&O2&O3&O4&O5&_&_&_&_&_&Group&_).
pose proof(Ydf s hp h Ptr H)as Eq;subst h.
split.
{ intros owns R;exact(Y8P s t bs tx msg fence first hp top owns owns(fun _ _ I=>or_introl I)R Ptr P Al Span Bs Ts D B W). }
split.
{ refine(YgMx s t tx msg hp top Ptr P(proj1 Span)D B _).
intros a I;apply W;exact(YgMw s tx msg hp Ptr ltac:(lia)ltac:(lia)a I). }
intros Reads;split.
- refine(Yf1P s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm L P(proj1 Span)D B Reads _).
intros a A;apply W;destruct A as[C|[C|[C|(r&b&len&I&_&Seg&C)]]];unfold YC in C;try lia.
destruct(proj1(proj1 Group r I))as(Base&_&Str&Rep).
destruct(YcI s hp _ _ _ _ Rep Base Str b len Seg)as(_&_&End);lia.
- intros i I;unfold Yl;apply W;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma Ygpq {F}(en c x:state 64 F)child top:YTT en c child ->globals x=globals c|+ (strlit "heap_ptr",ValWord top) -> (forall a,scratchStart<=w2n a ->memory x a=memory c a) ->YgkS en x child/\ (forall a,scratchStart<=w2n a ->Yg6n child a ->memory x a=memory en a).
Proof.
intros(G&_&_&Fee)Gl High.
assert(Keep:forall a,scratchStart<=w2n a ->Yg6n child a ->memory x a=memory en a).
{ intros a A I;rewrite(High a A);exact(Fee a I). }
split;[split|exact Keep].
- intros a A I;apply Keep;[exact A|intros i J;apply I;cbn in J|-*;tauto].
- intros k I;rewrite Gl,G;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma install_key(en x:state 64 HostMemory.HostMemory)child msg bs tx message key:YH child ->Yzm en child msg bs ->Yl en child 112=panSem.Word message ->YfW en x tx msg ->YgkS en x child ->Yl x message 32=panSem.Word key ->YcG bs key.
Proof.
intros Fr(pm&addr&Ptr&Field&Sep&Loc)Msg(Root&_) (High&_)Cell.
rewrite Msg in Ptr;injection Ptr as<-.
enough(E:Yl x message 32=Yl en message 32)by(rewrite E,Field in Cell;injection Cell as<-;exact Sep).
destruct Loc as[->|A];[exact Root|].
unfold Yl;apply High;[pose proof(proj1 Fr);lia|exact(YMY _ _ Fr(or_intror A))].
Qed.
End Qbj9.
Module QbjA.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q86 Qxw QZ QT QU Qzs QbR5 Qao Qbj QaG Qsy QQ Qac QQo QJ QBz Qaj QN QaA.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_create_finish).
Import extra.
Local Opaque evaluate Yi.
Theorem Ygpr {F}(s t:state 64 F)child message ret:mapped s ->YF s child ->Ya s(strlit "child")child ->Ya s(strlit "msg")message ->evaluate(body,s)=(Some(panSem.Return ret),t) ->exists n c last,reached body s YET c/\Ya c(strlit "n")n/\w2n n<=65536/\ Yl s child 128=panSem.Word n/\Ya c(strlit "msg")message/\YF c child/\ YTT s c child/\evaluate(YET,c)=(Some(panSem.Return ret),last) /\ Yx last=Yx t.
Proof.
intros M A Kid Msg Run.
destruct(Yg6T s t child ret Kid Run)as(n&x&u&Length&Message&Size&Nx&Cx&Dx&Same&End&Site&Tail).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Ps:YTT s s child)by(repeat split;intros;reflexivity).
pose proof(ProofBatch0100.Qxw.Move s child s x M Same Dx(Qbj.reached_byte_order _ _ _ _ Site)Ps)as Px.
unfold YcRJ in Tail;cbn[Yh guestFn_create_finish panLang.body]in Tail.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Site Tail)as(vs&p&ls&rt&val&z&last&Args&Look&_&Words&At&Fees& ->).
lazymatch type of Fees with evaluate(_,?st)=_=>set(a:=st)in Fees,At end.
rewrite(proj1 Mx)in Look.
pose proof(YbTM(strlit "words_of")eq_refl _ _ _ _ Look(set_locals ls(dec_clock x))z _(proj1 Mx)Words)as Read.
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(evaluate_invariants _ _ _ _ Words)as(D&_&B&_).
assert(Pa:YTT s a child)by(exact(ProofBatch0100.Qxw.Move s child x a Mx Read D B Px)).
assert(Aa:YF a child)by(unfold YF;change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord child));rewrite(f_equal snd Read:globals z=globals x),(f_equal snd Same:globals x=globals s);exact A).
assert(Na:Ya a(strlit "n")n)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nx).
lazymatch type of Fees with evaluate(Seq ?q ?rest,_)=_=>destruct(YdA q rest a _ _(Ynh q eq_refl)Fees)as(b&Reg&Fees')end.
lazymatch type of Fees' with evaluate(Seq ?q ?rest,_)=_=>destruct(YdA q rest b _ _(Ynh q eq_refl)Fees')as(c&Bank&Install)end.
lazymatch type of Reg with evaluate(?q,_)=_=>pose proof(ProofBatch0100.Qxw.fee_fields s child q eq_refl a None b Ma(conj Pa Aa)Reg I)as Pb end.
lazymatch type of Bank with evaluate(?q,_)=_=>pose proof(ProofBatch0100.Qxw.fee_fields s child q eq_refl b None c(YI _ _ _ _ Reg Ma)Pb Bank I)as Pc end.
assert(Visit:reached body s YET c).
{ lazymatch type of Fees with evaluate(Seq ?q ?rest,_)=_=>pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest a b Reg))as Next end.
exact(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ b c Bank)). }
assert(Nc:Ya c(strlit "n")n).
{ unfold Ya;lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(Ymy(strlit "n")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(Ymy(strlit "n")q eq_refl _ _ _ Reg Logic.I)end;exact Na. }
assert(McSlot:FLOOKUP(locals c)(strlit "msg")=FLOOKUP(locals s)(strlit "msg")).
{ lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(Ymy(strlit "msg")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(Ymy(strlit "msg")q eq_refl _ _ _ Reg Logic.I)end.
unfold a;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Message. }
exists n,c,last;refine(conj Visit(conj Nc(conj Size(conj Length(conj _(conj(proj2 Pc)(conj(proj1 Pc)(conj Install End)))))))).
unfold Ya;rewrite McSlot;exact Msg.
Qed.
End QbjA.
Module QbjB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdb QZ QT Qrl QU Qec Qaa Qao QQ QQo QlA Qaf QJ QBz Qab Qbk QN Qae Qbs QaA Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import lemmas.
Import extra.
Local Definition deposit_copy_args:list(exp 64):=[Var Local(strlit "stored_code");Var Local(strlit "code");Var Local(strlit "n")].
Local Definition deposit_setcode_args:list(exp 64):=[panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)]);Var Local(strlit "stored_code");Var Local(strlit "n")].
Import alignment.
  Definition Ygps {F}(s en:state 64 F):=exists msg key,Ya s(strlit "msg")msg/\Ya en(strlit "addr")key/\ Yl en msg 32=Word key.
Theorem Ygpt {F}(s t:state 64 F)hp n ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "n")n ->w2n n<=65536 ->evaluate(YET,s)=(Some(panSem.Return ret),t) ->exists en fin value,reached YET s(Yh guestFn_set_code)en/\ Ya en(strlit "code")hp/\Ya en(strlit "code_len")n/\ w2n hp+w2n n<=w2n Yy/\ table_heap_frame s en hp(Yab hp(n+n2w 8)%w) /\ globals en=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n+n2w 8)%w)) /\ evaluate(Yh guestFn_set_code,en)=(Some(panSem.Return value),fin) /\ Qab.Yj t=Qab.Yj fin/\Ygps s en/\ (forall addr,w2n Yy<=w2n addr ->memory en addr=memory s addr).
Proof.
intros M Hp Fit Narg Small Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&val&z&last&Args&Look&AlAt&Al&At&Tail& ->).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "n");Const(n2w 8)]]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Narg in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?st)=_=>destruct(YdX st z(n+n2w 8)%w val(proj1 M)ltac:(unfold Ya;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity)Al)as(p&Ptr&Grow&Limit& -> &Mem&G)end.
change(Yn s p)in Ptr;unfold Yn in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(Range:w2n hp+w2n n<=w2n Yy).
{ specialize(Grow Fit);rewrite Yo in Grow by(change(dimword 64)with 18446744073709551616;lia);lia. }
lazymatch type of Tail with evaluate(_,?st)=_=>set(c:=st)in Tail,At end.
change(evaluate(Seq(Call(Some(None,None))(strlit "memcpy")deposit_copy_args)(Seq(Call(Some(None,None))(strlit "set_code")deposit_setcode_args)(panLang.Return(Const(n2w 0)))),c)=(Some(panSem.Return ret),last))in Tail.
lazymatch type of Tail with evaluate(Seq ?q _,_)=_=>destruct(YdA q _ _ _ _(Ynh q eq_refl)Tail)as(u&Copy&Next)end.
lazymatch type of Next with evaluate(Seq ?q _,_)=_=>destruct(YdA q _ _ _ _(Ynh q eq_refl)Next)as(v&SetCall&End)end.
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Copy))as SetSeq.
pose proof(reached_child _ _ _ _ _ _ SetSeq(seq_left_run _ _ _))as CallAt.
destruct(Ydi c u None _ _ Copy)as(bd&lc&sc&rv&copied& (vs&A&L&_) &Eval&Frame&Names).
assert(CodeAt:code c=Yi)by exact(YJ _ _(proj1 M)_ _ At).
assert(Dst:Ya c(strlit "stored_code")hp)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:Ya c(strlit "n")n)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Narg).
cbn[deposit_copy_args extra.OPT_MMAP eval]in A;rewrite Dst,Nc in A;destruct(FLOOKUP(locals c)(strlit "code"))as[src|]in A;[injection A as<-|discriminate A].
assert(Fc:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite CodeAt,Fc in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Eval with evaluate(_,?st)=_=>pose proof(YX7 st copied hp(w2n n)rv eq_refl ltac:(rewrite n2w_w2n;reflexivity)ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt Yy);lia)Eval)as Outside end.
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz&_&Bz&_).
pose proof(evaluate_invariants _ _ _ _ Copy)as(Du&_&Bu&_).
destruct(Ydi u v None _ _ SetCall)as(bd&env&sh&value&fin&Ent&Body&Last&_).
pose proof(reached_child _ _ _ _ _ _ CallAt(called_run _ _ _ _ _ _ _ Ent))as Visit.
destruct Ent as(vs&A&L&Tick).
change(locals u=locals c)in Names;unfold deposit_setcode_args in A;cbn[extra.OPT_MMAP]in A.
destruct(eval u(panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)])))as[addr|]eqn:Read in A;[|discriminate A].
destruct(Yg4 u _ _ Read)as(key& ->).
destruct(YJV u(strlit "msg")32 key Read)as(msg&Message&Cell).
cbn[eval]in A;rewrite Names,Dst,Nc in A;injection A as<-.
assert(Fs:FLOOKUP Yi(strlit "set_code")=Some([(strlit "addr",One);(strlit "code",One);(strlit "code_len",One)],(Yh guestFn_set_code,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YJ _ _(proj1 M)_ _ CallAt),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
assert(Gu:globals u=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n+n2w 8)%w))).
{ assert(Eq:globals u=globals copied)by exact(f_equal(@globals _ _)Frame);rewrite Eq.
lazymatch type of Eval with evaluate(_,?st)=_=>rewrite(YOD st copied _ CodeAt Eval)end;exact G. }
assert(OutsideCopy:forall cell,w2n cell+8<=w2n hp \/scratchStart<=w2n cell ->memory u cell=memory s cell).
{ intros cell Bound;assert(Eq:memory u cell=memory copied cell)by exact(f_equal(fun x:state 64 F=>memory x cell)Frame);rewrite Eq.
transitivity(memory c cell);[apply Outside;destruct Bound;[left;lia|right;change(w2n Yy)with scratchStart in Range;lia]|exact(f_equal(fun m=>m cell)Mem)]. }
assert(Heap:table_heap_frame s u hp(Yab hp(n+n2w 8)%w)).
{ constructor.
- exact Hp.
- unfold Yn;rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- unfold Yab;apply aligned_align.
- specialize(Grow Fit);lia.
- rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- transitivity(memaddrs c);[exact Du|exact Dz].
- transitivity(be c);[exact Bu|exact Bz].
- intros;apply OutsideCopy;auto. }
pose proof(Yp4 _ _ _ End)as ->.
eexists;exists fin,value;refine(conj Visit(conj eq_refl(conj eq_refl(conj Range(conj _(conj Gu(conj Body(conj Last(conj _ _))))))))).
- eapply(Yd3R s u);[reflexivity|exact Heap].
- exists msg,key;split;[|split;[reflexivity|]].
+unfold Ya in Message|-*;rewrite Names in Message;unfold c in Message;cbn[set_var set_locals locals]in Message;rewrite FLOOKUP_UPDATE in Message;exact Message.
+exact Cell.
- intros addr0 High;apply OutsideCopy;right;exact High.
Qed.
End QbjB.
Module QbjC.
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
Import Qxw QbjA Qbgh QbjB QZ QT QU Qcu Qbj QaG QQ Qac QJ Qab Qaj QY QN Qae Qbs Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem Ygpu {F}(s en mid:state 64 F)child message hp:mapped en ->YF en child ->Yn en hp ->w2n hp<=w2n Yy ->returned_deposit s en mid child message ->exists c x y rv n key,reached finish_body s(Yh guestFn_set_code)x/\ mapped c/\mapped x/\YTT en c child/\ Yl en child 128=panSem.Word n/\w2n n<=65536/\ Ya x(strlit "code")hp/\Ya x(strlit "code_len")n/\Ya x(strlit "addr")key/\ Yl x message 32=panSem.Word key/\ w2n hp+w2n n<=w2n Yy/\ table_heap_frame c x hp(Yab hp(n+n2w 8)%w) /\ globals x=globals c|+ (strlit "heap_ptr",ValWord(Yab hp(n+n2w 8)%w)) /\ (forall a,scratchStart<=w2n a ->memory x a=memory c a) /\ evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) /\ Yx mid=Yx y/\memaddrs mid=memaddrs y/\be mid=be y.
Proof.
intros M A H Cap(_&d&done&ret&At&Ch&Ms&Pre&Run&End).
assert(Md:mapped d)by(change(mapped(Yj d));rewrite Pre;exact M).
assert(Ad:YF d child)by(change(YF(Yj d)child);rewrite Pre;exact A).
destruct(Ygpr d done child message ret Md Ad Ch Ms Run)as(n&c&last&Visit&Narg&Small&Size&Msg&Active&Fee&Install&Back).
pose proof(path_mapped _ _ _ _ Md Visit)as Mc.
assert(C:YTT en c child)by(change(YTT(Yj d)c child)in Fee;rewrite Pre in Fee;exact Fee).
assert(Hc:Yn c hp)by(unfold Yn;rewrite(proj1 C);exact H).
destruct(Ygpt c last hp n ret Mc Hc Cap Narg Small Install)as(x&y&rv&Site&Code&Len&Limit&Heap&Globals&Body&Close& (m&key&LocalMsg&Addr&Cell) &High).
unfold Ya in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as<-.
pose proof(reached_trans _ _ _ _ _ _ Visit Site)as Enter.
exists c,x,y,rv,n,key.
refine(conj(reached_trans _ _ _ _ _ _ At Enter)(conj Mc(conj(path_mapped _ _ _ _ Md Enter) (conj C(conj _(conj Small(conj Code(conj Len(conj Addr(conj Cell(conj Limit(conj Heap(conj Globals(conj High(conj Body _))))))))))))))).
- change(Yl(Yj d)child 128=panSem.Word n)in Size;rewrite Pre in Size;exact Size.
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(evaluate_invariants _ _ _ _ Install)as(Di&_&Bi&_).
rewrite(f_equal(@Yx _)End:Yx mid=Yx done),<-Back, (f_equal(@Yx _)Close:Yx last=Yx y).
split;[reflexivity|split].
+rewrite(f_equal(@memaddrs _ _)End:memaddrs mid=memaddrs done),D, <-(f_equal(@memaddrs _ _)Close:memaddrs last=memaddrs y),Di,(proj2 Mc),(proj2 Md);reflexivity.
+rewrite(f_equal(@be _ _)End:be mid=be done),B, <-(f_equal(@be _ _)Close:be last=be y),Bi,(reached_byte_order _ _ _ _ Visit);reflexivity.
Qed.
End QbjC.
Module QbjD.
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
Import Qbgh QnK QzT QbUR Qui Qas QT Qcu Qb4g Qao QaE QQ QJ QN Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Install.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.
Lemma Ygpv(en x:state 64 F)hp top:mapped en ->G en ->Live en ->table_heap_frame en x hp top ->globals x=globals en|+ (strlit "heap_ptr",ValWord top) ->G x/\Live x.
Proof.
intros M Ge Le Heap Gl;split.
- destruct Heap as[H T Al Span Bs Ts D B W].
refine(YgI3 head en x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top M Ge PL Before ltac:(lia)Output Array Floor H T Al Span Bs Ts _ _ D B(fun a _=>W a)).
+rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+intros[];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- refine(YerS en x hp top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)Le Heap _ _ _ Before After);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
Qed.
End Install.
End QbjD.
Module QbjE.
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
Import QLN Qbj8 Qbj9 QnK QzT Qb3 Qui QbjD Qas Qv8 QaE QQ Qab Qkf QaQ QN Qbs QbgI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Effects.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.
Definition YSb(s t:state 64 F):Prop:=G t/\Live t/\Ygiv s t/\Ycb s t bs tx msg fence first/\ YfW s t tx msg/\YrU s t bs tx msg.
Lemma Ygpw(s t:state 64 F):Yj t=Yj s ->G s ->Live s ->YSb s t.
Proof.
intros E Gs Ls.
exact(conj(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s t E Gs) (conj(YyX bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s t E Ls) (conj(YM8 s t(Ynr s t E))(conj(Ya4 s t _ _ _ _ _ E) (conj(YgV s t _ _ E)(Yz0 s t _ _ _ E)))))).
Qed.
Lemma Ygpx(s x y:state 64 F):YSb s x ->YSb x y ->YSb s y.
Proof.
intros(_&_&H&P&C&R)(Gy&Ly&H' &P' &C' &R').
exact(conj Gy(conj Ly(conj(Ygiw s x y H H') (conj(Yfc s x y _ _ _ _ _ P P') (conj(Yho s x y _ _ C C')(YAX s x y _ _ _ R R')))))).
Qed.
Lemma Ygpy(s t:state 64 F)hp top:mapped s ->G s ->Live s ->table_heap_frame s t hp top -> (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) -> (forall a,scratchStart<=w2n a ->memory t a=memory s a) ->YSb s t.
Proof.
intros M Gs Ls Heap Keys High.
assert(Gl:globals t=globals s|+(strlit "heap_ptr",ValWord top)).
{ apply fmap_eq_flookup;intro k;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|N].
- subst k;exact(table_heap_after _ _ _ _ Heap).
- apply Keys;congruence. }
destruct(Ygpv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor s t hp top M Gs Ls Heap Gl)as(Gt&Lt).
destruct(Ygpp s t bs pl rows n bo arr tx log builder msg fence first hp top Heap(Yqf s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs))))as(P&C&R).
refine(conj Gt(conj Lt(conj _(conj P(conj C R))))).
apply YM8.
destruct Heap as[H T Al Span _ _ D _ _].
split;[exact High|split].
- intros k I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- split;[exact D|intros low(p&Ptr&Bound)].
exists top;split;[exact T|rewrite(Ydf s hp p H Ptr)in Bound;lia].
Qed.
Definition Ygpz(s t:state 64 F)hash:Prop:=YSb s t/\Ygpn s t bs tx msg fence first hash.
Lemma Ygq0(s x y:state 64 F)hash:Ygpz s x hash ->YSb x y ->Ygpz s y hash.
Proof.
intros(E&Hash)Fxy;split;[exact(Ygpx s x y E Fxy)|].
destruct Fxy as(_&_&_&P&_);intros owns R;exact(P _(Hash owns R)).
Qed.
Lemma Ygq1(s t:state 64 F)hash:G t ->Live t ->YkQ s t ->Ygpn s t bs tx msg fence first hash ->YfW s t tx msg ->YrU s t bs tx msg ->Ygpz s t hash.
Proof.
intros Gt Lt H P C R;split;[|exact P].
refine(conj Gt(conj Lt(conj(YM8 s t H)(conj _(conj C R))))).
intros owns T;exact(Yd3 t bs tx msg fence first _ owns(fun b len I=>or_introl I)(P owns T)).
Qed.
End Effects.
End QbjE.
Module QbjF.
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
Import QnK QzT QbjE Qas QZ QT QIq QHR QU QaE QQ Qac QJ Qab Qaj QbMU QN Qae QbgJ.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Lemma lookups:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Section Effects.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.
Let Step:=YSb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Lemma Ygq2(x y:state 64 F):mapped x ->G x ->Live x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Step x y.
Proof.
intros M Gx Lx Data D B.
destruct(proj1(proj1 Gx))as(hp&_&_&_&H&A&Cap&_).
assert(Gl:globals y=globals x)by exact(f_equal snd Data).
assert(Mem:memory y=memory x)by exact(f_equal fst Data).
refine(Ygpy head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor x y hp hp M Gx Lx _ _ _).
- constructor;[exact H|unfold Yn;now rewrite Gl|exact A|lia|now rewrite Gl|now rewrite Gl|exact D|exact B|intros;now rewrite Mem].
- intros;now rewrite Gl.
- intros;now rewrite Mem.
Qed.
Theorem commit_rule(s t:state 64 F)key ret:mapped s ->G s ->Live s ->Ya s(strlit "addr")key ->evaluate(commit,s)=(Some(panSem.Return ret),t) -> (forall x y v tab value,reached commit s jset x ->mapped x ->Step s x ->Yl x tx 16=Word tab ->Ya x(strlit "t")tab ->Ya x(strlit "key")key ->Ya x(strlit "value")value ->evaluate(jset,x)=(Some(panSem.Return v),y) ->Step x y/\YFN x y bs tx msg fence first) -> (forall x y v,reached commit s clear_storage x ->mapped x ->Step s x ->evaluate(clear_storage,x)=(Some(panSem.Return v),y) ->Step x y/\YFN x y bs tx msg fence first) ->Step s t/\YFN s t bs tx msg fence first.
Proof.
intros M Gs Ls Addr Run Journal Destroy.
set(P:=fun x:state 64 F=>forall y:state 64 F,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Step s y/\YFN s y bs tx msg fence first).
assert(Lift:forall x,mapped x ->Step s x ->YFN s x bs tx msg fence first ->P x).
{ intros x Mx Sx Wx y E D B;pose proof Sx as(Gx&Lx&_).
split;[|intros owns Rt b len O L a C;rewrite(f_equal fst E:memory y=memory x);exact(Wx owns Rt b len O L a C)].
exact(Ygpx head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y Sx(Ygq2 x y Mx Gx Lx E D B)). }
assert(Pt:P t).
{ refine(Y2v s t ret P(proj1 M)_ _ Run _).
- intros x y E D B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' D)(eq_trans B' B)).
- intros f vs p ls rt Check Lookup x y v Site Eval Inv.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(Inv x eq_refl eq_refl eq_refl)as(Sx&Wx).
assert(Next:Step x y/\YFN x y bs tx msg fence first ->P(Yj y)).
{ intros(Sy&Wy).
pose proof(Ygpx head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y Sx Sy)as St.
exact(Lift y(YI _ _ _ _ Eval Mx)St(Ygiy s x y bs tx msg fence first(proj1(proj2(proj2(proj2 Sx))))Wx Wy)). }
apply Next.
change((bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage"))=true)in Check.
apply orb_true_iff in Check as[W|W];apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup.
+rewrite(proj1 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof Sx as(Gx&_);destruct(proj1(proj1 Gx))as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(Yzq s x tx(proj1 M)Site Ts)as(tab&k&value&_&Slot&T&_&V).
exact(Journal x y v tab value Site Mx Sx Slot T(YyM s x key(proj1 M)Addr Site)V Eval).
+rewrite(proj2 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(Destroy x y v Site Mx Sx Eval).
- intros y E D B;split;[|intros owns Rt b len O L a C;now rewrite(f_equal fst E:memory y=memory s)];exact(Ygq2 s y M Gs Ls E D B). }
exact(Pt t eq_refl eq_refl eq_refl).
Qed.
End Effects.
End QbjF.
Module QbjG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qcw QYk QZ Qaa Qcy Qaxz QaQ Qat Qau QaT Qae QcN.
Open Scope N_scope.
Import alignment.
Lemma Ygq3(k hp:word 64):w2n k+32<=w2n hp ->(forall a,YcM k 32 a ->YC k 32 a) ->aligned 3 k.
Proof.
intros End Q;apply aligned_iff;change(w2n k mod 8=0).
assert(Fit:w2n k+32<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(YoB k 32 0 Fit ltac:(lia))as Eq.
assert(Lo:w2n k<=(w2n k+0)/8*8).
{ rewrite<-Eq;apply(proj1(Q _ ltac:(exists 0;split;[lia|reflexivity]))). }
lia.
Qed.
Lemma Ygq4 {F}(s:state 64 F)bs tx msg fence first owns tab hp r(k:word 64):Y7 s bs tx msg fence first owns ->owns k 32 -> (forall a,YcM k 32 a ->YC k 32 a) ->Yl s tx 48=Word tab ->Yn s hp ->Yq r=tab ->YaR s hp r ->undo_key s tab k.
Proof.
intros(h&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&_&Tx&_&Gr&_&Bounds)Buf Q Slot H E Tr.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YES _ _ _ 5%nat(Build_record_table 48 32 32 8)Tx eq_refl)as(q&AtQ& (_&Val) &Width&_).
change(Yl s tx 48=Word(Yq q))in Val;rewrite Slot in Val;injection Val as A.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
assert(Eq:r=q)by(eapply(Ya9 s hp hp);[exact(proj1 Tr)|exact(proj1(proj1 Gr q Iq))|congruence]).
subst q;change(Yau r=32)in Width.
exists hp,r;refine(conj H(conj E(conj Tr _))).
pose proof(proj2(proj2(Bounds _ _ Buf)))as End.
pose proof(Ygq3 k hp End Q)as Al.
assert(Adr:w2n(k+n2w 32)%w=w2n k+32)by(rewrite Yo by(pose proof(w2n_lt hp);lia);reflexivity).
exists(k+n2w 32)%w;split;[exact Al|split].
- apply aligned_iff in Al;apply aligned_iff;change(w2n k mod 8=0)in Al.
change(w2n(k+n2w 32)%w mod 8=0);rewrite Adr,N.add_mod by discriminate;rewrite Al;reflexivity.
- split;[lia|split;[lia|]].
intros b len Seg;rewrite Adr;exact(proj2(proj1 Gr r Iq)k 32 b len Buf Seg).
Qed.
End QbjG.
Module QbjH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC Qcw Qbj8 QbjG QnK QzT QYk Qas QZ QT QU Qvx QaE QQ QbNc QJ QXD Qaxz QaQ QN Qat Qau QG QaT Qae QcN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Ygq5 {F}(start head origin s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value ret:let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in mapped start ->Live origin ->G s ->Live s ->Ygpn origin s bs tx msg fence first key -> (forall a,YcM key 32 a ->YC key 32 a) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yl s tx 48=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->reached QG.entry_call start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Live t.
Proof.
intros G Live Ms(_& (_&_&_&_&_&_&Orig&_) &_) (_& (_&Fields) &_) (prior& (rn&L&N&Cap&D&Tg&R&O&E&Cv) &Pf)Hash Q Before After Slot T K V At Run.
set(builder:=BuilderKeyBuffer buf).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(owns:=fun b len=>base b len \/(b=key/\len=32)).
assert(Rs:Y7 s bs tx msg fence first owns)by exact(Hash base Orig).
pose proof R as(top&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&_&Tx&_&_&_&Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low&_).
destruct(YES _ _ _ 5%nat(Build_record_table 48 32 32 8)Tx eq_refl)as(q&_& (Dom&_) &_).
pose proof(Fields(Build_record_table 48 32 32 8)tab ltac:(cbn;auto 10)Slot)as Gap.
assert(Rows:YbL s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L).
{ exists prior;split;[exists rn;exact(conj N(conj Cap(conj D(conj Tg(conj R(conj O(conj E Cv)))))))|exact Pf]. }
pose proof(YfwM start s t 48 tab key value ret bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L Ms ltac:(lia)ltac:(lia)Before After At Run T K V ltac:(cbn;tauto) (conj Dom Slot)Rows ltac:(lia))as Step.
assert(Query:forall hp r,Yn s hp ->Yq r=tab ->YaR s hp r ->YKg hp r key).
{ intros hp r H A Tr.
pose proof(Ygq4 s bs tx msg fence first owns tab hp r key Rs(or_intror(conj eq_refl eq_refl))Q Slot H A Tr)as K0.
pose proof(proj2(Yf0u s tab key hp r(Yf0v s tab key K0)H A(proj1 Tr)))as Resident.
exact Resident. }
destruct(Step ltac:(intros hp r H A Tr;rewrite<-A;exact(Query hp r H A Tr)))as((next& (c&Post) &Bound) &_).
exists next;split;[exists c,L;exact Post|exact Bound].
Qed.
End QbjH.
Module QbjI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QPR Qv8 Qaa QaE Qit Qng QQ Qb3M Qj1 Qajc QaQ QN Qat Qau Qae Qfk QcN Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Ygq6 {F}(s en:state 64 F)bs tx log msg fence first hp top nj rn tab owns off:List.In off[16;48;64] ->mapped s ->Y7 s bs tx msg fence first owns ->Yn s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->owns log YP ->YuM s tx log ->FLOOKUP(globals s)journal_key=Some(ValWord rn) ->Yl s tx off=Word tab ->globals en=(globals s|+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord nj) ->memaddrs en=memaddrs s ->be en=be s ->YSV s en hp top log ->Y7 en bs tx msg fence first owns/\Yn en top/\Yl en tx off=Word tab/\exists r,Yq r=tab/\YaR en top r.
Proof.
intros Field M P H Al Span Before After Own O N Slot Ge De Be Jf.
pose proof P as(h&_&_&_&Ptr&_&_&_&TxEnd&FM&MF&FH&_).
pose proof(Ydf s hp h H Ptr)as Eq;subst h.
assert(Hen:Yn en top).
{ unfold Yn;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- refine(YXq s en bs tx msg fence first hp top owns log P H Hen Al Span Before After Own _ _ De Be(fun a Bound=>Jf a(or_introl Bound)));apply Keys;discriminate.
- split;[exact Hen|split].
+assert(off<=64)by(cbn in Field;intuition lia).
unfold Yl;rewrite Jf;[exact Slot|left;rewrite Yo by(pose proof(w2n_lt hp);lia);lia|rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
+destruct(O hp rn H N off Field)as(r&Sr&Tr&Far&_).
rewrite Slot in Sr;injection Sr as A;exists r;split;[symmetry;exact A|].
apply(YY8 en hp top r);[|exact(proj1 Span)].
apply(YeU s en hp r Tr De Be).
intros b len a Seg C.
pose proof(Yjm s hp r b len Tr Seg).
pose proof(Far log YP b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold YC,YU in*;lia.
Qed.
End QbjI.
Module QbjJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC Qcw QLN Qbj8 QbjG QbbE QbUw QnK QbjI QzT Qb3 Qui QbbF Qb8s QYk Qas QZ QT Q8d QU QaE QQ Qac QJ Qkf QkY QaQ QN Qat QG QaT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Ygq7 {F}(start head origin s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value ret:let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in mapped start ->Live origin ->G s ->Live s ->Ygpn origin s bs tx msg fence first key -> (forall a,YcM key 32 a ->YC key 32 a) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Yl s tx 48=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->reached QG.entry_call start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->G t/\Ycb s t bs tx msg fence first/\YfW s t tx msg.
Proof.
intros G Live Ms(_& (_&_&_&_&_&_&Orig&_) &_)Gs(prior& (rn&L&N&_&D&_&R&O&_) &_)Hash Q PL Before After Bo Arr Floor Slot T K V At Run.
set(builder:=BuilderKeyBuffer buf).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(owns:=fun b len=>base b len \/(b=key/\len=32)).
assert(Rs:Y7 s bs tx msg fence first owns)by exact(Hash base Orig).
assert(Own:owns log YP)by(left;left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YEG QG.entry_call start s t hp log tab key value ret M H Lim Fit J Cap T K V At Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
pose proof(path_mapped _ _ _ _ Ms AtE)as Me.
destruct(Ygq6 s en bs tx log msg fence first hp next _ rn tab owns 48 ltac:(cbn;tauto)M Rs H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
pose proof(Ygq4 en bs tx msg fence first owns tab next r key Pen(or_intror(conj eq_refl eq_refl))Q Se Hen A Tr)as Undo.
pose proof(YgIm head s en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp next _ M Gs H Aln Span PL Before After Bo Arr Floor Ge De Be Jf)as Gen.
pose proof(Yf1J head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(Build_record_table 48 32 32 8)tab key value rv Me Gen ltac:(cbn;auto 10)ltac:(cbn;intuition discriminate)Se Undo Te Ke Ve Ev)as Gfin.
split;[exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Ft Gfin)|].
assert(Post:forall extra,Y7 s bs tx msg fence first extra ->Y7 fin bs tx msg fence first extra).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(Yrm s bs tx msg fence first extra base Rt R)as Both.
destruct(Ygq6 s en bs tx log msg fence first hp next _ rn tab both 48 ltac:(cbn;tauto)M Both H Aln Span Before After ltac:(right;left;left;right;right;right;left;right;split;reflexivity)O N Slot Ge De Be Jf)as(P&_).
destruct(Yf0x en fin bs tx msg fence first(Build_record_table 48 32 32 8)tab key value rv both ltac:(right;left;left;left;auto)ltac:(right;left;right;auto)ltac:(right;right;auto)Me P ltac:(cbn;auto 10)Undo Se Te Ke Ve Ev)as(Fin&_).
exact(Yd3 fin bs tx msg fence first both extra(fun b len I=>or_introl I)Fin). }
split.
- intros extra Rt;exact(YTJ fin t bs tx msg fence first extra Ft(Post extra Rt)).
- pose proof(Yd3 en bs tx msg fence first owns base(fun b len I=>or_introl I)Pen)as Re.
refine(Yho s en t tx msg(YgVf s en bs pl rows n bo arr tx log builder msg fence first hp next R Re H After De Be Jf)_).
refine(Yho en fin t tx msg _(YgV fin t tx msg Ft)).
refine(YgVe en fin bs pl rows n bo arr tx log builder msg fence first(Build_record_table 48 32 32 8)tab rv Re(Post base R)ltac:(cbn;auto 10)ltac:(intros spec[->| ->];cbn;lia)Se Me Te _).
left;exists key,value;auto.
Qed.
End QbjJ.
Module QbjK.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qb2 Qcj Qag Qan Qeb Qg0 QQ Qac Qab Qaq QJ Qbk QtL QG Qae Qbs QC3 Qad.
Open Scope N_scope.
Local Definition empty_account_family(f:mlstring):=existsb(fun g=>bool_decide(f=strlit g))["acct_empty";"acct_new";"alloc";"trap_with"].
Import Qb2N.
Example empty_catalog_globals_keys5:forallb(fun k=>forallb(Qag.entry_ok k empty_account_family)(functions guestAst) &&keeps_key k empty_account_family YgN) [strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true]=true.
Proof. vm_compute;reflexivity. Qed.
  Theorem Ygq8 {F}(start s t:state 64 F)hp:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YgN s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YG<=w2n hp ->evaluate(YgN,s)=(None,t) ->exists top,table_heap_frame s t hp top/\ (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Proof.
intros M B At Ptr A Limit Front Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Range:YgH s).
{ exists hp;split;[exact Ptr|unfold Yus;change(w2n hp<=scratchStart)in Limit;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Limit A)]]. }
destruct(Yw8 QG.entry_call start 0(proj1 M)B(Ywo start M B) (YgN,s)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(next&P&_&_&Align).
destruct(Ydi s t(Some(strlit "a"))(strlit "acct_empty")_ Run)as(pc&ls&rt&rv&z& (vs&Args&Look&Nz) &Body&Frame&L).
rewrite(proj1 Ms)in Look.
destruct(YbWF(w2n hp)(strlit "acct_empty")eq_refl vs pc ls rt Look(dec_clock s)z _ Ms ltac:(exists hp;split;[exact Ptr|lia])Body)as(other&Q&Size&Upper).
assert(Q':Yn t other)by(change(Yn(Yj t)other);rewrite Frame;exact Q).
unfold Yn in Q',P;rewrite Q' in P;injection P as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof empty_catalog_globals_keys5 as Keys;rewrite List.forallb_forall in Keys;specialize(Keys k In).
apply Bool.andb_true_iff in Keys as(C&Key).
exact(Yap _ _ C(YgN,s)(proj1 Ms)Key _ _ Run). }
exists other;split;[|exact Names].
constructor;try assumption;try lia.
- apply Names;left;reflexivity.
- apply Names;right;left;reflexivity.
- intros a End;apply(Ycau s t hp Ms Ptr Limit Run);lia.
Qed.
End QbjK.
Module QbjL.
Import QcY Qd1.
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
Import QjI Qbw QaD QbNN QzT QbUR Qui QcX QT QU QbjK Qaw Qan Qno QSQ QQ QbM QtS Qn9 Qdc Qb9j Qac Qai QbB QJ Qab Qfn QhJ QY QN QtL QG Qd3 QbVr QzJ QaE Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yro YgN panLang.Skip).
Theorem Ygq9 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->G s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->account_key_phase true s tx key ->Yfn s bs key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G main Map Sys Path U P Tables PL B L O BA Low Sponge Order OriginHead Phase Block Addr Run Time.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
pose(Same:=Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(Optional:forall en last v,reached(Yh guestFn_get_account)s(Yh guestFn_get_account_optional)en ->Yj en=Yj s -> (forall m,Ya s(strlit "addr")m ->Ya en(strlit "addr")m) ->G en ->evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last).
{ intros en last v At E Ad GE Get.
refine(Yfvx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head(Yh guestFn_get_account)s Ms _ en last key v At GE(account_key_phase_frame true s en tx key E Phase)(YiX s en bs key E Block)(Ad _ Addr)Get).
intros x y rv AtW Gx Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Root AtW)as Hit.
destruct(indexed_witness_nibble_order input ctxt s0 k x D Hit)as(bs' &nib&BG&Nib&_).
pose proof(Yka input ctxt s0 k sys after_block_read x D Sys(QY.reached_trans _ _ _ _ _ _ Path AtW))as Eq.
pose proof(Ya8 _ _ _ _ _ _ _ _ AtW Run Read)as Cut.
exact(YgI4 input ctxt s0 k lower head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib rv D Map Hit U P Gx PL B L O BA Low Sponge Nib(Order nib(eq_trans(eq_sym Eq)Nib)) (eq_trans OriginHead(eq_trans(eq_sym Eq)Nib))Read ltac:(lia)). }
pose proof(reached_root(Yh guestFn_get_account)s)as Visit.
rewrite YwS in Visit,Run.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(Yeb _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0& -> &Lm& ->).
assert(Tm:G mid).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s(set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold Ya;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in*.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(YaE empty_test final_account b last ret eq_refl Tail)as(u&Test&End).
apply(Same u t(eq_trans Frame(Ykd _ _ _ _ End))).
destruct(Yq9 _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->];[|exact Tb].
assert(At:reached(Yh guestFn_get_account)s YgN b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run Yro YgN panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
pose proof(proj1(proj1 Tb))as(hp&os&fs&ws&H&A&Hi&BT&TF&FM&MF&FH&_).
pose proof(QY.reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(Ygq8 start b u hp Map(Yac _ _ _ D)Site H A Hi ltac:(lia)Empty)as(next&Alloc&Keys).
destruct Alloc as[_ Pt Al Span BG TG Dom By Keep].
refine(YgI3 head b u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp next(path_mapped _ _ _ _ Map Site)Tb PL B L O BA Low H Pt Al Span BG TG _ _ Dom By(fun a _=>Keep a)).
- apply Keys;cbn;tauto.
- intros[];apply Keys;cbn;tauto.
Qed.
Theorem YgqA input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=fun x:state 64 HostMemory=>Yke x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->G s ->Live s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->account_key_phase true s tx key ->Yfn s bs key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t/\Live t.
Proof.
intros D start G Live main Map Sys Path U P Tables(prior& (rn&L&State) &Floor)PL B A O BA Low Sponge Order OriginHead Phase Block Addr Run Time.
split.
- exact(Ygq9 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key ret D Map Sys Path U P Tables PL B ltac:(lia)O BA Low Sponge Order OriginHead Phase Block Addr Run Time).
- destruct(YgKA input ctxt s0 k s t ret lower bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L D(QY.reached_trans _ _ _ _ _ _ Sys Path)U P Run Time ltac:(lia)B A key Phase Block Addr(ex_intro _ prior(conj(ex_intro _ rn State)Floor)))as(next& (count&Result) &Bound).
exists next;split;[exists count,L;exact Result|exact Bound].
Qed.
End QbjL.
Module QbjM.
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
Import QbFU QbQu Qui QDX Qb0 QZ QT QU QkJ Qan Qao QbE Qgo QdH Qa9 QnO Qai Qcn QJ QaK QN Qau QG Qae.
Open Scope N_scope.
Local Opaque Yi evaluate.
Lemma YgqB {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first child a b:Ydh s bs pl rows n bo arr tx log builder msg fence first child a b ->Yl s msg 152=panSem.Word(Yq a) /\Yl s msg 160=panSem.Word(Yq b) /\ Ykx s msg 152/\Ykx s msg 160.
Proof.
intros((hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&_&W&Group&_) & (bound&R) &L).
destruct(YV8 s hp bound child msg old fresh warm a b _ W Group R L)as(-> &Ta&Tb).
inversion W as[|rw q tl rest Bind Rest];subst;inversion Rest as[|rw1 q1 tl1 rest1 BindB Last];subst.
pose proof(proj2(proj1 Bind))as Wa;pose proof(proj2(proj1 BindB))as Wb.
split;[exact Wa|split;[exact Wb|split;intros h P;unfold Yn in H,P;rewrite H in P;injection P as<-]].
- exists a;exact(conj Wa Ta).
- exists b;exact(conj Wb Tb).
Qed.
Theorem YgqC input ctxt s0 k sys s t key rv lower bs pl rows n bo arr tx log builder msg fence first child rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->Yam s bs pl rows n bo arr tx log builder msg fence first ->YbG s msg ->Ya s(strlit "addr")key ->Yem s bs tx key ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya7 s child rec ->Yae s child ->Ybh s child msg ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->YrU s t bs tx msg.
Proof.
intros D start main Sys Site U P Time Floor Order Tables Warm Addr Mode Fr Low Gap St Buf Links Body Reads.
destruct(Yg5q s child rec bs pl rows n bo arr tx log builder msg fence first Tables Warm Reads Fr Low Gap St Buf Links)as(Ix& (e&r&a&b&Fe&_&_& (_&_&_& (_&_&_&_&sp&_&_&_&_&_&_&_&Sp&_&_&_&Cap)) &LM) &_).
destruct(YfZD input ctxt s0 k sys s t key rv e sp lower bs pl rows n bo arr tx log builder msg fence first a b D Sys Site U P Time Floor Order Ix Addr Mode Fe LM Sp Cap Body)as(((_&Cache&Idx) &_) &Lt).
destruct(YgqB s bs pl rows n bo arr tx log builder msg fence first e a b LM)as(A&B&_).
destruct(YgqB t bs pl rows n bo arr tx log builder msg fence first e a b Lt)as(A' &B' &Post).
split;[exact(conj Cache(conj Idx Post))|intros i[->| ->];congruence].
Qed.
End QbjM.
Module QbjN.
Import QcY Qd1.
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
Import QjI QaC QbYM QbjL QbjM QnK QFG QzT Qb8t QbjE QbgI Qas Qb0 QT Q8d QU Qan Qao QbE Qm2 QaE Qgo QQ Qa9 Qac Qai Qcn QJ QaV Qkf QY QaQ QN QG Qy7 Qd3 QbgJ Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgqD input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->G s ->Live s ->YLD s bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->YcG bs key ->Ya s(strlit "addr")key ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya7 s child rec ->Yae s child ->Ybh s child msg ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->YSb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s t/\YFN s t bs tx msg fence first.
Proof.
intros D start G Live main builder Map Sys Path U P Time Gs Ls(Cache&Idx&_)PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Addr Fr Rlo Gap St Buf Links Body.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as At.
pose proof(path_mapped _ _ _ _ Map At)as M.
pose proof(YaP _ _ _ _ Path)as End;rewrite Body in End;cbn[snd]in End.
pose proof(N.le_trans _ _ _ Time End)as Low.
pose proof(Yqf s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs)))as RM.
assert(Mode:Yem s bs tx key).
{ destruct Sep as[L|H];[exact(YpS s bs pl rows n bo arr tx log builder msg fence first key(conj RM(conj Cache Idx))L)|now left]. }
destruct(Ygr s bs tx key Idx Mode)as(Kp&Kb).
destruct(YgqA input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address(w2n packet+96)key ret D Map Sys Path U P Gs Ls PL Before After Output Array Floor Sponge Nibble OriginHead Kp Kb Addr Body Low)as(Gt&Lt).
assert(SB:w2n YG<=w2n bs)by lia.
pose proof(Ygix input ctxt s0 k s t ret lower bs pl rows n bo arr tx log builder msg fence first key D At M RM Kp Addr U P Body Low)as Safe.
destruct(YgQC input ctxt s0 k s t ret lower bs pl rows n bo arr tx log builder msg fence first D At U P Body Low SB key Kp Kb Addr RM)as(_&Records).
pose proof(YgqC input ctxt s0 k sys s t key ret lower bs pl rows n bo arr tx log builder msg fence first child rec D Sys Path U P Time SB Order RM(proj1(proj1(proj2 Gs)))Addr Mode Fr Rlo Gap St Buf Links Body)as Replay.
assert(Both:forall owns,Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns/\ (forall b len,owns b len ->w2n msg+176<=w2n b ->forall a,YC b len a ->memory t a=memory s a)).
{ intros owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 s bs tx msg fence first O)by exact(Yrm s bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
destruct(tri_account_tables_k input ctxt s0 k(Yh guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O D At(reached_root _ _)RM RO BsR TxR MsgR SB key Kp Kb Addr(witness_tri input ctxt s0 k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D At U P Body Low SB P88)Body)as(_&Post&Frozen).
split;[exact(Yd3 t bs tx msg fence first O owns(fun b len I=>or_introl I)Post)|].
intros b len Owner L a W;apply Frozen;split.
- destruct Rt as(_&_&_&_&_&_&_&B&T&Fm&_);unfold YC in W;lia.
- exists b,len;exact(conj(or_introl Owner)W). }
exact(conj(conj Gt(conj Lt(conj Safe(conj(fun owns Rt=>proj1(Both owns Rt))(conj Records Replay))))) (fun owns Rt=>proj2(Both owns Rt))).
Qed.
End QbjN.
Module QbjO.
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
Import QbVb QnK Qas Qv8 Qb4g QaE QN Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma YgqE {F}(s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo hp top:let builder:=BuilderKeyBuffer buf in let Live:=@YhL F bs pl rows n bo arr tx log buf address msg fence first lo in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yn s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->globals t=globals s|+ (strlit "heap_ptr",ValWord top) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Live s ->Live t.
Proof.
intros builder Live Before After H Al Span Gl D B W(prior& (rn&L&Facts) &Bound).
set(u:=set_globals(globals s)t).
assert(Lu:Live u).
{ assert(Keep:forall p a,Yn s p ->w2n bs<=w2n a ->w2n a+8<=w2n p ->memory u a=memory s a).
{ intros p a P Low High;rewrite(Ydf s hp p H P)in High;exact(W a Low High). }
destruct(YgJl s u bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L Before After(fun _ _=>eq_refl)(fun _ _=>eq_refl)D B(fun p a P Low High _=>Keep p a P Low High) (ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))as(next& (count&Post) &Floor).
- exists next;split;[exists count,L;exact Post|exact Floor].
}
assert(E:globals u=globals s)by reflexivity.
refine(YerS u t hp top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Lu _ _ _ _ Before After).
1:constructor;[exact H|unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact Al|exact Span|rewrite Gl,E,FLOOKUP_UPDATE;reflexivity|rewrite Gl,E,FLOOKUP_UPDATE;reflexivity|reflexivity|reflexivity|intros;reflexivity].
all:rewrite Gl,E,FLOOKUP_UPDATE;reflexivity.
Qed.
End QbjO.
Module QbjP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qse Qao QCS Qcr QQ Q69 Qaf QJ QBz Qab Qbk QN QJi Qae QaA Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import lemmas.
Import extra.
Theorem YgqF {F}(s t:state 64 F)hp n st pad frontier ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "code_len")n ->Yb6 s st pad frontier ->evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->exists en fin,reached(Yh guestFn_set_code)s Yjj en/\ Ya en(strlit "h")hp/\Ya en(strlit "code_len")n/\ (forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\ Yn en(Yab hp(n2w 32)) /\w2n hp+32<=w2n(Yab hp(n2w 32))<=w2n Yy/\ globals en=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\ memaddrs en=memaddrs s/\be en=be s/\ (forall a,w2n frontier<=w2n a ->(w2n a+8<=w2n hp \/w2n hp+32<=w2n a) ->memory en a=memory s a) /\ evaluate(Yjj,en)=(Some(panSem.Return ret),fin) /\Qab.Yj t=Qab.Yj fin.
Proof.
intros M Ptr Fit Len Scratch Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&val&z&last&Args&Look&_&Al&At&Tail& ->).
change(Some[ValWord(n2w 32)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(YdX en z(n2w 32)val(proj1 M)eq_refl Al)as(p&P&Grow&Limit& -> &Mem&G)end.
change(Yn s p)in P;unfold Yn in Ptr,P;rewrite Ptr in P;injection P as<-.
specialize(Grow Fit);change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Grow.
lazymatch type of Tail with evaluate(Seq ?q ?rest,?x)=_=>set(c:=x)in*;destruct(YdA q rest c last ret(Ynh q eq_refl)Tail)as(u&Hash&Compare);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest c u Hash))as Visit end.
assert(D:Ya c(strlit "h")hp)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:Ya c(strlit "code_len")n)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(S:Yb6 c st pad frontier).
{ destruct Scratch as(St&Pd&Rest);unfold Yb6;unfold c;cbn[set_var set_locals globals];rewrite G;cbn[set_locals dec_clock globals];rewrite !FLOOKUP_UPDATE;exact(conj St(conj Pd Rest)). }
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz&_&Bz&_).
destruct(Ydi c u None _ _ Hash)as(hbody&hls&hsh&hval&hfin&Hen&Hrun&Hframe&Names).
change(locals u=locals c)in Names.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Visit Compare)as(vs&pc&ls&sh&v&mid&fin&_&L&_&Eq&Hit&Updates& ->).
pose proof(YJ _ _(proj1 M)_ _ Visit)as Cu;rewrite Cu in L.
pose proof(YPG(strlit "memeq")eq_refl vs pc ls sh L(set_locals ls(dec_clock u))mid _ Cu Eq)as Obs.
lazymatch type of Updates with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(V:forall k w,k<>strlit "eq" ->Ya c k w ->Ya en k w).
{ intros k w Ne H;unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names;exact H]. }
pose proof(evaluate_invariants _ _ _ _ Eq)as(Dm&_&Bm&_).
assert(Gu:globals u=globals c)by(exact(YfOY c u _ _(YJ _ _(proj1 M)_ _ At)Hash)).
pose proof(evaluate_invariants _ _ _ _ Hash)as(Du&_&Bu&_).
assert(Ge:globals en=globals u)by exact(f_equal snd Obs).
exists en,fin;split;[exact Hit|split;[exact(V(strlit "h")hp ltac:(discriminate)D)|split;[exact(V(strlit "code_len")n ltac:(discriminate)Nc)|]]].
split.
- intros k Neh Nee;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names].
unfold c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- split.
{ unfold Yn;rewrite Ge,Gu;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity. }
split;[lia|split].
+rewrite Ge,Gu;exact G.
+split;[exact(eq_trans Dm(eq_trans Du Dz))|split;[exact(eq_trans Bm(eq_trans Bu Bz))|split;[|exact(conj Updates eq_refl)]]].
intros a Low Old;rewrite(f_equal(fun m=>m a)(f_equal fst Obs):memory en a=memory u a).
transitivity(memory c a);[|exact(f_equal(fun m=>m a)Mem)].
destruct S as(St&Pad&Ast&Ap&Sp&Pf).
eapply(Yfr9 c u(Var Local(strlit "code")) (Var Local(strlit "code_len")) (Var Local(strlit "h"))st pad hp n a(YJ _ _(proj1 M)_ _ At)St Pad D Nc Ast Ap);try exact Hash;try lia.
pose proof(w2n_lt Yy);lia.
Qed.
End QbjP.
Module QbjQ.
Import Qaa Qan Qb8V.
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
Import Qcw QLN QbjO QbjP Qbj8 QnK QzT QbUR Qui Qas QT QU QlD Qv8 QaE Qcr QQ Qac QJ Qab QaQ QN Qat QJi Qad QbgJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Hash.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.
Theorem hash_entry(s t:state 64 F)ptr len key st pad frontier ret:mapped s ->G s ->Live s ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb6 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(Yh guestFn_set_code,s)=(Some(panSem.Return ret),t) ->exists en fin hp,reached(Yh guestFn_set_code)s Yjj en/\ mapped en/\G en/\Live en/\ Ya en(strlit "h")hp/\Ya en(strlit "code_len")len/\ Ya en(strlit "code")ptr/\Ya en(strlit "addr")key/\ (forall a,YcM hp 32 a ->YC hp 32 a) /\ Ygpn s en bs tx msg fence first hp/\YfW s en tx msg/\YrU s en bs tx msg/\ YkQ s en/\YFN s en bs tx msg fence first/\ evaluate(Yjj,en)=(Some(panSem.Return ret),fin) /\Yj t=Yj fin.
Proof.
intros M Gs Ls Code Len Addr Scratch Low Run.
pose proof(proj1(proj1 Gs))as(hp&os&fs&ws&H&Al&Cap&BT&TF&FM&MF&FH&_).
destruct(YgqF s t hp len st pad frontier ret M H Cap Len Scratch Run)as(en&fin&Visit&Hash&Narg&Loc&Top&Span&Gl&D&B&W&Updates&End).
set(next:=Yab hp(n2w 32))in*.
assert(Align:aligned 3 next)by exact(Ymf _ _).
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a L U;apply W;[lia|now left]).
assert(Ge:G en).
{ refine(YgI3 head s en bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp next M Gs PL Before ltac:(lia)Output Array Floor H Top Align ltac:(lia)_ _ _ _ D B _).
5:{ intros a[Lo|[E|(_&_&Sfront&_)]]EndA.
- exact(Band a Lo EndA).
- apply Band;[|exact EndA];pose proof(w2n_lt arr);destruct E as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by lia;lia.
- apply W;[lia|now left]. }
all:try intros[];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Above:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a L;apply Band;lia).
pose proof(YgqE s en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)hp next Before After H Align ltac:(lia)Gl D B Above Ls)as Le.
destruct(Ygpo s en bs pl rows n bo arr tx log builder msg fence first hp next(Yqf s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs))) (Yqf en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Ge)))H Top Align Span Gl D B Above)as(P&C&R).
exists en,fin,hp;refine(conj Visit(conj(path_mapped _ _ _ _ M Visit)(conj Ge(conj Le(conj Hash(conj Narg(conj _(conj _(conj _(conj P(conj C(conj R(conj _(conj(Ygiz s en bs tx msg fence first hp H Above)(conj Updates End))))))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Code.
- unfold Ya;rewrite Loc by discriminate;exact Addr.
- intros x(j&Jj& ->);unfold YC.
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yy);lia).
rewrite(YoB hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
- split;[intros a High;apply W;[lia|right;lia]|split].
+intros k I;rewrite Gl;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
+split;[exact D|intros low(p&Ptr&Bound)].
exists next;split;[exact Top|rewrite(Ydf s hp p H Ptr)in Bound;lia].
Qed.
End Hash.
End QbjQ.
Module QbjR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import extra.
Import Parameters.
Import QZ QT QbLt Q6o QU Qaa Qao QcV Qsy QQ Qac QbLv QbB Qaf QJ QBz Qab Qbk QY QN QbLu QJi Qae Qbs QajA QaA Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import lemmas.
Import extra.
Local Definition copy_a:prog 64:=panLang.Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local(strlit "a")].
Theorem YgqG {F}(s t:state 64 F)hp hash ret:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "h")hash ->evaluate(Y0H,s)=(Some(panSem.Return ret),t) ->exists en fin value,reached Y0H s(Yh guestFn_modify_state_commit)en/\ (forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) /\ Ya en(strlit "a")hp/\table_heap_frame s en hp(Yab hp(n2w 56)) /\ (forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\ evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return value),fin) /\Yj t=Yj fin/\forall a,scratchStart<=w2n a ->memory en a=memory s a.
Proof.
intros M H Al Fit Hv Run.
unfold Y0H in Run.
lazymatch type of Run with evaluate(Seq ?q ?rest,_)=_=>destruct(YdA q rest s _ _(Ynh q eq_refl)Run)as(u&Copy&Tail);pose proof(reached_child Y0H s _ _ _ _(reached_root _ _)(seq_right_run q rest s u Copy))as At end.
destruct(YdbC s u(strlit "a")hp M H Al Fit Copy)as(Au&End&Gc&Fm&HighCopy).
assert(Hu:Ya u(strlit "h")hash)by(unfold Ya;rewrite(Ymy(strlit "h")copy_a eq_refl s u None Copy I);exact Hv).
lazymatch type of Tail with evaluate(Seq ?q ?rest,_)=_=>destruct(YdA q rest u _ _(Ynh q eq_refl)Tail)as(v&Put&Next);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest u v Put))as St end.
assert(Dest:eval u(increment(strlit "a")(n2w 48))=Some(ValWord(hp+n2w 48)%w))by(exact(Ybg u _ _ _ Au)).
destruct(ProofBatch0088.QbLt.Yfr1 u v(increment(strlit "a")(n2w 48)) (Var Local(strlit "h")) (hp+n2w 48)%w hash Dest Hu Put)as(Loc&G&W).
destruct(evaluate_invariants _ _ _ _ Put)as(D&_&Bt&_).
assert(Updated:table_heap_frame s v hp(Yab hp(n2w 56))).
{ destruct Fm as[Old New Align Span Bs Ts Dom Byte Older].
constructor;[exact Old|unfold Yn;now rewrite G|exact Align|exact Span|now rewrite G|now rewrite G|exact(eq_trans D Dom)|exact(eq_trans Bt Byte)|].
intros x Bound;rewrite W;[exact(Older x Bound)|intros ->;rewrite Yo in Bound by(pose proof(w2n_lt Yy);lia);lia]. }
lazymatch type of Next with evaluate(Seq ?q ?rest,_)=_=>destruct(YdA q rest v _ _(Ynh q eq_refl)Next)as(z&Commit&Ret);pose proof(reached_child _ _ _ _ _ _ St(seq_left_run q rest v))as Site end.
destruct(Ydi v z None _ _ Commit)as(p&ls&sh&value&fin&Ent&Body&Last&Nm).
pose proof(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Ent))as Visit.
pose proof Ent as(args&Get&Look&Tick).
assert(Fs:FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(Yh guestFn_modify_state_commit,One)))by(vm_compute;reflexivity).
assert(Acopy:Ya v(strlit "a")hp)by(unfold Ya;now rewrite Loc).
cbn[extra.OPT_MMAP eval]in Get;rewrite Acopy in Get;destruct(FLOOKUP(locals v)(strlit "addr"))as[addr|]eqn:Addr in Get;[injection Get as<-|discriminate Get].
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ Site),Fs in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
pose proof(Yp4 _ _ _ Ret)as ->.
eexists;exists fin,value;refine(conj Visit(conj _(conj eq_refl(conj _(conj _(conj Body(conj Last _))))))).
- intros key Key;unfold Ya in Key;rewrite Loc,(Ymy(strlit "addr")copy_a eq_refl s u None Copy I),Key in Addr;injection Addr as<-;reflexivity.
- eapply(Yd3R s v);[reflexivity|exact Updated].
- intros key K;change(FLOOKUP(globals v)key=FLOOKUP(globals s)key);rewrite G.
rewrite Gc,FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros a High;change(memory v a=memory s a);rewrite W;[exact(HighCopy a High)|].
intros ->;pose proof(proj2(table_heap_span _ _ _ _ Fm))as Bound.
change(w2n(Yab hp(n2w 56))<=2952790016)in Bound;change(2952790016<=w2n(hp+n2w 48)%w)in High;rewrite Yo in High by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Section UpdatesHigh.
Context {F:Type}(s:state 64 F)(P:state 64 F->Prop)(tx ptr n hash:word 64).
Local Abbreviation root:=Yjj.
Hypothesis M:mapped s.
Hypothesis Same:forall x y,mapped y ->Yj y=Yj x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yn x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy.
Hypothesis Transfer:forall x y hp top,mapped x ->table_heap_frame x y hp top -> (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y.
Hypothesis Publish:forall x y v tab desc,reached root s(Yh guestFn_jset)x ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yl x tx 48=Word tab ->P x ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->P y.
Hypothesis Account:forall b x y v,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->reached root s b x ->(forall key,Ya s(strlit "addr")key ->Ya x(strlit "addr")key) ->P x ->evaluate(b,x)=(Some(panSem.Return v),y) ->P y.
Theorem YgqH t ret:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Ya s(strlit "h")hash ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")n ->evaluate(root,s)=(Some(panSem.Return ret),t) ->P s ->P t.
Proof.
intros Ts Hash Code Len Run Ps.
set(g:=If Y7t YI7 panLang.Skip).
set(q:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]Yfr2).
change(evaluate(Seq g q,s)=(Some(panSem.Return ret),t))in Run.
assert(Exit:forall(u v:state 64 F)w,evaluate(g,u)<>(Some(panSem.Return w),v)).
{ intros u v w E;exact(no_return_sound(g,u)eq_refl _ _ E w eq_refl). }
destruct(YdA g q s t ret Exit Run)as(u&Test&Rest).
pose proof(reached_root Yjj s)as Root.
pose proof(reached_child _ _ _ _ _ _ Root(seq_left_run g q s))as Guard.
pose proof(reached_child _ _ _ _ _ _ Root(seq_right_run g q s u Test))as Next.
assert(Pu:P u).
{ destruct(Yq9 _ _ _ _ Test)as[(flag&V&NZ&Install)| ->];[|exact Ps].
assert(Site:reached root s YI7 s).
{ eapply reached_child;[exact Guard|];pose proof(branch_run Y7t YI7 panLang.Skip s flag V)as B.
destruct(bool_decide(flag=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|exact B]. }
destruct(Heap s Ps)as(hp&H&Al&Max).
destruct(Yfr5 s u hp tx hash ptr n M H Max Ts Hash Code Len Install)as(x&fin&v&tab&Visit&T&K&Val&Slot&Fm&G&Ev&Back&Hi).
assert(HS:w2n Yy<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
apply(Same fin u(YI _ _ _ _ Test M)Back).
exact(Publish x fin v tab hp(reached_trans _ _ _ _ _ _ Site Visit)T K Val Slot(Transfer s x _ _ M Fm G(fun a0 A0=>Hi a0 ltac:(lia))Ps)Ev). }
assert(Address:forall key,Ya s(strlit "addr")key ->Ya u(strlit "addr")key)by(intros key K;unfold Ya;rewrite(Ymy(strlit "addr")g eq_refl _ _ _ Test I);exact K).
assert(Hu:Ya u(strlit "h")hash)by(unfold Ya;rewrite(Ymy(strlit "h")g eq_refl _ _ _ Test Logic.I);exact Hash).
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&p&ls&sh&val&z&last&A&Look&Site&Ev&Body&E& ->).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof Look as Lookup.
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ Next),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Site with reached _ _ _ ?st=>set(en:=st)in*end.
assert(Key:forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key).
{ intros key Named;cbn[extra.OPT_MMAP eval]in A;rewrite(Address key Named)in A;injection A as<-;reflexivity. }
pose proof(Account _ en z val(or_introl eq_refl)Site Key(Same u en(path_mapped _ _ _ _ M Site)eq_refl Pu)Ev)as Pz.
lazymatch type of E with evaluate(_,?x)=_=>set(c:=x)in*end.
assert(Pc:P c)by(exact(Same z c(path_mapped _ _ _ _ M Body)eq_refl Pz)).
assert(Hc:Ya c(strlit "h")hash)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hu).
assert(Ac:forall key,Ya s(strlit "addr")key ->Ya c(strlit "addr")key)by(intros key K;unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Address key K)).
destruct(Heap c Pc)as(hp&Ptr&Al&Max).
destruct(YgqG c last hp hash ret(path_mapped _ _ _ _ M Body)Ptr Al Max Hc E)as(x&fin&v&Visit&Addr&Fresh&Frame&Keys&Exec&Back&Hi).
eapply(Same fin);[exact(YI _ _ _ _ Run M)|exact Back|].
exact(Account _ x fin v(or_intror eq_refl) (reached_trans _ _ _ _ _ _ Body Visit) (fun key K=>Addr key(Ac key K)) (Transfer c x _ _(path_mapped _ _ _ _ M Body)Frame Keys Hi Pc)Exec).
Qed.
End UpdatesHigh.
End QbjR.
Module QbjS.
Import Qan Qb8V.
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
Import Qcw QbjQ QnK QzT QbjE QbjR Qas QZ QT QU QaE Qcr QQ Qac QJ QaV Qab QY QN Qat QJi QbgJ Qbs.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Rule.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.
Let Step:=YSb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Let Progress:=Ygpz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Local Abbreviation root:=(Yh guestFn_set_code).
Local Abbreviation WordsKept:=(fun x y:state 64 F=>YFN x y bs tx msg fence first).
Theorem YgqI(Q:state 64 F->state 64 F->Prop) (Lift:forall x y,WordsKept x y ->Q x y) (Join:forall x y z,Step x y ->Q x y ->Q y z ->Q x z) (s t:state 64 F)ptr len key st pad frontier ret lower:mapped s ->G s ->Live s ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb6 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(root,s)=(Some(panSem.Return ret),t) ->lower<=clock t -> (forall x y v tab desc hash,reached root s(Yh guestFn_jset)x ->mapped x ->Progress s x hash ->(forall a,YcM hash 32 a ->YC hash 32 a) ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yl x tx 48=panSem.Word tab ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y/\Q x y) -> (forall b x y v hash,(b=Yh guestFn_get_account \/b=Yh guestFn_modify_state_commit) ->reached root s b x ->mapped x ->Progress s x hash ->Ya x(strlit "addr")key ->evaluate(b,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y/\Q x y) ->Step s t/\Q s t.
Proof.
intros M Gs Ls Code Len Addr Scratch Low Run Time Publish Account.
destruct(hash_entry head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor s t ptr len key st pad frontier ret M Gs Ls Code Len Addr Scratch Low Run)as(en&fin&hp&Visit&Me&Ge&Le&Hash&Narg&Ptr&Key&Words&Own&C&R&High&Preserved&Updates&Back).
pose proof(Ygq1 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s en hp Ge Le High Own C R)as Initial.
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ destruct(proj1(proj1 Ge))as(_&_&_&_&_&_&_&_&_&_&_&_&_&T&_);exact T. }
assert(AfterCall:forall b x y v,reached Yjj en b x ->evaluate(b,x)=(Some(panSem.Return v),y) ->reached root s b x/\mapped x/\lower<=clock y).
{ intros b x y v Hit Body;pose proof(reached_trans _ _ _ _ _ _ Visit Hit)as Site.
pose proof(YaP _ _ _ _ Site)as H;rewrite Run,Body in H;cbn[snd]in H.
exact(conj Site(conj(path_mapped _ _ _ _ M Site)(N.le_trans _ _ _ Time H))). }
pose(I:=fun x=>Progress s x hp/\Q s x).
assert(Next:forall x y,I x ->Step x y/\Q x y ->I y).
{ intros x y(Px&X) (E&Y).
exact(conj(Ygq0 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y hp Px E)(Join s x y(proj1 Px)X Y)). }
assert(Move:forall x y,mapped y ->Yj y=Yj x ->I x ->I y).
{ intros x y My E Px;pose proof Px as(((Gx&Lx&_) &_) &_).
apply(Next x y Px);split.
- exact(Ygpw head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y E Gx Lx).
- apply Lift;intros owns Rt b size O L a W;exact(f_equal(fun z:state 64 F=>memory z a)E). }
assert(Pfin:I fin).
{ refine(YgqH en I tx ptr len hp Me Move _ _ _ _ fin ret Ts Hash Ptr Narg Updates(conj Initial(Lift s en Preserved))).
- intros x(((Gx&_) &_) &_);destruct(proj1(proj1 Gx))as(h&_&_&_&H&A&Cap&_);exists h;auto.
- intros x y p top Mx Frame Keys Keep Px;pose proof Px as(((Gx&Lx&_) &_) &_).
apply(Next x y Px);split.
+exact(Ygpy head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor x y p top Mx Gx Lx Frame Keys Keep).
+apply Lift;apply(Ygiz x y bs tx msg fence first p(table_heap_before _ _ _ _ Frame)).
intros a _;exact(table_older_words _ _ _ _ Frame a).
- intros x y v tab desc Hit T K V Slot Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site&Mx&Ty).
exact(Next x y Px(Publish x y v tab desc hp Site Mx(proj1 Px)Words T K V Slot Body Ty)).
- intros b x y v Which Hit Inh Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site&Mx&Ty).
exact(Next x y Px(Account b x y v hp Which Site Mx(proj1 Px) (Inh key Key)Body Ty)). }
destruct(Move fin t(YI _ _ _ _ Run M)Back Pfin)as((Eff&_) &Last);auto.
Qed.
End Rule.
End QbjS.
Module QbjT.
Import QcY Qd1.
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
Import QjI Qbw QaD Q2h QnK QzT QbUR QbhX QbcO Qui QFj QcX Qas QT QU QbjK Qaw Qan QzJ QaE Qno QSQ QQ QbM Qdc Qac Qai QbB QJ Qab Qfn QhJ QnN QY QN QtL QG Qd3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yro YgN panLang.Skip).
Theorem YgqJ input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=fun x:state 64 HostMemory=>Yke x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->G s ->Live s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yfr s tx 8 20 key ->Yfr s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t/\Live t.
Proof.
intros D start State Live main Map Sys Path U P Initial Rows PL B After O BA Low Sponge Order OriginHead Phase Block Addr Run Time.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(L:w2n log<=w2n tx)by lia.
set(G:=fun z=>State z/\Live z).
assert(Tables:G s)by exact(conj Initial Rows).
assert(Same:forall a b,Yj b=Yj a ->G a ->G b).
{ intros a b E(A&B0);split.
- exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop a b E A).
- exact(YyX bs pl rows n bo arr tx log buf address msg fence first lo a b E B0). }
assert(Optional:forall en last v,reached(Yh guestFn_get_account)s(Yh guestFn_get_account_optional)en ->Yj en=Yj s -> (forall m,Ya s(strlit "addr")m ->Ya en(strlit "addr")m) ->G en ->evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last).
{ intros en last v At E Ad GE Get.
destruct GE as(GE&prior& (rn&layout&Facts) &Bound).
pose proof(YoN s en tx 8 20 key E Phase)as Tx.
pose proof(YoN s en bs 72 20 key E Block)as Bs.
split.
2:{ pose proof(Ya8 _ _ _ _ _ _ _ _ At Run Get)as Cut.
destruct(YgYs input ctxt s0 k en last v lower bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo layout D(QY.reached_trans _ _ _ _ _ _ Root At)U P Get ltac:(lia)ltac:(lia)B After key Tx Bs(Ad _ Addr) (ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))as(next& (count&Result) &Limit).
exists next;split;[exists count,layout;exact Result|exact Limit]. }
refine(Ygmo bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head(Yh guestFn_get_account)s Ms _ en last key v At GE Tx Bs(Ad _ Addr)Get).
intros x y rv AtW Gx Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Root AtW)as Hit.
destruct(indexed_witness_nibble_order input ctxt s0 k x D Hit)as(bs' &nib&BG&Nib&_).
pose proof(Yka input ctxt s0 k sys after_block_read x D Sys(QY.reached_trans _ _ _ _ _ _ Path AtW))as Eq.
pose proof(Ya8 _ _ _ _ _ _ _ _ AtW Run Read)as Cut.
exact(YgI4 input ctxt s0 k lower head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib rv D Map Hit U P Gx PL B L O BA Low Sponge Nib(Order nib(eq_trans(eq_sym Eq)Nib)) (eq_trans OriginHead(eq_trans(eq_sym Eq)Nib))Read ltac:(lia)). }
pose proof(reached_root(Yh guestFn_get_account)s)as Visit.
rewrite YwS in Visit,Run.
destruct(Yff _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(Yeb _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0& -> &Lm& ->).
assert(Tm:G mid).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s(set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold Ya;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in*.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(YaE empty_test final_account b last ret eq_refl Tail)as(u&Test&End).
apply(Same u t(eq_trans Frame(Ykd _ _ _ _ End))).
destruct(Yq9 _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->];[|exact Tb].
assert(At:reached(Yh guestFn_get_account)s YgN b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run Yro YgN panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct Tb as(Tb&prior& (rn&layout&Facts) &Bound).
pose proof(proj1(proj1 Tb))as(hp&os&fs&ws&H&A&Hi&BT&TF&FM&MF&FH&_).
pose proof(QY.reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(Ygq8 start b u hp Map(Yac _ _ _ D)Site H A Hi ltac:(lia)Empty)as(next&Alloc&Keys).
split.
2:{ destruct(YxE b u hp next bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo layout(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound))Alloc(fun k I=>YgZF b u(path_mapped _ _ _ _ Map Site)Empty k ltac:(destruct I as[<-|[<-|[<-|[]]]];discriminate))B After)as(endp& (count&Result) &Limit).
exists endp;split;[exists count,layout;exact Result|exact Limit]. }
destruct Alloc as[_ Pt Al Span BG TG Dom By Keep].
refine(YgI3 head b u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp next(path_mapped _ _ _ _ Map Site)Tb PL B L O BA Low H Pt Al Span BG TG _ _ Dom By(fun a _=>Keep a)).
- apply Keys;cbn;tauto.
- intros[];apply Keys;cbn;tauto.
Qed.
End QbjT.
Module QbjU.
Import QcY Qd1.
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
Import QgL QbjM QnK QzT QbQu Qb8t QbjT QbgK QbjE QbjN QbgJ Qas Qb0 QT QU Qan Qao QbE Qm2 QaE QQ Qa9 Qai Qcn QJ QaV QaQ QN QG Qd3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YgqK input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->G s ->Live s ->YLD s bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx -> (YcG bs key \/Ycj s bs tx msg fence first key) ->Ya s(strlit "addr")key ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya7 s child rec ->Yae s child ->Ybh s child msg ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->YSb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s t/\YFN s t bs tx msg fence first.
Proof.
intros D start G Live main builder Map Sys Path U P Time Gs Ls Reads PL Before After Output Array Floor Sponge Nibble OriginHead Order[Sep|Held]Addr Fr Rlo Gap St Buf Links Body.
- exact(YgqD input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key ret D Map Sys Path U P Time Gs Ls Reads PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Addr Fr Rlo Gap St Buf Links Body).
- pose proof(Yqf s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs)))as Tables.
pose proof(proj1(proj1(proj2 Gs)))as Warm.
destruct(YlY s bs tx msg fence first key Held(proj1(proj2 Reads)))as(Tk&Bk).
pose proof(YaP _ _ _ _ Path)as End;rewrite Body in End;cbn[snd]in End.
destruct(YgqJ input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address(w2n packet+96)key ret D Map Sys Path U P Gs Ls PL Before After Output Array Floor Sponge Nibble OriginHead Tk Bk Addr Body ltac:(lia))as(Gt&Lt).
destruct(Yg5q s child rec bs pl rows n bo arr tx log builder msg fence first Tables Warm Reads Fr Rlo Gap St Buf Links)as(Ix& (e&r&a&b&Fe&_&_& (_&_&_& (_&_&_&_&sp&_&_&_&_&_&_&_&Sp&_&_&_&Cap)) &LM) &_).
destruct(Ygj0 input ctxt s0 k sys s t key ret e sp lower bs pl rows n bo arr tx log builder msg fence first a b D Sys Path U P Time ltac:(lia)Order Ix Addr Tk Bk(proj2(proj1(proj2 Gs)))Fe LM Sp Cap Body)as(((_&Cache&Idx) &_) & (ra&rb&Lt') &Slots&Safe&Pres&Records&Words).
refine(conj(conj Gt(conj Lt(conj Safe(conj Pres(conj Records _)))))Words).
intros _;exact(conj(conj Cache(conj Idx(proj2(proj2(YgqB t bs pl rows n bo arr tx log builder msg fence first e ra rb Lt')))))Slots).
Qed.
End QbjU.
Module QbjV.
Import QcY Qd1 Qan.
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
Import Qcw QnK QzT Qbj5 QbjE QbjS QZ QT QU Qan Qao Qm2 QaE Qcr QQ Qa9 Qac Qai QJ QaV QY QN Qat QG Qd3 QbgJ QgL QbjU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_set_code).
Theorem YgqL input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in let Step:=YSb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in let Progress:=Ygpz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in mapped start ->reached QG.entry_call start main sys ->reached main sys root s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->G s ->Live s ->YCG s child rec bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx -> (YcG bs key \/Ycj s bs tx msg fence first key) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb6 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(root,s)=(Some(panSem.Return ret),t) -> (forall x y v tab desc hash,reached main sys(Yh guestFn_jset)x ->mapped x ->Progress s x hash ->YCG x child rec bs tx msg -> (forall a,YcM hash 32 a ->YC hash 32 a) ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yl x tx 48=panSem.Word tab ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y/\YFN x y bs tx msg fence first) -> (forall x y v hash,reached main sys(Yh guestFn_modify_state_commit)x ->mapped x ->Progress s x hash ->YCG x child rec bs tx msg ->Ya x(strlit "addr")key ->evaluate(Yh guestFn_modify_state_commit,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y/\YFN x y bs tx msg fence first) ->Step s t/\YFN s t bs tx msg fence first.
Proof.
intros D start G Live main Step Progress Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body Publish Commit.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Path))as M.
pose proof(YaP _ _ _ _ Path)as End;rewrite Body in End;cbn[snd]in End.
assert(Keep:forall x h,Progress s x h ->YCG x child rec bs tx msg).
{ intros x h((_&_&Safe&_&_&Replay) &_);exact(Ygpk s x child rec bs tx msg Fr Safe Replay Child). }
refine(YgqI head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After Output Array Floor(fun a b=>YFN a b bs tx msg fence first) (fun _ _ W=>W)_ s t ptr len key st pad frontier ret lower M Gs Ls Code Len Addr Scratch Low Body(N.le_trans _ _ _ Time End)_ _).
- intros a b c(_&_&_&Pres&_);exact(Ygiy a b c bs tx msg fence first Pres).
- intros x y v tab desc h Hit Mx Px.
exact(Publish x y v tab desc h(reached_trans _ _ _ _ _ _ Path Hit)Mx Px(Keep x h Px)).
- intros b x y v h Which Hit Mx Px Key Run Ty.
pose proof(reached_trans _ _ _ _ _ _ Path Hit)as Site.
pose proof(Keep x h Px)as Cx.
destruct Which as[->| ->];[|exact(Commit x y v h Site Mx Px Cx Key Run Ty)].
destruct Cx as(St&Buf&Links&Reads);destruct Px as((Gx&Lx&_&Pass&_) &_).
assert(Ready:YcG bs key \/Ycj x bs tx msg fence first key).
{ destruct Sep as[K|K];[now left|right;exact(Yci s x bs tx msg fence first key Pass K)]. }
exact(YgqK input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key v D Map Sys Site U P Time Gx Lx Reads PL Before After Output Array Floor Sponge Nibble OriginHead Order Ready Key Fr Rlo Gap St Buf Links Run).
Qed.
End QbjV.
Module QbjW.
Import QcY Qd1 Qan.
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
Import QbjH QbjJ QnK Qbj4 QzT Qbj5 QbjE QbgI QbjV QT QU Qan Qao Qm2 QaE Qcr QQ Qa9 Qai QJ QY QN QG Qd3 QbgJ QgL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_set_code).
Theorem YgqM input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in let Step:=YSb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in let Progress:=Ygpz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in mapped start ->reached QG.entry_call start main sys ->reached main sys root s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->G s ->Live s ->YCG s child rec bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx -> (YcG bs key \/Ycj s bs tx msg fence first key) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb6 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(root,s)=(Some(panSem.Return ret),t) -> (forall x y v hash,reached main sys(Yh guestFn_modify_state_commit)x ->mapped x ->Progress s x hash ->YCG x child rec bs tx msg ->Ya x(strlit "addr")key ->evaluate(Yh guestFn_modify_state_commit,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y/\YFN x y bs tx msg fence first) ->Step s t/\YFN s t bs tx msg fence first.
Proof.
intros D start G Live main Step Progress Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body Commit.
refine(YgqL input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret D Map Sys Path U P Time Gs Ls Child PL Before After ltac:(lia)Array ltac:(lia)Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body _ Commit).
intros x y v tab desc hash Site Mx((Gx&Lx&_) &Hash)_ Q T K V Slot Run _.
pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
destruct(Ygq7 start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v Map Ls Gx Lx Hash Q PL Before After Output Array Floor Slot T K V At Run)as(Gy&Regions&Records).
pose proof(Ygq5 start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v Map Ls Gx Lx Hash Q Before After Slot T K V At Run)as Ly.
destruct(Ygpj start x y bs pl rows n bo arr tx log buf msg fence first packet address 48 tab hash desc v Map Lx Before After ltac:(cbn;tauto)Slot T K V At Run)as(Safe&Replay&Preserved).
split;[|exact Preserved].
exact(conj Gy(conj Ly(conj(YM8 x y Safe)(conj Regions(conj Records Replay))))).
Qed.
End QbjW.
Module QbjX.
Import QcY Qd1 Qan.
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
Import QZ QnK Qbj4 QzT Qbj5 QbjE QbgI QT QU Qan Qao Qm2 QaE Qcr QQ Qa9 Qai QJ QY QN QG Qd3 QbjF QbjW QLN Qb3 QbgJ QgL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_set_code).
Theorem YgqN input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in let Step:=YSb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in let Progress:=Ygpz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in mapped start ->reached QG.entry_call start main sys ->reached main sys root s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->G s ->Live s ->YCG s child rec bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx -> (YcG bs key \/Ycj s bs tx msg fence first key) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb6 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(root,s)=(Some(panSem.Return ret),t) -> (forall x y v tab value,reached main sys(Yh guestFn_jset)x ->mapped x ->G x ->Live x ->YCG x child rec bs tx msg -> (YcG bs key \/Ycj x bs tx msg fence first key) ->Yl x tx 16=Word tab ->Ya x(strlit "t")tab ->Ya x(strlit "key")key ->Ya x(strlit "value")value ->evaluate(Yh guestFn_jset,x)=(Some(panSem.Return v),y) ->G y/\Live y/\Ycb x y bs tx msg fence first/\YfW x y tx msg) -> (forall x y v,reached main sys(Yh guestFn_destroy_storage)x ->mapped x ->G x ->Live x ->YCG x child rec bs tx msg ->evaluate(Yh guestFn_destroy_storage,x)=(Some(panSem.Return v),y) ->Step x y/\YFN x y bs tx msg fence first) ->Step s t/\YFN s t bs tx msg fence first.
Proof.
intros D start G Live main Step Progress Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body Journal Destroy.
refine(YgqM input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret D Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body _).
intros en fin rv hash Site Me((Ge&Le&_&ToEntry&_) &_)Ce Ke Run _.
assert(Keep:forall x,Step en x ->YCG x child rec bs tx msg).
{ intros x(_&_&Safe&_&_&Replay);exact(Ygpk en x child rec bs tx msg Fr Safe Replay Ce). }
refine(commit_rule head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address PL Before After ltac:(lia)Array ltac:(lia)en fin key rv Me Ge Le Ke Run _ _).
- intros x y v tab value Hit Mx Sx Slot T K V Eval.
pose proof Sx as(Gx&Lx&_&ToJournal&_).
assert(Ready:YcG bs key \/Ycj x bs tx msg fence first key).
{ destruct Sep as[K0|K0];[now left|right].
exact(Yci en x bs tx msg fence first key ToJournal(Yci s en bs tx msg fence first key ToEntry K0)). }
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Here.
destruct(Journal x y v tab value Here Mx Gx Lx(Keep x Sx)Ready Slot T K V Eval)as(Gy&Ly&Regions&Records).
destruct(Ygpj start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v Map Lx Before After ltac:(cbn;tauto)Slot T K V(reached_trans _ _ _ _ _ _ Sys Here)Eval)as(Safe&Replay&Preserved).
split;[|exact Preserved].
exact(conj Gy(conj Ly(conj(YM8 x y Safe)(conj Regions(conj Records Replay))))).
- intros x y v Hit Mx Sx Eval;pose proof Sx as(Gx&Lx&_).
exact(Destroy x y v(reached_trans _ _ _ _ _ _ Site Hit)Mx Gx Lx(Keep x Sx)Eval).
Qed.
End QbjX.
Module QbjY.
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
Import QaC Qb91 QZ Qlc QT QU FirstDirectRows QSf Qb0m QL7 Qb0h QMn QPR QKh QQE QWB Qb5O Qv8 Qazs Qvx Qaa QtM QaE Qw8 QMq QbNV QSM Qng QaL QQ Qg7 Qac QJ Qcy QXD QKX Qj1 QbNa Qajc Qbi QaK QOk QN Qat QB7 Qau QrE QG QaT Qae Qa8 Qay0 Qfk QcN Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YgqO {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret c:Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yq r) ->YaR s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Y0j hp r key ->Yav(fun b n0=>b=log/\n0=YP)r ->88<=w2n log ->w2n log+YP<=w2n hp ->c<=YbO ->YlN s log c hp r ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yam t bs pl rows n bo arr tx log builder msg fence first/\ exists stop r',Yn t stop/\w2n hp<=w2n stop/\Yq r'=Yq r/\YaR t stop r' /\ YlN t log c stop r' /\Yav(fun b n0=>b=log/\n0=YP)r' /\ (forall X,Yav X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yav X r').
Proof.
intros Tables Member Field R H Al Limit JK Away Low LogEnd Cap Hist M T K V Run.
split.
{ destruct JK as[High|Res].
- destruct(YeWV s t bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret Tables Member Field R H Al Limit(or_introl(or_intror High))M T K V Run)as(_&_&_&_&_&_&_&Post&_).
exact Post.
- exact(YeX6 s t bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret Tables Member Field R H Al Limit Res M T K V Run). }
pose proof(proj1 R)as Ready.
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Frame:forall i off,w2n i<c ->(off=0 \/off=8) ->Yl t(YhD log i)off=Yl s(YhD log i)off).
{ intros i off I Off;unfold Yl;apply(YIf s t hp r key value ret _ Ready H Limit M T K V Run).
destruct(Yy7 log i ltac:(lia)Fit)as(Pos&End).
exists log,YP;split;[exact Low|split;[change(24<=16777216);lia|split;[exact LogEnd|split]]].
- exact(proj1(YfK _ r)Away log YP(conj eq_refl eq_refl)).
- unfold YC;rewrite Yo by lia;destruct Off as[->| ->];lia. }
destruct(YpX s t hp ret M H Al Limit Run)as(_&stop&Ptr&Ast&Span).
destruct(read_result s t hp r key value ret R H Al Limit JK M T K V Run)as[Same|(ns&ord&stop2&Hp2&_&Grown)].
- exists stop,r;split;[exact Ptr|split;[lia|split;[reflexivity|split;[exact(Yrw t hp stop r(proj1 Span)Same)|]]]].
split;[exact(YM0 s t log c c hp stop r r(N.le_refl _)eq_refl Frame(fun k Rg=>YeJN hp r k stop Rg(proj1 Span))Hist)|].
split;[exact Away|intros X AX _;exact AX].
- unfold Yn in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as<-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[lia|split;[reflexivity|split;[exact Grown|]]]].
split;[exact(YM0 s t log c c hp stop r(relocated_row r hp ns ord)(N.le_refl _)eq_refl Frame(fun k Rg=>YeJO t hp r k stop ns ord Rg Grown(proj1 Span))Hist)|].
split;[exact(YeX8 t _ r hp stop ns ord Away ltac:(intros b n0[-> ->];lia)Grown)|].
intros X AX BX;exact(YeX8 t X r hp stop ns ord AX BX Grown).
Qed.
Theorem YgqP {F}(en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first c rv off key value:Yam en bs pl rows n bo arr tx log builder msg fence first ->YuM en tx log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n c<=YbO ->FLOOKUP(globals en)journal_key=Some(ValWord c) ->List.In off[16;48;64] -> (forall hp r,Yn en hp ->Yl en tx off=Word(Yq r) ->YaR en hp r ->Y0j hp r key) ->Ya en(strlit "t")(theWord(Yl en tx off)) ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->mapped en ->evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) ->FLOOKUP(globals fin)journal_key=Some(ValWord c) ->Yam fin bs pl rows n bo arr tx log builder msg fence first/\YuM fin tx log.
Proof.
intros Rw OH Before After Low Cap Count Ioff RQ T0 K V Me Run Cf.
pose proof Rw as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&Gr&ND&Bnd).
destruct(OH hp c H Count off Ioff)as(r&Sr&Tr&Ap&Hist).
assert(T:Ya en(strlit "t")(Yq r))by(rewrite Sr in T0;exact T0).
assert(LogHp:w2n log+YP<=w2n hp)by lia.
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(Y6b en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Tr)as Ir.
pose proof(proj2(proj1 Gr r Ir))as ApO.
assert(FS:forall base bytes a,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->YoM base bytes(Yq r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(Yc5(table_arrays_at r))(table_stride r) ->YC base bytes a ->memory fin a=memory en a).
{ intros base bytes a B1 B2 B3 Out Cell;apply(YIf en fin hp r key value rv a(proj1 Tr)H Lim Me T K V Run).
exists base,bytes;exact(conj B1(conj B2(conj B3(conj Out Cell)))). }
assert(Otx:YS bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;split;reflexivity).
assert(TxKeep:forall o0,o0+8<=72 ->Yl fin tx o0=Yl en tx o0).
{ intros o0 O;unfold Yl;destruct(Bnd tx 72 Otx)as(L1&L2&L3).
apply(FS tx 72);[exact L1|exact L2|exact L3|exact(proj1(YfK _ r)ApO tx 72 Otx)|unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia]. }
assert(JKeep:forall i o0,w2n i<w2n c ->(o0=0 \/o0=8) ->Yl fin(YhD log i)o0=Yl en(YhD log i)o0).
{ intros i o0 I Oo;unfold Yl;destruct(Yy7 log i ltac:(lia)Fit)as(Ps&Es).
apply(FS log YP);[exact Low|change(24<=16777216);lia|exact LogHp|exact(proj1(YfK _ r)Ap log YP(conj eq_refl eq_refl))|].
unfold YC;rewrite Yo by lia;destruct Oo as[->| ->];lia. }
destruct(YgqO en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields(match off with 16=>Build_record_table 16 20 24 32|48=>Build_record_table 48 32 32 8|_=>Build_record_table 64 52 56 8 end)r hp key value rv(w2n c)Rw ltac:(cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];cbn;tauto)ltac:(cbn[owner_record];cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];exact Sr)Tr H Al Lim(RQ hp r H Sr Tr)Ap Low LogHp Cap Hist Me T K V Run)as(Rf&stop&r' &Pst&Grow&Ida&Tf&Kf&ApJ' &_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dfin&_&Bfin&_).
split;[exact Rf|].
intros hp' jn' H' C' off2 Ioff2.
pose proof(Ydf fin stop hp' Pst H')as E1;subst hp'.
rewrite Cf in C';injection C' as E2;subst jn'.
assert(O8:forall o0,List.In o0[16;48;64] ->o0+8<=72)by(intros o0 Io;cbn[List.In]in Io;destruct Io as[<-|[<-|[<-|[]]]];lia).
destruct(N.eq_dec off2 off)as[->|Ne].
- exists r';split;[rewrite TxKeep by(exact(O8 off Ioff));rewrite Ida;exact Sr|exact(conj Tf(conj ApJ' Kf))].
- destruct(OH hp c H Count off2 Ioff2)as(r2&Sr2&Tr2&Ap2&Hist2).
pose proof(Y6b en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off2 r2 Lay Ioff2 Sr2 Tr2)as Ir2.
destruct(YeXB en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as(f16&f48&f64&_&_&_&S16&S48&S64&D1&D2&D3).
pose proof(YeXC en tx f16 f48 f64 off off2 r r2 S16 S48 S64 D1 D2 D3 Ioff Ioff2 ltac:(intro E;apply Ne;symmetry;exact E)Sr Sr2)as Dr.
pose proof(proj2 Gr r r2 Ir Ir2 Dr)as A12.
exists r2;split;[rewrite TxKeep by(exact(O8 off2 Ioff2));exact Sr2|].
split.
+apply(Yrw fin hp stop r2 Grow).
apply(YeU en fin hp r2 Tr2 Dfin Bfin).
intros b len x Seg Cell;destruct(proj1 Tr2)as(L&W&Wide&Rep).
destruct(YcI en hp _ _ _ _ Rep L Wide b len Seg)as(Lb&Ln&Eb).
exact(FS b len x Lb Ln Eb(proj1(YfK _ r)A12 b len Seg)Cell).
+split;[exact Ap2|].
refine(YM0 en fin log(w2n c)(w2n c)hp stop r2 r2(N.le_refl _)eq_refl _(fun k Rg=>YeJN hp r2 k stop Rg Grow)Hist2).
intros i o0 I Oo;exact(JKeep i o0 I Oo).
Qed.
Theorem YgqQ {F}(s t:state 64 F)r hp key value ret:YaR s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Y0j hp r key ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop r',Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yq r'=Yq r/\Yau r'=Yau r/\table_stride r'=table_stride r/\YaR t stop r' /\ (forall X,Yav X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yav X r').
Proof.
intros R H Al Limit JK M T K V Run.
destruct(YpX s t hp ret M H Al Limit Run)as(_&stop&Ptr&Ast&Span).
destruct(read_result s t hp r key value ret R H Al Limit JK M T K V Run)as[Same|(ns&ord&stop2&Hp2&_&Grown)].
- exists stop,r;refine(conj Ptr(conj Ast(conj Span(conj eq_refl(conj eq_refl(conj eq_refl(conj _ _))))))); [exact(Yrw t hp stop r(proj1 Span)Same)|intros X AX _;exact AX].
- unfold Yn in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as<-.
exists stop,(relocated_row r hp ns ord);refine(conj Ptr(conj Ast(conj Span(conj eq_refl(conj eq_refl(conj eq_refl(conj Grown _)))))));intros X AX BX;exact(YeX8 t X r hp stop ns ord AX BX Grown).
Qed.
Theorem YgqR {F}(start s t:state 64 F)off tab key value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:let P:=fun x:state 64 F=>YbL x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->88<=w2n tx ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->reached QG.entry_call start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->List.In off[16;48;64] ->Yao s tx off tab ->P s ->w2n log+YP<=w2n tab -> (forall hp r,Yn s hp ->Yq r=tab ->YaR s hp r ->Y0j hp r key) ->P t/\(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YC b len a ->~(w2n log<=w2n a<w2n log+YP) ->memory t a=memory s a).
Proof.
intros P Ms Tx Low Before After At Run T K V Ioff Slot Live Floor RQ.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct Live as(prior& (rn&N&Cap&D&Tg&R&O&E&Cv) &Pfloor).
pose proof R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
destruct(E hp old fresh warm Lay)as(Gr&Ne).
assert(W:Yet0 s bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm)by(exact(conj N(conj Cap(conj D(conj Tg(conj Lay(conj O(conj E Cv)))))))).
destruct(YfwK false start s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first ret rn prior L hp old fresh warm off tab Ms At W Before After Ioff Slot T Floor Run)as(c&_&Nt&Capt&Dt&Tgt).
destruct D as(h0&outer&rws&Reg&Grow&Id&Dir&Ptr&Keys&Inner).
pose proof Dir as(Ts&_&_&_&H0&_&Jl&Jc&_).
pose proof(Ydf s hp h0 H H0)as ->.
assert(Fit1:w2n rn+1<dimword 64)by(change YbO with 524288 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(TxHp:w2n tx+72<=w2n hp)by lia.
destruct(O hp rn H N off Ioff)as(r&Sr&Trw&Apl&_).
assert(Ar:Yq r=tab)by(destruct Slot as(_&Sl);rewrite Sr in Sl;injection Sl as E0;exact E0).
pose proof(Y6b s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Trw)as Ir.
pose proof(RQ hp r H Ar Trw)as Query.
destruct(YeXu QG.entry_call start s t hp log rn tab ret M H Lim ltac:(lia)Jl Jc N T Al At Run)as(_&_&_&_&_&_&Room&_).
set(Q:=fun u:state 64 F=>(Yam u bs pl rows n bo arr tx log builder msg fence first/\YuM u tx log) /\ exists stop r',Yn u stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yq r'=Yq r/\Yau r'=Yau r/\table_stride r'=table_stride r/\YaR u stop r' /\ (forall X,Yav X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yav X r')).
assert(QEq:forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mm Gg Dd Bb((Rx&Ox) &stop&r1&Px&Ax&Sx&E1&E2&E3&Tx1&Apx).
split;[split;[exact(Yha x y _ _ _ _ _ _ _ _ _ _ _ _ Rx Mm Gg Dd Bb)|exact(YeXl x y tx log Mm Gg Dd Bb Ox)]|].
exists stop,r1;refine(conj _(conj Ax(conj Sx(conj E1(conj E2(conj E3(conj(Yij x y stop r1 Mm Dd Bb Tx1)Apx))))))).
unfold Yn;rewrite Gg;exact Px. }
destruct(Yea4 Q QG.entry_call start s t bs pl rows n bo arr tx log builder msg fence first hp rn tab key value ret Ms R O H Al Jl Jc N Fit1 T K V At Run Before After QEq)as((Rt&Ot) &stop&r' &Pt&At' &Span&Ea&Eb&Es&Rd0&ApT).
{ intros en u v OldEn DEn BEn(top0&H0e&A0e&S0e)Ren OHen Cen Men Tn Kn Vn Run2 Cu.
assert(Tre:YaR en top0 r).
{ apply(YY8 en hp top0 r);[|exact(proj1 S0e)].
apply(YeU s en hp r Trw DEn BEn).
intros b len cell Sg C;pose proof(Yjm s hp r b len Trw Sg)as Bl.
apply OldEn;[unfold YC in C;lia|].
pose proof(Apl log YP b len(conj eq_refl eq_refl)Sg)as Sp;unfold YU,YC in*;lia. }
assert(Tn':Ya en(strlit "t")(Yq r))by(rewrite Ar;exact Tn).
assert(QueryEn:Y0j top0 r key)by(destruct Query as[Hi|Res];[now left|right;exact(Yf0p hp top0 r key Res(proj1 S0e))]).
assert(SlotEn:Yl en tx off=Word(Yq r)).
{ destruct(YeKi off Ioff)as(i&spec&S&Off&_).
pose proof(YeVO s en bs pl rows n bo arr tx log builder msg fence first hp transaction_fields spec R H Before After(List.nth_error_In _ _ S)OldEn)as Keep.
change(Yl en tx(record_offset spec)=Yl s tx(record_offset spec))in Keep;rewrite Off in Keep;now rewrite Keep. }
split.
{ assert(Capacity:w2n(rn+n2w 1)%w<=YbO)by(rewrite w2n_add_small by exact Fit1;lia).
apply(YgqP en u bs pl rows n bo arr tx log builder msg fence first(rn+n2w 1)%w v off key value Ren OHen Before After Low Capacity Cen Ioff).
- intros h2 q H2 AtQ Tq;rewrite SlotEn in AtQ;injection AtQ as AQ.
pose proof(Ydf en top0 h2 H0e H2)as SameHeap;subst h2.
assert(Eq:r=q)by(eapply(Ya9 en top0 top0);[exact(proj1 Tre)|exact(proj1 Tq)|exact AQ]).
now subst q.
- rewrite SlotEn;exact Tn'.
- exact Kn.
- exact Vn.
- exact Men.
- exact Run2.
- exact Cu. }
destruct(YgqQ en u r top0 key value v Tre H0e A0e(proj2 S0e)QueryEn Men Tn' Kn Vn Run2)as(stop&r1&P1&A1&S1&E1&E2&E3&T1&Ap1).
assert(Sp1:w2n hp<=w2n stop<=w2n Yy)by(split;[exact(N.le_trans _ _ _(proj1 S0e)(proj1 S1))|exact(proj2 S1)]).
exists stop,r1;refine(conj P1(conj A1(conj Sp1(conj E1(conj E2(conj E3(conj T1 _))))))).
intros X AX BX;apply Ap1;[exact AX|intros b n0 Xb;eapply N.le_trans;[exact(BX b n0 Xb)|exact(proj1 S0e)]]. }
pose proof(proj1 Rd0)as Rd.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byt&_).
pose proof Rt as(h2&o2&f2&w2&Lay2).
pose proof Lay2 as(_&_&_&_&_&_&_&_&Gb2&Gt2&_).
pose proof Lay as(_&_&_&_&_&_&_&_&Gb1&Gt1&_).
assert(Tr:Ya s(strlit "t")(Yq r))by(rewrite Ar;exact T).
assert(IrG:List.In r(L++(old++fresh)++warm))by(apply in_or_app;right;exact Ir).
pose proof(YebT QG.entry_call start s t r key value ret bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L Lay Gr IrG Before After Ms Jl Jc Tr K V At Run)as Kt.
destruct(YeaB s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r r' stop Lay Gr Ne Ir Pt At' Span ltac:(rewrite Gb2,Gb1;reflexivity)ltac:(rewrite Gt2,Gt1;reflexivity)Dom Byt Kt Ea Eb Es Rd ApT)as(_&Et).
split.
2:{ exact(Yfw6 QG.entry_call start s t r key value ret bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L Lay Gr IrG Before After Ms Jl Jc Tr K V At Run). }
exists prior;split;[exists c|exact Pfloor]. exact(conj Nt(conj Capt(conj Dt(conj Tgt(conj Rt(conj Ot(conj Et Cv))))))).
Qed.
End QbjY.
Module QbjZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qab Qao Qv8 Qa8 Qau Qcw QoK QcN Qg9 QaT.
Import lemmas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YgqS {F}(s:state 64 F)hp r key:YaR s hp r ->w2n key+Yau r+7<=w2n(Yq r) ->YpU(Yq r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r)) (array_order(table_arrays_at r))(Yc5(table_arrays_at r))(table_stride r)key(Yau r).
Proof.
intros((Base&Width&Wide&Min&Ak&An&Ao&End&pos&next&live&slots&Lay&_) &_)Bound.
pose proof Lay as((Low&NR&_) &KL&_).
split;[apply YblU;lia|split;[lia|]].
eapply YblW;[exact Lay|apply YblU;lia|lia].
Qed.
End QbjZ.
Module Qbja.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC QLN QbbE QbUw QnK QbjI QzT QbjY Qb92 Qb91 Qb3 Qui QbbF Qas QZ QT Q8d QU Qvx Qm2 QaE QQ Qac QJ Qcy Qkf QkY Qaxz QaQ QN Qau QbjZ QG QaT Qae QdJ QcN QgL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma account_query {F}(s:state 64 F)bs tx msg fence first owns tab hp r key:Y7 s bs tx msg fence first owns ->Yb7 s tx -> (YcG bs key \/Ycj s bs tx msg fence first key) ->Yl s tx 16=Word tab ->Yn s hp ->Yq r=tab ->YaR s hp r ->Y0j hp r key.
Proof.
intros(h&old&fresh&warm&Ptr&_&_&Gap&_&_&_&_&_&_&_&Tx&_&Gr&_)Fields Sep Slot H E Tr.
destruct(YES _ _ _ 1%nat(Build_record_table 16 20 24 32)Tx eq_refl)as(q&AtQ& (_&Val) &Width&_).
change(Yl s tx 16=Word(Yq q))in Val;rewrite Slot in Val;injection Val as A.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
assert(Eq:r=q)by(eapply(Ya9 s hp h);[exact(proj1 Tr)|exact(proj1(proj1 Gr q Iq))|congruence]).
subst q;change(Yau r=20)in Width.
destruct Sep as[[Early|High]|Held].
3:{ right;refine(YgU9 s bs tx msg fence first key(Build_record_table 16 20 24 32)hp r Held ltac:(cbn;auto 10)eq_refl _ H(proj1 Tr)).
rewrite E;exact Slot. }
- right;apply(YgqS s hp r key Tr).
pose proof(Fields(Build_record_table 16 20 24 32)tab ltac:(cbn;auto 10)Slot);rewrite E,Width;lia.
- left;now rewrite Width.
Qed.
Theorem YgqT {F}(start head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value ret:let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in mapped start ->G s ->Live s -> (YcG bs key \/Ycj s bs tx msg fence first key) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Yl s tx 16=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->reached QG.entry_call start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->G t/\Live t/\Ycb s t bs tx msg fence first/\YfW s t tx msg.
Proof.
intros G Live Ms Gs(prior& (rn&L&N&C&D&Tg&R&O&E&Cv) &Pf)Sep PL Before After Bo Arr Floor Slot T K V At Run.
set(builder:=BuilderKeyBuffer buf).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Own:base log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(proj2(proj1(proj2 Gs)))as Fields.
assert(Rows:YbL s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L).
{ exists prior;split;[exists rn;exact(conj N(conj C(conj D(conj Tg(conj R(conj O(conj E Cv)))))))|exact Pf]. }
pose proof R as(h0&_&fresh0&_&_&_&_&_&_&_&_&_&_&_&_&Tx&_&_&_&Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low&_).
destruct(YES _ _ _ 1%nat(Build_record_table 16 20 24 32)Tx eq_refl)as(q&_& (Dom&_) &_).
pose proof(Fields(Build_record_table 16 20 24 32)tab ltac:(cbn;auto 10)Slot)as Gap.
destruct(YgqR start s t 16 tab key value ret bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L Ms ltac:(lia)ltac:(lia)Before After At Run T K V ltac:(cbn;tauto) (conj Dom Slot)Rows ltac:(lia) (fun h a=>account_query s bs tx msg fence first base tab h a key R Fields Sep Slot))as((last& (c&PostLive) &Bound) &_).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YEG QG.entry_call start s t hp log tab key value ret M H Lim Fit J Cap T K V At Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
pose proof(path_mapped _ _ _ _ Ms AtE)as Me.
destruct(Ygq6 s en bs tx log msg fence first hp next _ rn tab base 16 ltac:(cbn;tauto)M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
pose proof(YgIm head s en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp next _ M Gs H Aln Span PL Before After Bo Arr Floor Ge De Be Jf)as Gen.
assert(Entries:Ycb s en bs tx msg fence first).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(Yrm s bs tx msg fence first extra base Rt R)as Both.
pose proof(proj1(Ygq6 s en bs tx log msg fence first hp next _ rn tab both 16 ltac:(cbn;tauto)M Both H Aln Span Before After ltac:(right;left;left;right;right;right;left;right;split;reflexivity)O N Slot Ge De Be Jf))as Entry.
exact(Yd3 en bs tx msg fence first both extra(fun b len I=>or_introl I)Entry). }
assert(Key:YcG bs key \/Ycj en bs tx msg fence first key).
{ destruct Sep as[Early|Held];[now left|right].
refine(Yci s en bs tx msg fence first key _ Held).
exact Entries. }
assert(Undo:Yf1t en tab key).
{ exists next,r;exact(conj Hen(conj A(conj Tr(account_query en bs tx msg fence first base tab next r key Pen(proj2(proj1(proj2 Gen)))Key Se Hen A Tr)))). }
pose proof(Yf1x head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(Build_record_table 16 20 24 32)tab key value rv Me Gen ltac:(cbn;auto 10)ltac:(cbn;intuition discriminate)Se Undo Te Ke Ve Ev)as Gfin.
split;[exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Ft Gfin)|].
split;[exists last;split;[exists c,L;exact PostLive|exact Bound]|].
assert(Post:forall extra,Y7 s bs tx msg fence first extra ->Y7 fin bs tx msg fence first extra).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(Entries both(Yrm s bs tx msg fence first extra base Rt R))as P.
destruct(Yf1v en fin bs tx msg fence first(Build_record_table 16 20 24 32)tab key value rv both ltac:(right;left;left;left;auto)ltac:(right;left;right;auto)ltac:(right;right;auto)Me P ltac:(cbn;auto 10)Undo Se Te Ke Ve Ev)as(Fin&_).
exact(Yd3 fin bs tx msg fence first both extra(fun b len I=>or_introl I)Fin). }
split.
- intros extra Rt;exact(YTJ fin t bs tx msg fence first extra Ft(Post extra Rt)).
- pose proof Pen as Re.
refine(Yho s en t tx msg(YgVf s en bs pl rows n bo arr tx log builder msg fence first hp next R Re H After De Be Jf)_).
refine(Yho en fin t tx msg _(YgV fin t tx msg Ft)).
refine(YgVe en fin bs pl rows n bo arr tx log builder msg fence first(Build_record_table 16 20 24 32)tab rv Re(Post base R)ltac:(cbn;auto 10)ltac:(intros spec[->| ->];cbn;lia)Se Me Te _).
left;exists key,value;auto.
Qed.
End Qbja.
Module Qbjb.
Import QcY Qd1 Qan.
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
Import QnK QzT Qbj5 QbjE QT QU Qan Qao Qm2 QaE Qcr QQ Qa9 Qai QJ QY QN QG Qd3 QbjF QbjW QbjX Qbja QbgJ QgL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation root:=(Yh guestFn_set_code).
Theorem YgqU input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in let Step:=YSb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in let Progress:=Ygpz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in mapped start ->reached QG.entry_call start main sys ->reached main sys root s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->G s ->Live s ->YCG s child rec bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx -> (YcG bs key \/Ycj s bs tx msg fence first key) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb6 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(root,s)=(Some(panSem.Return ret),t) -> (forall x y v,reached main sys(Yh guestFn_destroy_storage)x ->mapped x ->G x ->Live x ->YCG x child rec bs tx msg ->evaluate(Yh guestFn_destroy_storage,x)=(Some(panSem.Return v),y) ->Step x y/\YFN x y bs tx msg fence first) ->Step s t/\YFN s t bs tx msg fence first.
Proof.
intros D start G Live main Step Progress Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body Destroy.
refine(YgqN input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret D Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body _ Destroy).
intros x y v tab value Site _ Gx Lx _ Ready Slot T K V Eval.
exact(YgqT start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value v Map Gx Lx Ready PL Before After Output Array Floor Slot T K V(reached_trans _ _ _ _ _ _ Sys Site)Eval).
Qed.
End Qbjb.
Module Qbjc.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QBJ Qez QT Qag QaW Qa7 Qcg Qbg Qdh Qaf QsE QJ QY QN QG Qay Qby.
Open Scope N_scope.
Local Opaque evaluate.
Import QbLP.
Theorem YgqV input ctxt s0 k en p u bs tx log:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_destroy_storage)en ->reached(Yh guestFn_destroy_storage)en p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->w2n bs+80<=w2n tx ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs)) /\w2n(YD bs)+64<=w2n log.
Proof.
intros D start Root Local Bs Ts Journal Pos;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0087.QsE.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfz _ _ _ Closed _ _ _ _ C Good destroy_requires_initialization Root)as(q&st&Q&At&Path).
pose proof(Yc3 Yea _ _ _ _ C At Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ Path Local)as Full.
destruct(YA3 input ctxt s0 k st p u bs tx D At Full Bs Ts Pos)as(j&Lo&Hi&J).
destruct(initialized_block_key_address input ctxt s0 k st D At)as(base&BG&Key).
pose proof(YJ _ _ C _ _ At)as Cs.
destruct journal_globals_fixed as((JStable&JK) &_).
rewrite(proj2(Yai _ _ JK _ _ _ _ Cs JStable Full)),J in Journal;injection Journal as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full)),BG in Bs;injection Bs as<-.
rewrite(proj2(Yai _ _ Keeps _ _ _ _ Cs Stable Full));split;[exact Key|lia].
Qed.
End Qbjc.
