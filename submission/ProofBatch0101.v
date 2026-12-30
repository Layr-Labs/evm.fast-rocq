From Candidate Require Import ProofBatch0054 ProofBatch0080 ProofBatch0063 ProofBatch0055 ProofBatch0040 ProofBatch0047 ProofBatch0011 ProofBatch0003 ProofBatch0100 ProofBatch0086 ProofBatch0057 ProofBatch0044 ProofBatch0094 ProofBatch0085 ProofBatch0095 ProofBatch0089 ProofBatch0097 ProofBatch0090 ProofBatch0096 ProofBatch0006 ProofBatch0000 ProofBatch0026 ProofBatch0073 ProofBatch0034 ProofBatch0007 ProofBatch0072 ProofBatch0083 ProofBatch0024 ProofBatch0039 ProofBatch0025 ProofBatch0065 ProofBatch0062 ProofBatch0013 ProofBatch0059 ProofBatch0075 ProofBatch0023 ProofBatch0067 ProofBatch0014 ProofBatch0021 ProofBatch0035 ProofBatch0004 ProofBatch0002 ProofBatch0077 ProofBatch0056 ProofBatch0093 ProofBatch0060 ProofBatch0071 ProofBatch0082 ProofBatch0012 ProofBatch0046 ProofBatch0098 ProofBatch0045 ProofBatch0028 ProofBatch0092 ProofBatch0010 ProofBatch0022 ProofBatch0064 ProofBatch0019 ProofBatch0074 ProofBatch0091 ProofBatch0001 ProofBatch0081 ProofBatch0076 ProofBatch0061 ProofBatch0066 ProofBatch0088 ProofBatch0099 ProofBatch0038 ProofBatch0041 ProofBatch0052 ProofBatch0058 ProofBatch0087 ProofBatch0069 ProofBatch0053 ProofBatch0049 ProofBatch0078 ProofBatch0036 ProofBatch0070 ProofBatch0079 ProofBatch0084 ProofBatch0018 ProofBatch0037 ProofBatch0043 ProofBatch0032 ProofBatch0009 ProofBatch0051 ProofBatch0029 ProofBatch0042 ProofBatch0050 ProofBatch0020 ProofBatch0008 ProofBatch0005 ProofBatch0068 ProofBatch0030 ProofBatch0031 ProofBatch0033.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE Require Parameters.
Module Qbgy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA Qb6 Qd6 Qa6 QaI Qaq Qaz Qae Qad QbgV QOZ QaR.
Open Scope N_scope.
 
Definition YZ7 {F}(h x:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=Yao x bs pl rows n bo arr tx log builder msg fence first ->Yb8 h x bs tx msg fence first.
Lemma Ygod {F}(h x y:state 64 F)(kb:word 64)bs pl rows n bo arr tx log builder msg fence first:88<=w2n kb ->w2n kb+128<=w2n bs ->Yak bs tx ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
(forall a,w2n a+8<=w2n Yz ->
(w2n a+8<=w2n kb \/w2n kb+32<=w2n a) ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory y a=memory x a) ->YZ7 h x bs pl rows n bo arr tx log builder msg fence first ->YZ7 h y bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Low Fit Order G D B W Pre Ry.
assert(Rx:Yao x bs pl rows n bo arr tx log builder msg fence first).
{ exact(YJp y x kb bs pl rows n bo arr tx log builder msg fence first Ry Low Fit Order(eq_sym G)(eq_sym D)(eq_sym B)(fun a A I J=>eq_sym(W a A I J))
(YS bs pl rows n bo arr tx log builder fence first)Ry). }
exact(YeO h x y bs tx msg fence first(Pre Rx)
(YJp x y kb bs pl rows n bo arr tx log builder msg fence first Rx Low Fit Order G D B W)).
Qed.
Lemma Ygoe {F}(h x y:state 64 F)(kb:word 64)bs pl rows n bo arr tx log builder msg fence first:88<=w2n kb ->w2n kb+128<=w2n bs ->Yak bs tx ->Yln x y ->YZ7 h x bs pl rows n bo arr tx log builder msg fence first ->YZ7 h y bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Low Fit Order(G&D&B&W).
exact(Ygod h x y kb bs pl rows n bo arr tx log builder msg fence first
Low Fit Order G D B(fun a A _ _=>W a A)).
Qed.
End Qbgy.
Module Qbgz.
Import Qb9H Qcz QdD.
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
Import QbUB Qjp QIx QbMi Qbgq Qbgx Qhe QhH QbZ9 QbZ8 QOZ QbMh Qwc Q9Q Qbgv Qbgw Qbgp Qb6 Qqz Qbgy QbN6 QbNb QbTt QbUE QbTu QDN QbNG Qbgb Qty QbUe Qar QY QT Quw Qcc Qvl Qan Qr8 Qap Qh2 QaD QAK QdE QQ Qa6 Qab Qai Qao QJ Qb8 QeI Qaa QN SiteTracker QG Qaz Qbv QdX Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Local Abbreviation original:=(Yi guestFn_get_storage_original).
Theorem Ygof input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site0 x0 args0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->Ycb h bs tx msg fence first target ->w2n pl+64<=w2n ws ->Ycf h ws bs ->Yks pl bs msg cache ->Yf9 h tx ->G h ->R h items ->YbZ h bs tx ->evaluate(opcode,h)=(r,t) ->lower<=clock t ->lreach opcode h site0 x0 ->YN site0(strlit "set_storage")args0 ->(G x0/\R x0 items/\YbZ x0 bs tx/\Yfx h x0 tx msg) /\YZ7 h x0 bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Ih Run Time At0 Here0.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Inv:=fun u=>G u/\R u items/\YbZ u bs tx/\Yfx h u tx msg).
pose(RM:=Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
refine(YgL5 h t ev(fun u=>Inv u/\YZ7 h u bs pl rows n bo arr tx log builder msg fence first)r lower site0 x0 args0 M Ev Fr _ _ _(conj(conj Gh(conj Rh(conj Ih(Ygw h h tx msg eq_refl)))) (fun _ _ RX=>RX))Run Time At0 Here0).
- intros x y Eq((Gx&Rx&Ix&Cx) &Pre);split.
2:{ intros _;exact(YeO h x y bs tx msg fence first(Pre(RM x Gx))
(Ya4 x y bs tx msg fence first Eq)). }
exact(conj(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx)
(conj(YcN x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx)
(conj(YdO x y bs tx Eq Ix)(YgG h x y tx msg Cx(Ygw x y tx msg Eq))))).
- intros x y Mx Op((Gx&Rx&Ix&Cx) &Pre);split.
2:{ exact(Ygoe h x y kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Op Pre). }
pose proof(YNB head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)as Gy;split;[exact Gy|].
split;[exact(Yyr x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)|].
destruct Op as(Gl&Dm&B&W).
split.
+exact(YgKO x y bs pl rows n bo arr tx log builder msg fence first kb(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)Ix ltac:(lia)Order Gl Dm B(or_introl W)).
+pose proof(RM x Gx)as(hp&_&_&_&H&_&Lim&_).
refine(YgG h x y tx msg Cx(YgOc x y bs pl rows n bo arr tx log builder msg fence first hp(RM x Gx)(RM y Gy)H Dm B _)).
change(w2n hp<=scratchStart)in Lim;intros;apply W;lia.
- intros site f args x p ls rt v z Split At Here((Gx&Rx&Ix&Cx) &Pre)En Body Bound.
split.
2:{ destruct Split as[Allowed|[->|[->| ->]]].
+ {
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDd At))Ev)as Ex.
destruct(YIl h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(Ygod h x z kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Gl Dom Byte _ Pre).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(Yur ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+destruct(proj2(YgoI head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&c&d&_& (fl&Car) &ML).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDd At))Ev)as Ex.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv7)as ->.
set(e:=set_locals ls(dec_clock x))in*.
intros _ X RX;specialize(Pre(RM x Gx)X RX).
exact(YgnQ head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v ltac:(lia)Mx Fr Ex(All site x At) (Yiv x e fl ev c d eq_refl Car)ML
Order PL Gap After O BA Low(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(YcN x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Body X(Ya4 x e bs tx msg fence first eq_refl X Pre)).
+destruct(YgoY input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound)as(Tbl&Step).
intros _;exact(YeO h x z bs tx msg fence first(Pre Tbl)Step).
+destruct(YgoL input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Position Pre Gh Rh At Here En Body Bound Ix)as(Tbl&Step).
intros _;exact(YeO h x z bs tx msg fence first(Pre Tbl)Step). }
assert(Keep:(G z/\ R z items) /\(YbZ x bs tx ->YbZ z bs tx) ->Yfx h z tx msg ->Inv z)by(intros((A&B) &F)C;exact(conj A(conj B(conj(F Ix)C)))).
destruct Split as[Allowed|[->|[->| ->]]].
+ {
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDd At))Ev)as Ex.
destruct(YIl h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
destruct(YfyN head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz&Rz&_).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(Yur ev ptr Fr Bad);lia.
- split;[exact Gz|split;[exact Rz|split]].
refine(YgKO x z bs pl rows n bo arr tx log builder msg fence first kb(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)Ix ltac:(lia)Order Gl Dom Byte _).
destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(Yur ev ptr Fr Bad);lia.
refine(YgG h x z tx msg Cx _).
pose proof(RM x Gx)as(cursor&_&_&_&H&_&Lim0&_).
destruct Eff as[S|[W|W]].
+apply(YgOc x z bs pl rows n bo arr tx log builder msg fence first cursor(RM x Gx)(RM z Gz)H Dom Byte).
intros ptr A B;apply S;intro Bad;pose proof(Yur ev ptr Fr Bad);lia.
+apply(YgOc x z bs pl rows n bo arr tx log builder msg fence first cursor(RM x Gx)(RM z Gz)H Dom Byte).
intros;apply W;right;lia.
+exact(YgVF x z bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)Gl Dom Byte W(RM x Gx)). }
+apply Keep.
*destruct(proj2(YgoI head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&_);exact(conj Post Iwarm).
*exact(proj1(proj2(YgoK h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M
Links Ev Fr Kb K88 Kpl Order PL All Cache(proj1(proj1(proj2 Gh))) (proj2(proj1(proj2 Gh)))))x site args p ls rt v z At Here En Body).
+apply Keep.
*exact(YgoX input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YAL pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_);lia)Loc)Gh Rh At Here En Body Bound).
*exact(YgoZ input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL All
Safe Ptr Cell Key Cache ltac:(intros base len r0 l I;apply(Sep base len r0 l);tauto)
(proj1(proj1(proj2 Gh))) (proj2(proj1(proj2 Gh)))At Here En Body Bound).
+destruct(Ygoc input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc(Yca h x bs tx msg fence first target(Pre(RM x Gx))Position)Gh Rh At Here En Body Bound Ix Marks)as((A&B) &Iz&Cz).
exact(conj A(conj B(conj Iz Cz))).
Qed.
End Qbgz.
Module Qbh0.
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
Import QaA Qb6 Qbgy QT Qag QU QRo Qe5 Qcc QaJ QbD Qap QaF QaU QQ Qbk QaE Qce QJ Qgl Qac QoF Qil QaI Qm3 QN QGf QbEw Qat Qgx.
Open Scope N_scope.
Import ListNotations.
Import Ast.
Local Opaque evaluate Yh dispatcher guestAst.
 
Lemma Ygog {F} (op:N) (Kind:List.In op Yfb7)main(start a out:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:Ya5 a ev rec ->reached main start YA a ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->let Q:=fun y=>YZ7 a y bs pl rows n bo arr tx log builder msg fence first/\YF y ev/\
FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec) /\Ybh y in(forall h y r,reached main start(Yi(YuI op))h ->Yl h=Yl a ->evaluate(Yi(YuI op),h)=(r,y) ->Yaf r ->YZ7 a y bs pl rows n bo arr tx log builder msg fence first) ->evaluate(YA,a)=(None,out) ->YZ7 a out bs pl rows n bo arr tx log builder msg fence first/\YF out ev/\FLOOKUP(globals out)(strlit "cur_cont")=Some(ValWord rec).
Proof.
intros Live Site Fetch M Fe Gap Low Q Body Call.
set(en:=YaZ a(n2w op)).
pose proof(YiN main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->Q x ->Q y).
{ intros x y SF(I&St).
split.
{ intro Ry;exact(YeO a x y bs tx msg fence first(I(Ycm y x bs pl rows n bo arr tx log builder msg fence first(eq_sym SF)Ry))
(Ya4 x y bs tx msg fence first SF)). }
unfold YF,Ybh in*;now rewrite(f_equal(@globals 64 _)SF:globals y=globals x). }
assert(Post:forall h y r,reached main start(Yi(YuI op))h ->Yl h=Yl a ->evaluate(Yi(YuI op),h)=(r,y) ->Yaf r ->Q y).
{ intros h y r Visit Eq Eval Good.
split;[exact(Body h y r Visit Eq Eval Good)|].
destruct Live as(Ev&Cur& (w&W) &_).
pose proof(f_equal(@globals 64 _)Eq:globals h=globals a)as G.
assert(Code:code h=Yh)by(rewrite(f_equal(@code 64 _)Eq:code h=code a);exact(proj1 M)).
unfold YF in*.
assert(Keep:forall(key:mlstring)allow,List.forallb(entry_ok key allow)(functions guestAst)=true ->keeps_key key allow(Yi(YuI op))=true ->FLOOKUP(globals y)key=FLOOKUP(globals h)key).
{ intros key allow Table Ok;exact(Yar _ _ Table(Yi(YuI op),h)Code Ok r y Eval). }
split;[rewrite(Keep _ _(proj1 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Ev|].
split;[rewrite(Keep _ _(proj2 active_writer_table)ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact Cur|].
exists w;rewrite(Keep _ _ empty_key_call_graph ltac:(destruct Kind as[<-|[<-|[]]];reflexivity));cbn[snd];rewrite G;exact W. }
assert(Act:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Q z).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaZ;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YzH main start en z op _ _ ret(YUp op Kind) (YUo op Kind)(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YzG main start en z op _ _ exn(YUp op Kind) (YUo op Kind)(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(Pcl y z Fin(Post h y _ Visit Eq Eval eq_refl)).
}
destruct(YaL YI YA a)as(k&W).
destruct(Yha a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Pcl z(set_locals(locals a)z)eq_refl(Act z _ Run Logic.I))as(I&E&C&_);exact(conj I(conj E C)).
- destruct(Act z _ Run eq_refl)as(Qz&Ez&Cz&Bz).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhz caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YtI entry u ev rec err v Mz Bz Ez Fe Cz Low Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
assert(Qu:Q u).
{ split.
- intro Ru.
assert(Rz:QaI.Yao z bs pl rows n bo arr tx log builder msg fence first).
{ apply(Yi0 u z bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)Ru(eq_sym D) (eq_sym B)).
+intros key I;symmetry;apply Keys;exact I.
+intros p H0;symmetry;apply Words;lia. }
intros X RX;refine(Yi0 z u bs tx msg fence first X(Qz Rz X RX)D B Keys _).
intros p H0;apply Words;lia.
- destruct(YnS entry u ev rec err v[strlit "ev";strlit "cur_cont";strlit "evm_empty"]ltac:(vm_compute;reflexivity)Mz Bz Ez Cz Fe Gap Arg Exec)as(K&_).
split;[unfold YF;rewrite K by(cbn;auto);exact Ez|].
split;[rewrite K by(cbn;auto);exact Cz|].
destruct Bz as(w&W0);exists w;rewrite K by(cbn;auto);exact W0. }
destruct(Pcl u out End Qu)as(I&E&C&_);exact(conj I(conj E C)).
Qed.
End Qbh0.
Module Qbh1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qjp Qwc Qqz QbN6 QbTq QbTt QbTu QDN Qar QT Qa2 Qr8 Qap QaD Qet QdE QQ Qa6 Qab Qao Qac QN SiteTracker Qaz Qbv Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yh guestAst.
Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev")8)(Yi guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Theorem Ygoh {F}(head h:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->G h ->R h ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->forall x site args,lreach opcode h site x ->YN site(strlit "warm_storage_key")args ->G x/\R x.
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low All Gh Rh Ch x site args At Here.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Q:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\G u/\R u).
assert(MoveQ:forall u z,Yl z=Yl u ->Q u ->Q z).
{ intros u z Eq(E&Gu&Ru).
split;[rewrite(f_equal(@globals 64 _)Eq:globals z=globals u);exact E|].
exact(conj(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u z Eq Gu)
(YcN u z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Ru)). }
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
assert(Calls:YlF opcode h Q prefix_call).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(MoveQ(Yl u)u eq_refl Pre)as(E&Gu&Ru).
destruct(YIl h u z ev kb bs q f argv bdy ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)Visit Call Allowed En Run E(All q u Visit))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Visit))as Mu.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(YfyN head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u z
prior kbuf address lo items kb Mu Gu Ru KeyHead K88 Kpl Order PL Gap After O BA Low Gl D B)as(Gz&Rz&Kz&Cz).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(Yur ev ptr Fr Bad);lia.
- apply(MoveQ z(Yl z)eq_refl).
exact(conj(eq_trans(f_equal(fun gs=>FLOOKUP gs(strlit "ev"))Gl)E)(conj Gz Rz)). }
exact(proj2(MoveQ(Yl x)x eq_refl(YgJw h x Q site args(proj1 M)
(MoveQ h(Yl h)eq_refl(conj Ev(conj Gh Rh)))Calls At Here))).
Qed.
End Qbh1.
Module Qbh2.
Import Qb9H QlU Qcz QdD.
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
Import QbUF QGo Qjp QIx Qbgq Qhe Qbgu Qbgz QhH QbZ8 QB3 QbMh Qxl Qwc Q9Q Qbgv Qbgw Qbgp Qb6 Qqz Qbgy Qbh0 Qbh1 QbNb QbTq QbTr QbTt QbUE QbTu QbZN QbUa QDN QbNG Qyq Qbgb Qty QiA Qar QY QT Qag Quw QUe Qfa Qcc QRq Qvl QayV QayU Qan Qr8 QaJ Qap QaF Qwo Qh2 QaD QgB Qaww QaU QAK QdE QQ Qa6 Qab Qai Qaf Qc2 QJ QaV Qb8 QeI Qac Qah Qaa Q8D QN SiteTracker QG Qaz Qbv QdX Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Local Abbreviation original:=(Yi guestFn_get_storage_original).
Theorem Ygoi input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->Ycb h bs tx msg fence first target ->w2n pl+64<=w2n ws ->Ycf h ws bs ->Yks pl bs msg cache ->Yf9 h tx ->G h ->R h items ->YbZ h bs tx ->w2n tx+72<=w2n address ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->YZ7 h t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Ih Older Run Good Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(RM:=Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
refine(YgKT h t ev(fun u=>YZ7 h u bs pl rows n bo arr tx log builder msg fence first)r lower M Ev Fr _ _(fun _ _ RX=>RX)Run Good Time).
- intros x y Mx Op;exact(Ygoe h x y kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Op).
- intros site f args x p ls rt v z In At Here Pre En Body Bound.
cbn[YVT List.map List.In]in In.
assert(Split:prefix_call f=true \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDd At))Ev)as Ex.
destruct(YIl h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(Ygod h x z kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Gl Dom Byte _ Pre).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(Yur ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+destruct(Ygoh head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache x site args At Here)as(Gx&Rx).
destruct(proj2(YgoI head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&c&d&_& (fl&Car) &ML).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDd At))Ev)as Ex.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv7)as ->.
set(e:=set_locals ls(dec_clock x))in*.
intros _ X RX;specialize(Pre(RM x Gx)X RX).
exact(YgnQ head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v ltac:(lia)Mx Fr Ex(All site x At) (Yiv x e fl ev c d eq_refl Car)ML
Order PL Gap After O BA Low(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(YcN x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Body X(Ya4 x e bs tx msg fence first eq_refl X Pre)).
+destruct(YgoY input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound)as(Rx&Step).
intros _;exact(YeO h x z bs tx msg fence first(Pre Rx)Step).
+assert(Ix:YbZ x bs tx).
{ destruct(YMd h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgKU head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache YoR u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_&_&Iu).
apply(YdO end0 x bs tx Close).
exact(proj2(YgoX input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target YoR read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YAL pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_);lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
destruct(YgoL input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Position Pre Gh Rh At Here En Body Bound Ix)as(Rx&Step).
intros _;exact(YeO h x z bs tx msg fence first(Pre Rx)Step).
+pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
destruct(YSr h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)as(-> &Addr&KeyArg).
set(y:=set_locals ls(dec_clock x))in*.
destruct(Ygof input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Ih Run Time At Here)as((Gx&R0&Ix&_) &_).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Site.
pose proof(YcN x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl R0)as Ry.
pose proof(YDf y bs pl rows n bo arr tx prior log kbuf kb address builder msg fence first lo items ltac:(lia)Ry)as Wy.
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)as Gy.
pose proof(YdO x y bs tx eq_refl Ix)as Iy.
pose proof(YgoU input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy(Yca h y bs tx msg fence first target(YeO h x y bs tx msg fence first(Pre(RM x Gx)) (Ya4 x y bs tx msg fence first eq_refl))Position)Addr KeyArg Older Body Bound)as Post.
intro Rt;refine(YeO h x z bs tx msg fence first(Pre(RM x Gx))_).
exact(YeO x y z bs tx msg fence first(Ya4 x y bs tx msg fence first eq_refl) (Post Rt)).
Qed.
Definition Ygoj(s:state 64 HostMemory.HostMemory)ev bs tx msg fence first:Prop:=exists cm addr,Yj s ev 112=Word cm/\Yj s cm 32=Word addr/\
Ycb s bs tx msg fence first addr/\(cm=msg \/w2n ev+280<=w2n(cm+n2w 32)%w).
Theorem Ygok input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->YhG s ev rec ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->YdR s bs pl rows n bo arr tx log builder msg fence first ->Ygoj s ev bs tx msg fence first ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n tx+72<=w2n address ->Yf9 s tx ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->YZ7 s t bs pl rows n bo arr tx log builder msg fence first/\YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec).
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks K Layout Fetch Run.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YHj input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc2.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YFk;constructor]. }
destruct(YG2 start sys Qc2.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yef=Some(ValWord kb0)).
{ rewrite(proj2(Yal _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K in Key;injection Key as<-.
destruct Layout as(ws&cache&items&Work&PW&Placed&Location&Prefix&Sep&Rows).
pose proof Loc as(pm0&addr0&P0&C0&K0&L0).
destruct(YGL s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix(ex_intro _ pm0(ex_intro _ addr0(conj P0(conj C0(conj(or_intror K0)L0))))))as(cm&target&Ptr&Cell&Safe&Account).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof Top as Ceiling;change(w2n hp<=scratchStart)in Ceiling.
refine(Ygog 85(or_introl eq_refl)main sys s t ev rec bs pl rows n bo arr tx log builder msg fence first(proj1(proj1 Live))Path Fetch Ms Fr Gap(YcE s ev rec(proj1 Live))_ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yi guestFn_op_sstore)h)in Body.
change(evaluate(Yi guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yy _)Eq:Yy h=Yy s)as Data.
pose proof(Yol s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Ys2 s h ev rec Data Live)as Stack.
pose proof(YcK s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yef=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact K).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yi guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Body))as End;rewrite Eval in End.
destruct Loc as(pm&addr&Ep&Ec&Position&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
unfold Yj in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
pose proof(Ykk input ctxt s0 k sys _ h D Sys Body)as HeadNib.
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Prev.
assert(HereG:Ybr h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 Prev)(conj(proj1(proj2 Prev))(fun _ _=>eq_refl))). }
assert(Hm:Yf9 h tx)by(exact(proj2(Ygw s h tx msg Eq)Marks)).
pose proof(Ygoi input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target r D M Sys Body U P Sponge Nib HeadNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL GapK After O BA LowF(fun p u A=>Sk p u(Yac _ _ _ _ A))Safe Ptr Cell(YhU s h bs target Eq Account)Ch Sep(Yca s h bs tx msg fence first target(Ya4 s h bs tx msg fence first Eq)Position)PW(Yoi s h ws bs Eq Placed)Location Hm
HereG(YcN s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(pose proof(proj1 Order);lia)After Eq Rows)
(YdO s h bs tx Eq(proj2(proj2 Ix)))Older Eval Good End)as Carry.
intro Tables;exact(YeO s h y bs tx msg fence first(Ya4 s h bs tx msg fence first Eq) (Carry Tables)).
Qed.
End Qbh2.
Module Qbh3.
Import Qcz QdD.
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
Import Qjp Qhe QbZ8 QbMh Qwc Q9Q Qbgw Qbgp Qb6 Qqz Qbgy Qbh1 QbTq QbTr QbTt QbUE QbTu QDN QbNG Qbgb Qar QY QT Quw Qcc Qvl Qan Qr8 Qap Qh2 QaD QAK QdE QQ Qa6 Qab Qai Qao QJ Qb8 Qgl Qac Qaa QN SiteTracker QG Qaz Qbv QdX Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Local Abbreviation original:=(Yi guestFn_get_storage_original).
Theorem Ygol {FF}(head h:state 64 FF)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache site0 x0 args0:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped h ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G h ->R h items ->lreach opcode h site0 x0 ->YN site0(strlit "get_storage_original")args0 ->YZ7 h x0 bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh At0 Here0.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(RM:=Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
set(Inv:=fun u=>YZ7 h u bs pl rows n bo arr tx log builder msg fence first).
assert(Frame:forall x y,Yl y=Yl x ->Inv x ->Inv y).
{ intros x y Eq Pre Ty;exact(YeO h x y bs tx msg fence first(Pre(Ycm y x bs pl rows n bo arr tx log builder msg fence first(eq_sym Eq)Ty))
(Ya4 x y bs tx msg fence first Eq)). }
apply(Frame(Yl x0)x0 eq_refl).
refine(proj1(YgJy h x0 Inv site0 args0(proj1 M)
(Frame h(Yl h)eq_refl(fun _ _ RX=>RX))_ At0 Here0)).
intros site x f args p ls rt At Here Split En z v Body Pu.
apply(Frame z(Yl z)eq_refl).
pose proof(Frame(Yl x)x eq_refl Pu)as Pre.
unfold YZ1 in Split;apply orb_true_iff in Split as[Allowed|Warm].
+ {
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDd At))Ev)as Ex.
destruct(YIl h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(Ygod h x z kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Gl Dom Byte _ Pre).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(Yur ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+apply bool_decide_spec in Warm;subst f;destruct(Ygoh head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache x site args At Here)as(Gx&Rx).
destruct(proj2(YgoI head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&c&d&_& (fl&Car) &ML).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDd At))Ev)as Ex.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv7)as ->.
set(e:=set_locals ls(dec_clock x))in*.
intros _ X RX;specialize(Pre(RM x Gx)X RX).
exact(YgnQ head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v ltac:(lia)Mx Fr Ex(All site x At) (Yiv x e fl ev c d eq_refl Car)ML
Order PL Gap After O BA Low(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(YcN x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Body X(Ya4 x e bs tx msg fence first eq_refl X Pre)).
Qed.
Theorem Ygom input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->Ycb h bs tx msg fence first target ->G h ->R h ->lreach(Yi guestFn_op_sstore)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Ycb x bs tx msg fence first target.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Created Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YMd h x site args At Here)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
pose proof(Ygol head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache YoR u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Visit Called)as Pre.
destruct(YgoY input ctxt s0 k lower sys head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target YoR read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep Gh Rh Visit Called Enter Read Tz)as(Tu&Step).
exact(Yca h x bs tx msg fence first target(YeO h u x bs tx msg fence first(Pre Tu)
(YeO u z x bs tx msg fence first Step(Ya4 z x bs tx msg fence first Close)))Created).
Qed.
End Qbh3.
Module Qbh4.
Import Qcz QdD.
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
Import QaA QIx Qhe Qbgu QbZd QbTS QbTZ QbMh Qwc Qb6 Qbbg QZl Qqz QbTf QbTa QDN Qty QbTJ Qar Qcs QY QT QU QLu QMU QGl Qan Qr8 QZ Qco QaD Qax0 QQ QbS Qab Qai QJ QeI Qac Qb9 Qaa QajH QaI QN Qaq Qas QG QEg Qb90 QaQ Qae Qbq QlH QaW QeQ QdX Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import QbZe.
Local Abbreviation body:=(Yi guestFn_set_storage).
Theorem Ygon input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Ycb s bs tx msg fence first target ->YbZ s bs tx ->Yf9 s tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists en fin hp outer registry count,(YE0 s ->YE0 en) /\(Yb8 s en bs tx msg fence first/\Yfx s en tx msg) /\mapped en/\G en/\R en/\Ya en(strlit "addr")target/\
Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\
YFS en tx prior log kb address lo items hp outer registry count/\
evaluate(YqD,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Created Ix Marks Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map(Qaa.Yn _ _ _ _ _ _ Sys Path))as M.
destruct(YgJ4 s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yl y=Yl x ->R x ->R y).
{ intros x y;exact(YcN x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
pose proof(Ya4 s account bs tx msg fence first Entry)as Pre.
destruct(Ylf account bs tx msg fence first target(Yca s account bs tx msg fence first target Pre Created)
(YdO s account bs tx Entry Ix))as(Phase&Block).
destruct(YgoS input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Qaa.Yn _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables)
(MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead
Phase
Block Arg Read ltac:(lia))as(Ga&Ra).
assert(Save:Yb8 s after bs tx msg fence first).
{ apply(YeO s account after bs tx msg fence first(Ya4 s account bs tx msg fence first Entry)).
exact(YgaU input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D(Qaa.Yn _ _ _ _ _ _(Qaa.Yn _ _ _ _ _ _ Sys Path)At)U P Read ltac:(lia)ltac:(lia)target Phase
Block Arg(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))). }
assert(Rec:Yfx s after tx msg).
{ pose proof(YgaS input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D(Qaa.Yn _ _ _ _ _ _(Qaa.Yn _ _ _ _ _ _ Sys Path)At)U P Read ltac:(lia)ltac:(lia)target Phase Block Arg(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables)))as(_&Paid).
destruct(Paid(proj2(proj1(proj2(MoveG s account Entry Tables)))) (proj2(Ygw s account tx msg Entry)Marks))as(W&_&Links).
exact(YgG s account after tx msg(Ygw s account tx msg Entry)(conj W(fun _=>Links))). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot). }
destruct(YgJV head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret
Me(MoveG after en Frame Ga) (MoveR after en Frame Ra)B L Ad K Ox Tail)as(x&y&hp&outer&registry&count&W&Eq&Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[refine(conj _(YgG s after x tx msg Rec(Ygw after x tx msg E)));exact(YeO s after x bs tx msg fence first Save(Ya4 after x bs tx msg fence first E))|].
destruct Rest as(A&X&Y&Z&I&J&Q&T&F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.
Theorem Ygoo input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys(Yi guestFn_set_storage)y ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->YbZ y bs tx ->Ycb y bs tx msg fence first target ->Yf9 y tx ->Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->w2n tx+72<=w2n address ->evaluate(Yi guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->Ygg z/\Yfx y z tx msg.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Marks Addr Arg Older Body Bound.
destruct(Ygon input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v
D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Position Iy Marks Addr Arg Body Bound)as(en&fin&hp&outer&registry&count&_& (Save&Rec) &Me&Ge&We&A&K&T&Selected&Update&Frame).
destruct(YgVu en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo L hp outer registry count target v
Me We Selected Before ltac:(lia)After A K T(or_introl(Yca y en bs tx msg fence first target Save Position))Update)as(Hf&Post).
split;[apply(Yb28 fin z);[now rewrite(f_equal(@globals 64 _)Frame:globals z=globals fin)|exact Hf]|].
exact(YgG y en z tx msg Rec(YgG en fin z tx msg Post(Ygw fin z tx msg Frame))).
Qed.
End Qbh4.
Module Qbh5.
Import Qb9H QlU Qcz QdD.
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
Import QbUF QGo Qjp QIx Qbh3 Qbh2 Qbgx Qhe Qbh4 Qbgz QhH QbXZ QbZ8 QB3 QbMh Qxl Qwc Q9Q Qbgv Qbgw Qbgp Qb6 Qqz QbNb QbTq QbTr QbUE QbXa QbZN QbUa QDN QbNG Qyq Qty QiA Qar Qcs QY QT Qag QUe Qfa QRq QayV QayU Qan Qr8 QaJ Qap Qco Qwo QaD QgB Qaww QaU QdE QQ Qa6 Qab Qai Qaf Qc2 QJ QaV Qb8 QeI Qac Qah Qaa Q8D QN SiteTracker QG Qaz Qbv QdX Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Local Abbreviation original:=(Yi guestFn_get_storage_original).
Theorem Ygop input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->Ycb h bs tx msg fence first target ->w2n pl+64<=w2n ws ->Ycf h ws bs ->Yks pl bs msg cache ->Yf9 h tx ->G h ->R h items ->YbZ h bs tx ->w2n tx+72<=w2n address ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->Ygg t/\Yfx h t tx msg.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Ih Older Run Good Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(RM:=Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
assert(Range:forall y,G y ->Ygg y).
{ intros y Gy;pose proof(RM y Gy)as(hp&_&_&_&H&Al&Lim&BT&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Lim.
exists hp;split;[exact H|split;[change(2701132496<=w2n pl)in Sponge;unfold sourceBase;lia|auto]]. }
pose proof(proj2(YgoK h bs pl rows n bo arr tx log builder msg fence first ev kb a b ws cache M
Links Ev Fr Kb K88 Kpl Order PL All Cache(proj1(proj1(proj2 Gh))) (proj2(proj1(proj2 Gh)))))as(Warm&Prefix).
refine(YgKT h t ev(fun u=>Ygg u/\Yfx h u tx msg)r lower M Ev Fr _ _(conj(Range h Gh)(Ygw h h tx msg eq_refl))Run Good Time).
- intros x y Mx(Gl&Dom&Byte&W) (Hx&Cx).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Lim.
split;[apply(Yb28 x y);[now rewrite Gl|exact Hx]|].
exact(YgG h x y tx msg Cx(YgRU x y tx msg ltac:(lia)ltac:(lia)Hx Dom Byte
ltac:(now rewrite Gl)W)).
- intros site f args x p ls rt v z In At Here(Hx&Cx)En Body Bound.
cbn[YVT List.map List.In]in In.
assert(Split:(f=strlit "u256_to_be32" \/f=strlit "is_warm_storage_key") \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage")by(destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];auto 8).
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+destruct(Prefix x site f args p ls rt v z At Here Allowed En Body)as(Post&Gl).
split;[apply(Yb28 x z);[now rewrite Gl|exact Hx]|exact Post].
+split.
*destruct(proj2(YgoI head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&_);exact(Range z(proj1 Post)).
*exact(Warm x site args p ls rt v z At Here En Body).
+split.
*apply(Range z);exact(proj1(proj1(YgoX input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YAL pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_);lia)Loc)Gh Rh At Here En Body Bound))).
*exact(YgoZ input ctxt s0 k lower sys h x z bs pl rows n bo arr tx log builder msg fence first
ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL All
Safe Ptr Cell Key Cache ltac:(intros base len r0 l I;apply(Sep base len r0 l);tauto)
(proj1(proj1(proj2 Gh))) (proj2(proj1(proj2 Gh)))At Here En Body Bound).
+assert(Ix:YbZ x bs tx).
{ destruct(YMd h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgKU head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache YoR u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_&_&Iu).
apply(YdO end0 x bs tx Close).
exact(proj2(YgoX input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target YoR read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YAL pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_);lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
pose proof(Ygom input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Gh Rh At Here En Body Bound)as Created.
destruct(Ygoc input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Created Gh Rh At Here En Body Bound Ix Marks)as((A&B) &Iz&Cz).
exact(conj(Range z A)Cz).
+pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
destruct(YSr h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)as(-> &Addr&KeyArg).
set(y:=set_locals ls(dec_clock x))in*.
destruct(Ygof input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Ih Run Time At Here)as((Gx&R0&Ix&_) &Pre).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Site.
pose proof(YcN x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl R0)as Ry.
pose proof(YDf y bs pl rows n bo arr tx prior log kbuf kb address builder msg fence first lo items ltac:(lia)Ry)as Wy.
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)as Gy.
pose proof(YdO x y bs tx eq_refl Ix)as Iy.
pose proof(Ygoo input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy(Yca h y bs tx msg fence first target(YeO h x y bs tx msg fence first(Pre(RM x Gx)) (Ya4 x y bs tx msg fence first eq_refl))Position)
(proj2(Ygw x y tx msg eq_refl)(proj2 Cx Marks))Addr KeyArg Older Body Bound)as Post.
exact(conj(proj1 Post)(YgG h x z tx msg Cx(YgG x y z tx msg(Ygw x y tx msg eq_refl)(proj2 Post)))).
Qed.
Theorem Ygoq input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->YhG s ev rec ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->YdR s bs pl rows n bo arr tx log builder msg fence first ->Ygoj s ev bs tx msg fence first ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n tx+72<=w2n address ->Yf9 s tx ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->Yfx s t tx msg.
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks K Layout Fetch Run.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YHj input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc2.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YFk;constructor]. }
destruct(YG2 start sys Qc2.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yef=Some(ValWord kb0)).
{ rewrite(proj2(Yal _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K in Key;injection Key as<-.
destruct Layout as(ws&cache&items&Work&PW&Placed&Location&Prefix&Sep&Rows).
pose proof Loc as(pm0&addr0&P0&C0&K0&L0).
destruct(YGL s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix(ex_intro _ pm0(ex_intro _ addr0(conj P0(conj C0(conj(or_intror K0)L0))))))as(cm&target&Ptr&Cell&Safe&Account).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof Top as Ceiling;change(w2n hp<=scratchStart)in Ceiling.
refine(YgRW main sys s t ev rec tx msg(proj1(proj1 Live))Path Fetch Ms Fr Gap(YcE s ev rec(proj1 Live))ltac:(lia)ltac:(lia)_ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yi guestFn_op_sstore)h)in Body.
change(evaluate(Yi guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yy _)Eq:Yy h=Yy s)as Data.
pose proof(Yol s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Ys2 s h ev rec Data Live)as Stack.
pose proof(YcK s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yef=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact K).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yi guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Body))as End;rewrite Eval in End.
destruct Loc as(pm&addr&Ep&Ec&Position&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
unfold Yj in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
pose proof(Ykk input ctxt s0 k sys _ h D Sys Body)as HeadNib.
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Prev.
assert(HereG:Ybr h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 Prev)(conj(proj1(proj2 Prev))(fun _ _=>eq_refl))). }
assert(Hm:Yf9 h tx)by(exact(proj2(Ygw s h tx msg Eq)Marks)).
destruct(Ygop input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target r D M Sys Body U P Sponge Nib HeadNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL GapK After O BA LowF(fun p u A=>Sk p u(Yac _ _ _ _ A))Safe Ptr Cell(YhU s h bs target Eq Account)Ch Sep(Yca s h bs tx msg fence first target(Ya4 s h bs tx msg fence first Eq)Position)PW(Yoi s h ws bs Eq Placed)Location Hm
HereG(YcN s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(pose proof(proj1 Order);lia)After Eq Rows)
(YdO s h bs tx Eq(proj2(proj2 Ix)))Older Eval Good End)as(Range&Records).
exact(conj(YgG s h y tx msg(Ygw s h tx msg Eq)Records)Range).
Qed.
End Qbh5.
Module Qbh6.
Import Qcz QdD.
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
Import QbH Qhe Qbgu QbZd QbMh QbTI Qwc Qb6 Qbbf QZl Qqz QbTa QbNK QDN QbTJ Qar QT Qa2 QU QRg Qan Qr8 Qap QFy Qdk QaD QQ QbS Qab Qai Qg2 Qce QJ QeI Qac QnS QJe Qaa QaI QN QG Qawr QdX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import list.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation query:=(Yi guestFn_get_account_optional).
Local Example query_keys:List.forallb(fun k=>bool_decide(k=strlit "scratch_ptr") ||call_global_check k(enabled(YFr k))query)frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example query_scratch:arena_check Yde6 query=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ygor input ctxt s0 k en result target rv lower bs pl rows n bo arr tx log builder msg fence first ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start query en ->Yao en bs pl rows n bo arr tx log builder msg fence first ->Ye6 en tx 8 20 target ->Ya en(strlit "addr")target ->YH ev ->Ya5 en ev rec ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(query,en)=(Some(panSem.Return rv),result) ->lower<=clock result ->Ya5 result ev rec.
Proof.
intros D start Map At R Phase Key Fr Live U P Run Time.
pose proof(path_mapped _ _ _ _ Map At)as M.
pose proof Live as(_&_&_&base&h&cap&fp&sp&_&_&_&_&_&_&_&Ptr&_&_&_&Bound).
refine(Yfyq en result ev rec(w2n ev)Fr(N.le_refl _)_ _ Live).
- intros k0 In;pose proof(proj1(List.forallb_forall _ _)query_keys k0 In)as G.
apply orb_true_iff in G as[G|G].
+apply bool_decide_spec in G;subst k0;rewrite Ptr.
pose proof(YoE Yqn(@YsC(YlP sp)_) (@YCP(YlP sp)(YUm sp)_)Yde5 Yde3(@Yde4 HostMemory.HostMemory sp))as Env.
exact(YpQ _(YUm sp)_ Env _ query_scratch en result _ M Ptr Run Logic.I).
+exact(YbI k0 _(@YmU _ k0)_ G en result _(proj1 M)Run).
- intros a A;exact(YgaR input ctxt s0 k en result target rv a sp lower bs pl rows n bo arr tx log builder msg fence first
D At R Phase Key Ptr ltac:(lia) (N.le_trans _ _ _(proj1 Fr)A)U P Run Time).
Qed.
Local Abbreviation body:=(Yi guestFn_set_storage).
Theorem Ygos input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Ycb s bs tx msg fence first target ->YbZ s bs tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists en fin,(YE0 s ->YE0 en) /\(forall ev rec,YH ev ->Ya5 s ev rec ->Ya5 en ev rec) /\(forall sp watch,YlP sp(globals s) ->w2n sp<=w2n watch ->scratchStart<=w2n watch ->memory en watch=memory s watch) /\
Ycb en bs tx msg fence first target/\mapped en/\G en/\R en/\Ya en(strlit "addr")target/\
Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\
evaluate(YeKt,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Created Ix Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map(Qaa.Yn _ _ _ _ _ _ Sys Path))as M.
destruct(YgJ4 s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yl y=Yl x ->R x ->R y).
{ intros x y;exact(YcN x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
pose proof(Ya4 s account bs tx msg fence first Entry)as Pre.
destruct(Ylf account bs tx msg fence first target(Yca s account bs tx msg fence first target Pre Created)
(YdO s account bs tx Entry Ix))as(Phase&Block).
destruct(YgoS input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Qaa.Yn _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables)
(MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead
Phase
Block Arg Read ltac:(lia))as(Ga&Ra).
assert(Save:Yb8 s after bs tx msg fence first).
{ apply(YeO s account after bs tx msg fence first(Ya4 s account bs tx msg fence first Entry)).
exact(YgaU input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D(Qaa.Yn _ _ _ _ _ _(Qaa.Yn _ _ _ _ _ _ Sys Path)At)U P Read ltac:(lia)ltac:(lia)target Phase
Block Arg(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))). }
exists en,fin;split;[exact Width|split].
{ intros ev rec Fr Live.
apply(Yqw after en ev rec Frame).
exact(Ygor input ctxt s0 k account after target v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev rec
D Map(Qaa.Yn _ _ _ _ _ _(Qaa.Yn _ _ _ _ _ _ Sys Path)At)
(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))Phase Arg Fr(Yqw s account ev rec Entry Live)U P Read ltac:(lia)). }
split.
{ intros sp watch Ptr Below High.
rewrite(f_equal(@memory 64 _)Frame:memory en=memory after),<-(f_equal(@memory 64 _)Entry:memory account=memory s).
exact(YgaR input ctxt s0 k account after target v watch sp lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D(Qaa.Yn _ _ _ _ _ _(Qaa.Yn _ _ _ _ _ _ Sys Path)At)
(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))Phase Arg
ltac:(rewrite(f_equal(@globals 64 _)Entry:globals account=globals s);exact Ptr)Below High U P Read ltac:(lia)). }
split;[exact(Yca s en bs tx msg fence first target(YeO s after en bs tx msg fence first Save(Ya4 after en bs tx msg fence first Frame))Created)|].
refine(conj _(conj(MoveG after en Frame Ga)(conj(MoveR after en Frame Ra)
(conj Ad(conj K(conj _(conj Tail Exit))))))).
- pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))].
- destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot).
Qed.
Theorem Ygot input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret ev rec sp watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Ycb s bs tx msg fence first target ->YbZ s bs tx ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YE0 s ->YH ev ->Ya5 s ev rec ->YlP sp(globals s) ->w2n sp<=w2n watch ->scratchStart<=w2n watch ->Ya5 t ev rec/\memory t watch=memory s watch.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Created Ix Addr Key Run Time Four Fr Live Sx Below High.
destruct(Ygos input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret
D Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Created Ix Addr Key Run Time)as(mid&lastWrite&WidthQuery&KeepQuery&KeepWord&Km&Mm&Gm&Rm&Target&KeyM&Outer&Tail&Exit).
destruct(YgJV head mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret
Mm Gm Rm B L Target KeyM Outer Tail)as(en&fin&hp&outer&registry&count&WidthLookup&Frame&Me&Ge&Re&A&K&T&Selected&Update&Finish).
destruct(YgVt en fin bs pl rows n bo arr tx log buf msg fence first prior kb address lo items hp outer registry count target ret ev rec Me Re Selected L(Yca mid en bs tx msg fence first target(Ya4 mid en bs tx msg fence first Frame)Km)A K T(WidthLookup(WidthQuery Four))Fr(Yqw mid en ev rec Frame(KeepQuery ev rec Fr Live))Update)as(St&Words).
split;[exact(Yqw fin t ev rec(eq_trans Exit Finish)St)|].
rewrite(f_equal(@memory 64 _) (eq_trans Exit Finish):memory t=memory fin), (Words watch High).
rewrite(f_equal(@memory 64 _)Frame:memory en=memory mid).
exact(KeepWord sp watch Sx Below High).
Qed.
End Qbh6.
Module Qbh7.
Import QlU Qb9H Qcz QdD.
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
Import QbUF QbNC QGo Qjp QIx QbMi Qbh3 Qhe Qbh6 Qbgz QhH QbZk QbZ8 QB3 QbMh Qxl QbTI Qwc Q9Q Qbgo Qbgv Qbgp Qbgk Qb6 Qqz QbNb QbTq QbTr QbZ0 QbZN QbUa QbTy QbNK QbZi QDN QbNG QbNJ QbN0 QbEk QbNI QbEl QbNO Qty QbEj QbTJ QiA Qar QY QT Qag QBQ QU Qbc QUe Qd2 QdI FirstDirectRows QRq Qvl QayV QayU Qan Qr8 QaJ Qap QaF Qwo Qh2 QaD Qaww Qsi QdE QQ Qa6 Qab Qai Qce Qaf Qc2 Qao QJ QaV Qb8 QeI Qac Qah QJe Qaa Q8D QN SiteTracker QG Qaz Qbv QFs QdX Qay Qamr Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Theorem Ygou {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbG c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Ygz c bs addr ->G c ->R c ->evaluate(Yfz,c)=(Some(panSem.Return v),t) ->exists mid last,lreach Yfz c YBs mid/\
evaluate(YBs,mid)=(Some(panSem.Return v),last) /\Yl t=Yl last/\
((forall sp,YlP sp(globals c) ->YlP sp(globals mid)) /\
(forall a,scratchStart<=w2n a ->memory mid a=memory c a)) /\
Ya mid(strlit "addr")addr/\Ygz mid bs addr/\YbG mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\G mid/\R mid.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run.
pose proof(proj1 M)as C.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[Yfz Yi guestFn_get_storage body]in Run.
destruct(YwB Yfz c c t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _ C En YDa)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YED c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(Yjw c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
-
pose proof(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof Rc0 as(hp&_&_&_&_&_&Lim&_&TF&FM&MF&FH&_).
assert(Bound:w2n(YE bs)+52<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;destruct Order;lia).
pose proof(lrs _ _ _ _ _ _ L(l_seql _ _ _))as Site.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Site))as Mx.
destruct(YbE _ _ x1 mid None Mark Logic.I)as(vs&b2&ls2&rt2&rv&y&A&D&E&_& ->).
lazymatch type of Mark with evaluate(panLang.Call _ _ ?xs,_)=_=>assert(Enter:QJ.entry_call x1(strlit "htab_set")xs b2 ls2 rt2)end.
{ exists vs;exact(conj A(conj D(Y2U _ _ _ _ _ Mark))). }
pose proof(YeXw c x1 _ _ _ b2 ls2 rt2 bs pl rows n bo arr tx log builder msg fence first _ _
M Rc0 Sk Order(N.le_refl _) (N.le_refl _)Site(conj eq_refl eq_refl)(or_introl eq_refl)Enter)as Ready.
split.
+intros sp Ptr;unfold YlP,scratch_key.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)Enter Qvl.YeZ0)as ->.
change(FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp)).
rewrite(eq_trans(YWB(set_locals ls2(dec_clock x1))y _(proj1 Mx)E(strlit "scratch_ptr")ltac:(cbn;tauto))
(f_equal(fun gs=>FLOOKUP gs(strlit "scratch_ptr"))G1));exact Ptr.
+intros a High;exact(eq_trans(YfaV x1 y _ b2 ls2 rt2 rv _ _ Mx Enter Ready E a High)
(U1 a(or_intror(N.le_trans _ _ _ Bound High)))).
- split.
+destruct(YbE _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
+split.
{ pose proof(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(YhM c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YHe c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(YgnZ c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(YhU c c1 bs addr eq_refl Key))as Kz.
exact(Ygnb x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs)
(YhM z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)
(YhU z1 x1 bs addr eq_refl Kz) (YQ _ _ _ _ Run1 M) (YaS _ _ _)Mark). }
assert(Mx:mapped x1)by exact(YQ _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(YX0 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
split.
*pose proof(Y2T c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcK c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
exact(Yfyo head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx(YcK z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaS _ _ _)Mark).
*refine(Yfym head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx _(YaS _ _ _)Mark).
apply(YcN z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YDw c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1(YcN c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
Qed.
Theorem Ygov input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yfz c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yz ->YH ev ->Ya5 c ev rec ->let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbG c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Ygz c bs addr ->G c ->R c ->evaluate(Yfz,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Ya5 t ev rec.
Proof.
intros D start main Map Base Sys At U P Work Bs Limit Fr Stack builder G R Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys At))as M.
destruct(Ygnz head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb
M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run)as(mid&last&L&End&Close&StackMid&A&Km&Cm&Gm&Rm).
apply(Yqw last t ev rec Close).
pose proof(StackMid ev rec Fr Stack)as Live.
pose proof(Yac _ _ _ _ L)as Visit.
destruct(Yfzl Yfz c mid last addr v Visit(proj1(path_mapped _ _ _ _ M Visit))A End)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(Yqw mid last ev rec Frame Live).
- apply(Yqw done_ last ev rec Exit).
pose proof(YaO _ _ _ _ AtWitness)as Bound;rewrite Run,Read in Bound;cbn[snd]in Bound.
exact(YgoE input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first
addr value v ws cache kb ev rec D Map Base Sys(Yn _ _ _ _ _ _ At AtWitness)U P Work Bs Limit Fr(Yqw mid mark ev rec Entry Live)(path_mapped _ _ _ _ M AtMark)
(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mark(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid mark Entry Gm))
(YcK mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(YhU mid mark bs addr Entry Km)K Write Next Read ltac:(lia)).
Qed.
Theorem Ygow input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb sp watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yfz c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yba start ws ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs<=w2n Yz ->YlP sp(globals c) ->scratchStart<=w2n watch ->w2n sp<=w2n watch ->let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbG c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Ygz c bs addr ->G c ->R c ->evaluate(Yfz,c)=(Some(panSem.Return v),t) ->lower<=clock t ->memory t watch=memory c watch.
Proof.
intros D start main Map Base Sys At U P Work Bs Limit Ptr High Below builder G R Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys At))as M.
destruct(Ygou head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb
M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run)as(mid&last&L&End&Close& (Sp&Mem) &A&Km&Cm&Gm&Rm).
rewrite(f_equal(@memory 64 _)Close:memory t=memory last),<-(Mem watch High).
pose proof(Yac _ _ _ _ L)as Visit.
destruct(Yfzl Yfz c mid last addr v Visit(proj1(path_mapped _ _ _ _ M Visit))A End)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- now rewrite(f_equal(@memory 64 _)Frame:memory last=memory mid).
- rewrite(f_equal(@memory 64 _)Exit:memory last=memory done_),<-(f_equal(@memory 64 _)Entry:memory mark=memory mid).
pose proof(YaO _ _ _ _ AtWitness)as Bound;rewrite Run,Read in Bound;cbn[snd]in Bound.
exact(YgoG input ctxt s0 k lower sys mark marked before done_ bs pl rows n bo arr tx log builder msg fence first
addr value v ws cache kb sp watch D Map Base Sys(Yn _ _ _ _ _ _ At AtWitness)U P Work Bs Limit
ltac:(rewrite(f_equal(@globals 64 _)Entry:globals mark=globals mid);exact(Sp sp Ptr))High Below(path_mapped _ _ _ _ M AtMark)
(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head mark(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop mid mark Entry Gm))
(YcK mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(YhU mid mark bs addr Entry Km)K Write Next Read ltac:(lia)).
Qed.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Local Abbreviation original:=(Yi guestFn_get_storage_original).
Theorem Ygox input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Ygz h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->w2n pl+64<=w2n ws ->Ycf h ws bs ->Yks pl bs msg cache ->Ycb h bs tx msg fence first target ->G h ->R h ->lreach(Yi guestFn_op_sstore)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->YbZ x bs tx ->base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YlP sp(globals x) ->scratchStart<=w2n watch ->w2n sp<=w2n watch ->Ya5 x ev rec ->Ya5 t ev rec/\memory t watch=memory x watch.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time Ix Base Bs HighPtr High Below Live.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
pose proof(Ygom input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position Gh Rh At Here En Run Time)as Kx.
destruct(YMd h x site args At Here)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(YgoX input ctxt s0 k lower sys head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target YoR read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YAL pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_);lia)Loc)Gh Rh Visit Called Enter Read Tz)as((Gz&Rz) &_).
destruct(YgoJ head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b YoR read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab&Gu&Ru&Cu&Keys&_).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(YVS h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
destruct(YMc u target read_args op ol ort(Yc2 _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> &Addr).
set(e:=set_locals ol(dec_clock u))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(Yhe h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(YgoD input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr Order PL Gap After O BA Low(YhU u e bs target eq_refl(Keys target Key))
(YcK u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(YcN u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Pz&next&Cz&GapZ&LocZ&_).
pose proof Rz as(_& (_&_&_&_&_&RMz&_) &_).
destruct(proj2(Ylf x bs tx msg fence first target Kx Ix))as(hq&item&Pq&Sq&Rq&Wq&Q).
assert(Kz:Ygz z bs target).
{ apply(YhU x z bs target(eq_sym Close)).
exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q))))). }
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YgJz x target args p ls rt(Yc2 _ _ _ _(proj1 M)At)Tx Here En)as(-> &Ax).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
split.
- exact(Ygov input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb ev rec D Map Base Sys(Yn _ _ _ _ _ _ Hit Body)U P Work Bs ltac:(lia)Fr(Yh7 x c ev rec eq_refl Live)Ax(All _ _ At)Order PL Gap After O BA Low(YcK z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)
(YhU z c bs target Close Kz)
(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(YcN z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time).
- exact(Ygow input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb sp watch D Map Base Sys(Yn _ _ _ _ _ _ Hit Body)U P Work Bs ltac:(lia)HighPtr High Below Ax(All _ _ At)Order PL Gap After O BA Low(YcK z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)
(YhU z c bs target Close Kz)
(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(YcN z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time).
Qed.
Theorem Ygoy input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec a b kb cm target items ws cache watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yf9 s tx ->YbZ s bs tx ->YH ev ->w2n rec+104<=w2n ev ->YhG s ev rec ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->Yrg ev cm kb ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->Ycb s bs tx msg fence first target ->Yba start ws ->w2n pl+64<=w2n ws ->Ycf s ws bs ->Yks pl bs msg cache ->YbG s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->YKB ev watch ->scratchStart<=w2n watch ->w2n rec<=w2n watch ->YeF ev rec watch ->YF t ev/\memory t watch=memory s watch.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib Kpl PL KeyGap After O BA LowFloor Marks Reads Fr Gap Live R K0 Safe Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run Off High Level Hand.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&Hp&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YHj input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc2.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YFk;constructor]. }
destruct(YG2 start sys Qc2.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yef=Some(ValWord kb0)).
{ rewrite(proj2(Yal _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as<-.
rename K0 into Key.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
refine(YgW4 main sys s t ev rec watch Path Fetch Ms Fr Gap Hand _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yi guestFn_op_sstore)h)in Body.
change(evaluate(Yi guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yy _)Eq:Yy h=Yy s)as Data.
pose proof(Yol s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Ys2 s h ev rec Data Live)as Stack.
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as OrigGh.
assert(Gh:Ybr h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 OrigGh)(conj(proj1(proj2 OrigGh))(fun _ _=>eq_refl))). }
pose proof(Ykk input ctxt s0 k sys _ h D Sys Body)as HandlerNib.
pose proof(YcN s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcK s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yef=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yi guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yj in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
pose proof(Yca s h bs tx msg fence first target(Ya4 s h bs tx msg fence first Eq)Position)as Created.
destruct(proj2(Ylf h bs tx msg fence first target Created(YdO s h bs tx Eq Reads)))as(hq&item&Pq&Sq&Rq&Wq&Q).
assert(BlockKey:Ygz h bs target)by(exists hq,item;exact(conj Pq(conj Sq(conj Rq(conj Wq(or_intror Q)))))).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Top;lia).
assert(RoomSk:w2n(YE bs)+52<=scratchStart)by(change(w2n Yz)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base&cap&sp&_&_&Sp&LeSp&_).
assert(BelowSp:w2n sp<=w2n watch)by lia.
refine(YgW2 h y ev rec r lower kb bs watch sp Sp Off High Mh Fr Kh Fit RoomSk(fun q u L=>Sk q u(Yac _ _ _ _ L))_(proj1(proj1 Stack))Eval Good End).
intros site f args x p ls rt v z[<-|[<-|[<-|[<-|[]]]]]At Here Px Sx En Call Bound.
- destruct(proj2(YgoI h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch)x site args p ls rt v z At Here En Call)as(_&_&c&d&Tables).
split;[exact(Yfyr x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))Fr Px Tables(Sk _ _(Yac _ _ _ _ At))Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv7)as ->.
destruct Tables as(Rx&_&Links).
pose proof(YhM x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(YfaX(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v
Mx Rx' (proj1 Px)Fr Links(Sk _ _(Yac _ _ _ _ At))Order Call watch High).
- destruct(YgoJ h h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Gh Rh Ch At Here)as(_&Gx&_&Cx&Keys&Shape).
subst site.
pose proof(YVS h x ev cm target kb Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At)as T.
destruct(YMc x target args p ls rt(Yc2 _ _ _ _(proj1 Mh)At)T Here En)as(-> &Addr).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in*.
split.
+exact(YgoF input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec
D M Base Sys(Yn _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)Fr(Yqw x c ev rec eq_refl Px)
(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c(Yco h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(YhU x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
+exact(YgoH input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch
D M Base Sys(Yn _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)Sx High BelowSp(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h c(Yco h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)
(YhU x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
-
assert(Ix:YbZ x bs tx).
{ destruct(YMd h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgKU h h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache YoR u read_args Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yac _ _ _ _ L))Ch Gh Rh(YdO s h bs tx Eq Reads)Visit Called)as(_&_&Iu).
apply(YdO end0 x bs tx Close).
exact(proj2(YgoX input ctxt s0 k lower sys h h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target YoR read_args op ol ort value
D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep HandlerNib Kh(YAL pl bs msg cache ltac:(lia)ltac:(lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
exact(Ygox input ctxt s0 k lower sys h h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v sp watch rec D M Sys Body U P Sponge Nib HandlerNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep PW(Yoi s h ws bs Eq Placed)Loc Created Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp Px).
-
destruct(Ygof input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib HandlerNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia)
(fun q u L=>Sk q u(Yac _ _ _ _ L))Safe Ptr Cell BlockKey Ch Sep
Created PW(Yoi s h ws bs Eq Placed)Loc(proj2(Ygw s h tx msg Eq)Marks)Gh Rh(YdO s h bs tx Eq Reads)Eval End At Here)as((Gx&Rx&Ix&_) &Pre).
destruct(YSr h x ev cm target kb site args p ls rt Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Safe Ptr Cell At Here En)as(-> &Addr&KeyArg).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Yco h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(YcN x c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After eq_refl Rx)as Rc.
pose proof(Yca h c bs tx msg fence first target(YeO h x c bs tx msg fence first(Pre(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h x Gx))
(Ya4 x c bs tx msg fence first eq_refl))Created)as Kc.
exact(Ygot input ctxt s0 k lower sys h c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v ev rec sp watch
D M Sys(Yn _ _ _ _ _ _ Body Visit)U P Gc(YDf c bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Rc)PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib HandlerNib Kc(YdO x c bs tx eq_refl Ix)Addr KeyArg Call Bound(YgJ3 x args ls rt(Yc2 _ _ _ _(proj1 Mh)At)En)Fr(Yqw x c ev rec eq_refl Px)Sx BelowSp High).
Qed.
End Qbh7.
Module Qbh8.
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
Import QaA QbTS QbTZ Qbgr QbZT QbTf QbTe QbTa QY QU QBg QLu QMU Qr8 QaD Qax0 QQ Qb9 QaI QaR QN Qaq Qas QEg QaQ Qae Qbq QaW Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Lemma decided_refl(a:word 64):bool_decide(a=a)=true. Proof. apply bool_decide_spec;reflexivity. Qed.
 
Theorem Ygoz {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X:Y7 s bs tx msg fence first X ->Yao t bs pl rows n bo arr tx log builder msg fence first ->mapped s ->Ybw s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->YFS s tx floor log kb address lo items hp outer registry count ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YJ<=w2n tx ->w2n tx+72<=w2n address ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(w2n target<=w2n log \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)) ->evaluate(YqD,s)=(Some(panSem.Return ret),t) ->Y7 t bs tx msg fence first X.
Proof.
intros RX RMt M(prior& (rn&_&_&_&_& (top&old&fresh&warm&Lay) &Owners&Ext&_) &_)
(Count&_&Id&Live&Targets&Ptr&Keys&Inner&_&Cover&Choice)BLog Low After Before Addr K Table Query Run.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Lay as(P&_).
unfold Yo in H,P;rewrite H in P;injection P as<-.
destruct(Ext hp old fresh warm Lay)as(_&Ne).
assert(NoneExt:Yum s bs pl rows n bo arr tx log builder msg fence first[]).
{ intros h os fs ws L;destruct L as(_&_&_&_&_&_&_&_&_&_&_&_&_&Group&_);split;[exact Group|intros r0 m H0;contradiction]. }
destruct(YgoN s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm[]X Lay NoneExt RX(fun q H=>False_rect _ H))as(Gr&Bounds).
set(owns:=fun b len=>YS bs pl rows n bo arr tx log builder fence first b len \/X b len).
set(active:=(old++fresh)++warm)in*.
assert(Log:owns log YJ)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct Choice as[Miss|(r&I&W&Pair)].
- destruct(YeZQ s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
set(rest:=YSM outer active).
assert(Group:Yc1 s hp owns(outer::rest)).
{ apply(YwW s hp owns active);[|exact Gr].
intros q[<-|I0];[exact InO|exact(proj1(proj1(YrU _ _ _)I0))]. }
assert(Diff:forall q,List.In q rest ->Yx outer<>Yx q)by(intros q I0;exact(not_eq_sym(proj2(proj1(YrU _ _ _)I0)))).
pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_&_&_&Tx&_&G&ND&_).
assert(Width:Yau outer=20).
{ destruct(Ybn _ _ _ _(Build_record_table 32 20 24 8)Tx ltac:(cbn[tx_rows List.In];tauto))as(pre&q&post&E&Bind&Size&_).
assert(Iq:List.In q active)by(apply in_or_app;left;apply in_or_app;right;rewrite E;apply in_elt).
assert(Same:Yx outer=Yx q)by(pose proof(proj2 Slot)as So;pose proof(proj2 Bind)as Sq;change(Yj s tx 32=Word(Yx q))in Sq;congruence).
rewrite(Ya8 s hp hp outer q(proj1 Ro)(proj1(proj1 G q Iq))Same);exact Size. }
assert(Post:exists stop row,Yo t stop/\ w2n hp<=w2n stop/\
Yx row=Yx outer/\Yc1 t stop owns(row::rest) /\
(forall b len a,owns b len ->YV b len log YJ ->YB b len a ->memory t a=memory s a)).
{ destruct Query as[Early|[High End]].
- destruct(YgJU s t hp log outer target kb ret owns rest
M H Base Al Fit J Cap Ro(YgJa s tx hp log kb outer registry target Live Early)Table Addr Group Diff Bounds Log K Miss Run)as(stop&row&src&Pt&_&Grow&Id&_&New&_&_&Gt&Unique&Keep&_).
exists stop,row;refine(conj Pt(conj _(conj Id(conj _ Keep))));[lia|].
exact(YwW t stop owns(src::row::rest)(row::rest)(fun _ Iq=>or_intror Iq)Gt).
- destruct(YgVd s t hp log outer target kb ret owns rest
M H Base Al Fit J Cap Ro High ltac:(lia)Table Addr Group Diff Bounds Log K Miss Run)as(stop&row&src&Pt&_&Grow&Id&_&New&_&_&Gt&Unique&Keep&_).
exists stop,row;refine(conj Pt(conj _(conj Id(conj _ Keep))));[lia|].
exact(YwW t stop owns(src::row::rest)(row::rest)(fun _ Iq=>or_intror Iq)Gt). }
destruct Post as(stop&row&Pt&Grow&Id&Gt&Keep).
refine(proj1(proj2(YgoM s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm stop[] (row::rest)X Lay BLog After Pt _ RMt(fun b len a Part=>Keep b len a(or_introl Part))Gt _ _))).
+intros b len U;destruct(Bounds b len(or_intror U));lia.
+intros q Iq;destruct(bool_decide(Yx q=Yx outer))eqn:E.
*apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
*exists q;split;[right;apply YrU;split;[exact Iq|intro Eq;rewrite Eq,decided_refl in E;discriminate]|reflexivity].
+intros r0 m H0;contradiction.
- destruct(Each r I)as(Tr&Earlier&_).
destruct(Cover(Yx r)(ex_intro _ r(conj I(conj eq_refl W))))as(q&Iq&Eq).
destruct(Ext hp old fresh warm Lay)as(G0&_).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(Ya8 s hp hp q r(proj1(proj1 G0 q Iq'))(proj1 Tr)Eq)as ->.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Group:Yc1 s hp base(r::active)).
{ apply(YwW s hp base(items++active));[|exact G0].
intros q[<-|I0];[exact Iq'|apply List.in_or_app;right;exact I0]. }
pose proof(YeLF s hp kb r Al Tr Earlier)as Q.
assert(Jbase:base log YJ)by(left;left;right;right;right;left;right;split;reflexivity).
destruct(YgJG s t hp log r kb ret base active M H Fit J Cap Tr Q Pair K Group(fun q Im=>Ne r q Iq Im)
(fun b len B=>Bounds b len(or_introl B))Jbase Run)as(stop&row&Pt&_&Grow&Id&_&_&Gt&Keep&_).
refine(proj1(proj2(YgoM s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm stop[]active
X Lay BLog After Pt _ RMt Keep _ _ _))).
+intros b len U;destruct(Bounds b len(or_intror U));lia.
+split;[|intros m q Im Iq0;exact(proj2 Gr m q Im Iq0)].
intros m Im;exact(conj(proj1(proj1 Gt m(or_intror Im)))(proj2(proj1 Gr m Im))).
+intros m Im;exists m;auto.
+intros r0 m H0;contradiction.
Qed.
End Qbh8.
Module Qbh9.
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
Import QaA QbTS QbTY QbTZ Qbgr QbTf QbTe QbTa QU QBg QLu QMU Qr8 QZ QaD Qax0 QkZ QQ Qb9 Qawu Qbh QaI QaR QN Qas QEg Qazw Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Lemma decided_refl(a:word 64):bool_decide(a=a)=true. Proof. apply bool_decide_spec;reflexivity. Qed.
Theorem Ygp0 {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kb address builder msg fence first lo items hp outer registry count target ret X:Y7 s bs tx msg fence first X ->(forall q,List.In q items ->Yaw X q) ->Yao t bs pl rows n bo arr tx log builder msg fence first ->mapped s ->Ybw s bs pl rows n bo arr tx floor log kb address builder msg fence first lo items ->YFS s tx floor log kb address lo items hp outer registry count ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YJ<=w2n tx ->w2n tx+72<=w2n address ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(eval s YDH=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YMg s hp outer target) ->evaluate(YqD,s)=(Some(panSem.Return ret),t) ->exists next,(Yum t bs pl rows n bo arr tx log builder msg fence first next/\Y7 t bs tx msg fence first X/\(forall q,List.In q next ->Yaw X q)) /\
(forall r,List.In r items ->exists q,List.In q next/\Yx q=Yx r) /\
(forall last,FLOOKUP(globals t)journal_key=Some(ValWord last) ->w2n last=w2n count+2 ->exists q,List.In q next/\Yx q=hp).
Proof.
intros RX Away RMt M(prior& (rn&_&_&_&_& (top&old&fresh&warm&Lay) &Owners&Ext&_) &_)
(Count&_&Id&Live&Targets&Ptr&Keys&Inner&_&Cover&Choice)BLog Low After Before Addr K Table Query Run.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Lay as(P&_).
unfold Yo in H,P;rewrite H in P;injection P as<-.
destruct(Ext hp old fresh warm Lay)as(_&Ne).
destruct(YgoN s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm items X Lay Ext RX Away)as(Gr&Bounds).
set(owns:=fun b len=>YS bs pl rows n bo arr tx log builder fence first b len \/X b len).
set(active:=(old++fresh)++warm)in*.
assert(Log:owns log YJ)by(left;left;left;right;right;right;left;right;split;reflexivity).
destruct Choice as[Miss|(r&I&W&Pair)].
- destruct(YeZQ s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
assert(Q:YMg s hp outer target).
{ destruct(Query Miss)as[Early|Q];[exact(YgJa s tx hp log kb outer registry target Live Early)|exact Q]. }
set(rest:=YSM outer active).
assert(Group:Yc1 s hp owns(outer::(items++rest))).
{ apply(YwW s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(YrU _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yx outer<>Yx q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(YrU _ _ _)I0)))]. }
destruct(YgJU s t hp log outer target kb ret owns(items++rest)M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log K Miss Run)as(stop&row&src&Pt&_&Grow&Id&_&New&_&_&Gt&Unique&Keep&_).
exists(src::items);split;[|split;[intros q Iq;exists q;auto using List.in_cons|intros;exists src;split;[left;reflexivity|exact New]]].
refine(YgoM s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm stop(src::items)(row::rest)X Lay BLog After Pt _ RMt(fun b len a Part=>Keep b len a(or_introl Part))_ _ _).
+intros b len U;destruct(Bounds b len(or_intror U));lia.
+apply(YwW t stop owns(src::row::(items++rest)));[|exact Gt].
intros q[<-|Iq];[left;reflexivity|right];apply List.in_app_or in Iq as[Iq|[<-|Iq]];[right;apply List.in_or_app;left;exact Iq|left;reflexivity|right;apply List.in_or_app;right;exact Iq].
+intros q Iq;destruct(bool_decide(Yx q=Yx outer))eqn:E.
*apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
*exists q;split;[right;apply YrU;split;[exact Iq|intro Eq;rewrite Eq,decided_refl in E;discriminate]|reflexivity].
+intros q m[<-|Iq]Im;[|exact(Ne q m Iq Im)].
destruct(proj1(proj1 Gr m(List.in_or_app _ _ _(or_intror Im))))as(B&_&Wide&Rep).
pose proof(Ycw s hp _ _ _ _ Rep B Wide(Yx m)88(or_introl(conj eq_refl eq_refl))).
rewrite New;intro E;rewrite E in*;lia.
- destruct(Each r I)as(Tr&Earlier&_).
destruct(Cover(Yx r)(ex_intro _ r(conj I(conj eq_refl W))))as(q&Iq&Eq).
assert(Iq':List.In q(items++active))by(apply List.in_or_app;left;exact Iq).
pose proof(Ya8 s hp hp q r(proj1(proj1 Gr q Iq'))(proj1 Tr)Eq)as ->.
set(rest:=YSM r items).
assert(Group:Yc1 s hp owns(r::(rest++active))).
{ apply(YwW s hp owns(items++active));[|exact Gr].
intros q[<-|I0];[exact Iq'|];apply List.in_or_app.
apply List.in_app_or in I0 as[I0|I0];[left;exact(proj1(proj1(YrU _ _ _)I0))|right;exact I0]. }
assert(Diff:forall q,List.In q(rest++active) ->Yx r<>Yx q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(proj2(proj1(YrU _ _ _)I0)))|exact(Ne r q Iq I0)]. }
pose proof(YeLF s hp kb r Al Tr Earlier)as Q.
destruct(YgJG s t hp log r kb ret owns(rest++active)M H Fit J Cap Tr Q Pair K Group Diff Bounds Log Run)as(stop&row&Pt&_&Grow&Id&_&_&Gt&Keep&_).
exists(row::rest);split.
+refine(YgoM s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm stop(row::rest)active
X Lay BLog After Pt _ RMt(fun b len a Part=>Keep b len a(or_introl Part))Gt _ _).
*intros b len U;destruct(Bounds b len(or_intror U));lia.
*intros m Im;exists m;auto.
*intros a m[<-|Ia]Im;[rewrite Id;exact(Ne r m Iq Im)|exact(Ne a m(proj1(proj1(YrU _ _ _)Ia))Im)].
+split.
*intros a Ia;destruct(bool_decide(Yx a=Yx r))eqn:E.
-- apply bool_decide_spec in E;exists row;split;[left;reflexivity|congruence].
-- exists a;split;[right;apply YrU;split;[exact Ia|intro Ea;rewrite Ea,decided_refl in E;discriminate]|reflexivity].
*intros last C Two.
pose proof(YgJT s t log hp r kb ret M H Fit J Cap Tr Pair K ltac:(exact(proj1(proj2(proj2(Each r I)))))Run)as Updates.
destruct(Yecq s t tx hp log kb outer registry count r kb ret M Live I Targets Ptr Keys Inner
Count Low ltac:(lia)(or_intror After)Pair K Q Updates Run)as(Ct&Room&_).
unfold journal_key in C;rewrite Ct in C;injection C as<-.
rewrite Yq in Two by(change(dimword 64)with 18446744073709551616;unfold YbH in Room;lia);lia.
Qed.
End Qbh9.
Module QbhA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbMh Qwc QbUQ Qbh9 QbTe QbTa Qar QU Qr8 Qt6 QaD QQ Qawu QaR Qas QEg.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Theorem Ygp1 {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret hp outer registry count X:let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
Y7 s bs tx msg fence first X ->(forall q,List.In q items ->Yaw X q) ->mapped s ->G s ->YFS s tx prior log kb address lo items hp outer registry count ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YJ<=w2n tx ->w2n tx+72<=w2n address ->w2n kb+128<=w2n log ->lo<=w2n hp ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->
(eval s YDH=Some(ValWord(n2w 1)) ->w2n target<=w2n log \/YMg s hp outer target) ->evaluate(YqD,s)=(Some(panSem.Return ret),t) ->G t ->Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->Y7 t bs tx msg fence first X/\exists next,Ybw t bs pl rows n bo arr tx prior log kb address builder msg fence first lo next/\
(forall q,List.In q next ->Yaw X q).
Proof.
intros G builder RX Sep M Gs State Before L After Older Buf Hp Addr K Table Query Run Gt Rows.
pose proof(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head t Gt)as RM.
destruct(Ygp0 s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret X RX Sep RM
M Rows State Before L After Older Addr K Table Query Run)as(next& (Ext&RT&Saved) &Old&New).
pose proof(YgKj s t bs pl rows n bo arr tx prior log kb address builder msg fence first lo items hp outer registry count target ret
M Rows State L After Older Addr K Table Query Run)as Owners.
destruct(YgJb s t bs tx prior log kb address lo items hp outer registry count msg fence first _ target ret M(proj1(proj1 Gs))State L After Older Buf Hp Addr K Table Query Run)as(last&sources&C&Cap&Dir&Targets&Low&Change).
split;[exact RT|exists next;split;[|exact Saved];exists sources;split;[exists last|exact Low]].
refine(conj C(conj Cap(conj Dir(conj Targets(conj RM(conj Owners(conj Ext _))))))).
destruct State as(_&_&_&_&_&_&_&_&_&Cover&_).
assert(Kept:forall p,Yf8 registry p ->exists q,List.In q next/\Yx q=p).
{ intros p R;destruct(Cover p R)as(r&I& <-);exact(Old r I). }
destruct Change as[(_& ->)|(Two&fresh&A&_& ->)];[exact Kept|].
intros p(src& [<-|I] &Id&Width).
- rewrite<-Id,A;exact(New last C Two).
- exact(Kept p(ex_intro _ src(conj I(conj Id Width)))).
Qed.
End QbhA.
Module QbhB.
Import Qcz QdD.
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
Import QbTE QbUM QbUT QbUV QbNG QeI QaR Qae QGo Qjp QhH QbTm QbUU Qxl Qwc Qqz QbTa QDN QbTJ Qar QT QU Qan Qr8 QaD QQ QbS Qs4 Qn5 Q5I Qab Qai QJ Qb8 Qac Qaa QN QG QEg QdX Qb6 QbcM QbMh QbhA Qas Qaq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:=(Yi guestFn_set_storage).
Theorem Ygp2 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys body s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G s ->R s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->account_key_phase true s tx target ->YeW s bs target ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->evaluate(body,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists en fin hp outer registry count,(YE0 s ->YE0 en) /\Yb8 s en bs tx msg fence first/\mapped en/\G en/\R en/\Ya en(strlit "addr")target/\
Ya en(strlit "key")kb/\Ya en(strlit "outer")address/\
YFS en tx prior log kb address lo items hp outer registry count/\
evaluate(YqD,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros D start G R main Map Sys Path U P Tables Rows PL B L O BA Low Sponge Order OriginHead Phase Block Addr Key Run Time.
pose proof(path_mapped _ _ _ _ Map(Qaa.Yn _ _ _ _ _ _ Sys Path))as M.
destruct(YgJ4 s t target kb ret M Addr Key Run)as(account&after&v&en&fin&At&Arg&Read&Entry&Frame&Exit&Width&Ad&K&Outer&Tail).
pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Read)as Cut.
pose(MoveG:=Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(MoveR:forall x y,Yl y=Yl x ->R x ->R y).
{ intros x y;exact(YcN x y bs pl rows n bo arr tx prior log kb address(BuilderKeyBuffer buf)msg fence first lo items B L). }
destruct(YgJo input ctxt s0 k lower sys head account after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Qaa.Yn _ _ _ _ _ _ Path At)U P(MoveG s account Entry Tables)
(MoveR s account Entry Rows)PL B L O BA Low Sponge Order OriginHead(account_key_phase_frame true s account tx target Entry Phase)
(Yio s account bs target Entry Block)Arg Read ltac:(lia))as(Ga&Ra).
assert(Save:Yb8 s after bs tx msg fence first).
{ apply(YeO s account after bs tx msg fence first(Ya4 s account bs tx msg fence first Entry)).
exact(Ygc7 input ctxt s0 k account after v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first
D(Qaa.Yn _ _ _ _ _ _(Qaa.Yn _ _ _ _ _ _ Sys Path)At)U P Read ltac:(lia)ltac:(lia)target(account_key_phase_frame true s account tx target Entry Phase)
(Yio s account bs target Entry Block)Arg(Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head account(MoveG s account Entry Tables))). }
assert(Me:mapped en).
{ pose proof(path_mapped _ _ _ _ M At)as(Mc&Md).
split;[exact(eq_trans(f_equal(@code 64 _)Frame)(eq_trans(evaluate_code_invariant _ _ _ _ Read)Mc))|exact(eq_trans(f_equal(@memaddrs 64 _)Frame)(eq_trans(proj1(evaluate_invariants _ _ _ _ Read))Md))]. }
assert(Ox:Ya en(strlit "outer")address).
{ destruct Ra as(reg& (rn&_&_& (hp&outer&members&_&_&Id& (Ts&Slot&_) &_) &_) &_).
subst address;exact(Outer tx _ Ts Slot). }
destruct(YgJV head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target ret
Me(MoveG after en Frame Ga) (MoveR after en Frame Ra)B L Ad K Ox Tail)as(x&y&hp&outer&registry&count&W&Eq&Rest).
exists x,y,hp,outer,registry,count;split;[intro A;exact(W(Width A))|].
pose proof(eq_trans Eq Frame)as E.
split;[exact(YeO s after x bs tx msg fence first Save(Ya4 after x bs tx msg fence first E))|].
destruct Rest as(A&X&Y&Z&I&J&Q&T&F).
exact(conj A(conj X(conj Y(conj Z(conj I(conj J(conj Q(conj T(eq_trans Exit F))))))))).
Qed.
Theorem Ygp3 input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys(Yi guestFn_set_storage)y ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->YbZ y bs tx ->w2n target+20<=w2n bs ->Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->Y7 y bs tx msg fence first X ->(forall q,List.In q L ->Yaw X q) ->w2n kb+128<=w2n pl ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->evaluate(Yi guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->Y7 z bs tx msg fence first X/\exists next,R z next/\(forall q,List.In q next ->Yaw X q).
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg RY Sep Kpl Older Above Packet Body Bound.
destruct(YgIu y bs pl rows n bo arr tx log builder msg fence first target(Yqh y bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gy)))
(proj2(proj1(proj2 Gy)))Iy Position)as(Phase&Block).
destruct(Ygp2 input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v
D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Addr Arg Body Bound)as(en&fin&hp&outer&registry&count&_&Save&Me&Ge&We&A&K&T&Selected&Update&Frame).
pose proof(YgKd head en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop prior kb address lo L hp outer registry count target v
Me Ge We Selected PL Before After O BA Low Above ltac:(lia)A K T Update)as Gf.
assert(Floor:lo<=w2n hp).
{ pose proof(proj1(proj1 Ge))as(top&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof Selected as(_&_&_& (_&_&_&_&He&_) &_).
unfold Yo in H,He;rewrite He in H;injection H as<-.
specialize(Bounds packet(w2n stop-w2n packet)(or_intror(conj eq_refl eq_refl)));lia. }
destruct(Ygp1 head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v hp outer registry count X(Save X RY)Sep Me Ge Selected Before ltac:(lia)After Older ltac:(lia)Floor A K T ltac:(intros;left;lia)Update Gf We)as(RF&next&Wf&Apart).
split;[exact(Ya4 fin z bs tx msg fence first Frame X RF)|].
exists next;split;[|exact Apart].
exact(YcN fin z bs pl rows n bo arr tx prior log kb address builder msg fence first lo next Before After Frame Wf).
Qed.
End QbhB.
Module QbhC.
Import Qcz QdD.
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
Import Qwc Qb6 Qbh8 QbZf QbhB Qar QT QU Qan Qr8 QaD QQ Qs4 Qn5 Qai QJ QeI Qgl QaI QaR QN QG QdX Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem Ygp4 input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let builder:=BuilderKeyBuffer buf in
let R:=fun s rows'=>Ybw s bs pl rows n bo arr tx prior log kb address builder msg fence first lo rows' in
mapped start ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys(Yi guestFn_set_storage)y ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G y ->R y L ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->YbZ y bs tx ->(w2n target+27<=w2n bs+80 \/ (w2n Yz<=w2n target/\w2n target+20<=dimword 64)) ->Ya y(strlit "addr")target ->Ya y(strlit "key")kb ->w2n tx+72<=w2n address ->evaluate(Yi guestFn_set_storage,y)=(Some(panSem.Return v),z) ->lower<=clock z ->Yao z bs pl rows n bo arr tx log builder msg fence first ->Yb8 y z bs tx msg fence first.
Proof.
intros D start G builder R Map Sys Path U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr Arg Older Body Bound Post.
assert(Keys:account_key_phase true y tx target/\YeW y bs target).
{ destruct Position as[Early|High].
- exact(YgVw y bs pl rows n bo arr tx log builder msg fence first target(Yqh y bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gy)))
(proj2(proj1(proj2 Gy)))Iy Early).
- split;left;[exact(conj(proj1 Iy)High)|exact(conj(proj2 Iy)High)]. }
destruct Keys as(Phase&Block).
destruct(Ygp2 input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo L target v
D Map Sys Path U P Gy Wy PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Addr Arg Body Bound)as(en&fin&hp&outer&registry&count&_&Save&Me&Ge&We&A&K&T&Selected&Update&Frame).
apply(YeO y en z bs tx msg fence first Save).
refine(YeO en fin z bs tx msg fence first _(Ya4 fin z bs tx msg fence first Frame)).
intros X RX.
exact(Ygoz en fin bs pl rows n bo arr tx prior log kb address builder msg fence first lo L hp outer registry count target v X
RX(Ycm z fin bs pl rows n bo arr tx log builder msg fence first(eq_sym Frame)Post)Me We Selected Before ltac:(lia)After Older A K T ltac:(destruct Position;[left;lia|now right])Update).
Qed.
End QbhC.
Module QbhD.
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
Import QGo Qjp QbSX Qwc Qb6 Qqz QDN QbNH QbNG QbNJ QbgW QbgY Qar QT QU Qan Qr8 QaD QlU QQ Qa6 Qs4 Q5I Qab Qai Q2M QfZ QJ Qb8 Qac Qaa QN QG Qaz QbNT Qbv QdX.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation original:=(Yi guestFn_get_storage_original).
Theorem Ygp5 {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YbG c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YeW c bs addr ->
(forall before last,reached original c Ycq before ->Ya before(strlit "addr")addr ->YbG before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(Ycq,before)=(Some(panSem.Return v),last) ->clock t<=clock last ->Yb8 before last bs tx msg fence first) ->G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->Yb8 c t bs tx msg fence first.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yl y=Yl x ->G x/\R x ->G y/\R y).
{ intros x y Eq(Gx&Rx);split.
- exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcN x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(YZ2 original c c t addr v(reached_root _ _) (proj1 M)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&K&Write&Next&Ab&AtWitness&Read&Exit)].
- exact(Ya4 c t bs tx msg fence first Frame).
- destruct(Move c mark Entry(conj Gc Rc))as(Gk&Rk).
pose proof(Yfyj head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(Yio c mark bs addr Entry Key)Gk Rk K Write)as(Slab&W).
destruct(Move marked before Next W)as(Gb&Rb).
apply(YeO c mark t bs tx msg fence first(Ya4 c mark bs tx msg fence first Entry)).
apply(YeO mark marked t bs tx msg fence first(YgnJ head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value(path_mapped _ _ _ _ M AtMark)After(Yio c mark bs addr Entry Key)Gk Rk K Write)).
apply(YeO marked before t bs tx msg fence first(Ya4 marked before bs tx msg fence first Next)).
refine(YeO before done_ t bs tx msg fence first _(Ya4 done_ t bs tx msg fence first Exit)).
pose proof(Yfyp mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value(YcK c mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)
(Yio c mark bs addr Entry Key) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
apply(Witness before done_ AtWitness Ab(YcK marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gb Rb Read).
assert(Bound:clock(snd(evaluate(original,c)))<=clock(snd(evaluate(Ycq,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YEn _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.
Theorem Ygp6 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybw x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys original c ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Yba start ws ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->YeW c bs addr ->YbG c ws item kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items item ->G c ->R c ->evaluate(original,c)=(Some(panSem.Return v),t) ->lower<=clock t ->Yb8 c t bs tx msg fence first.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep Gc Rc Run Time.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
refine(Ygp5 head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb(path_mapped _ _ _ _ Map Root)Addr Sk KeyOrd PL Gap After O BA Low Cache Key _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut.
pose proof(Yn _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp&Ptr&_&Limit&_&Ready).
pose proof Work as Proj.
destruct Proj as(_&_&_&nib&Nib&_).
pose proof(Ykk input ctxt s0 k sys Ycq before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
refine(YgnM input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (Order nib Nib)_ Read End).
- destruct KeyOrd;lia.
- apply(YF7 input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready(Yfyh before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End QbhD.
Module QbhE.
Import Qb9H Qcz QdD.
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
Import QGo Qjp QhH QbZ8 Qxl QbTs QbhD Qwc Qb6 Qqz QbNb QbTq QbZM QbTr QbTx QbTy QDN QbNG QbgZ QiA Qar QY QT QU Qan Qr8 Qap QaD QdE QQ Qa6 Qs4 Q5I Qab Qai Qao QJ Qb8 QeI Qgl Qac Qaa QaI QN SiteTracker QG Qaz Qbv QdX Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem Ygp7 input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeW h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->G h ->R h ->lreach(Yi guestFn_op_sstore)h site x ->YN site(strlit "get_storage_original")args ->QJ.entry_call x(strlit "get_storage_original")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Yao x bs pl rows n bo arr tx log builder msg fence first/\Yb8 x t bs tx msg fence first.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YgK9 head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache At Here)as(_&Gx&Rx&Cx&Keys&Shape).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(YVS h x ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell At)as T.
destruct(YMc x target args p ls rt(Yc2 _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
split;[destruct Rx as(_& (_&_&_&_&_&Rmx&_) &_);exact Rmx|].
apply(YeO x c t bs tx msg fence first(Ya4 x c bs tx msg fence first eq_refl)).
exact(Ygp6 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(Yio x c bs target eq_refl(Keys target Key))
(YcK x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcN x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time).
Qed.
Theorem Ygp8 input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeW h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->w2n pl+64<=w2n ws ->Ycf h ws bs ->Yks pl bs msg cache ->
(w2n target+27<=w2n bs+80 \/ (w2n Yz<=w2n target/\ w2n target+20<=dimword 64)) ->G h ->R h ->lreach(Yi guestFn_op_sstore)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->YbZ x bs tx ->Yao x bs pl rows n bo arr tx log builder msg fence first/\Yb8 x t bs tx msg fence first.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Run Time Ix.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YMd h x site args At Here)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
destruct(YgK9 head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b YoR read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab&Gu&Ru&Cu&Keys&_).
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(YVS h u ev cm target kb M Fr Ev Kb Fit Safe Ptr Cell Visit)as Tu.
destruct(YMc u target read_args op ol ort(Yc2 _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> &Addr).
set(e:=set_locals ol(dec_clock u))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(proj1 Links)as(hp0&_&_&_&_&_&Lim0&BT0&TF0&FM0&MF0&FH0&_).
pose proof(YAL pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
destruct(YgK1 input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr(All _ _ Visit)Order PL Gap After O BA Low(Yio u e bs target eq_refl(Keys target Key))
(YcK u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep OriginHead InputGap(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(YcN u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Gz&Rz).
pose proof(Yhe h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(YgIZ input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target value ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr Order PL Gap After O BA Low(Yio u e bs target eq_refl(Keys target Key))
(YcK u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu)
(YcN u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Pz&next&Cz&GapZ&LocZ&First).
pose proof Rz as(_& (_&_&_&_&_&RMz&_) &_).
pose proof(YgVT z bs pl rows n bo arr tx log builder msg fence first target RMz(proj2(YdO x z bs tx(eq_sym Close)Ix))Position)as Kz.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YgJz x target args p ls rt(Yc2 _ _ _ _(proj1 M)At)Tx Here En)as(-> &Ax).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
split;[exact(Ycm z x bs pl rows n bo arr tx log builder msg fence first Close RMz)|].
apply(YeO x c t bs tx msg fence first(Ya4 x c bs tx msg fence first eq_refl)).
exact(YgnO input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws next kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low(Yio z c bs target Close Kz)
(YcK z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz)
(YcN z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time).
Qed.
End QbhE.
Module QbhF.
Import Qb9H Qcz QdD.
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
Import QbUF Qjp QhH QbZ8 QbMh Qwc Qb6 Qqz Qbgy QbhC QbhE Qbh1 QbNb QbTq QbTr QbTt QbUE QbTu QbZN QbTx QbUa QbZj QDN QbNG Qbgb Qty QiA Qar QY QT Quw Qcc Qvl Qan Qr8 Qap Qh2 QaD QaU QAK QdE QQ Qa6 Qs4 Qab Qai QJ Qb8 QeI Qac Qaa QN SiteTracker QG Qaz Qbv QdX Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation opcode:=(Yi guestFn_op_sstore).
Local Abbreviation original:=(Yi guestFn_get_storage_original).
Theorem Ygp9 input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s L=>Ybw s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_op_sstore)h ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yba start ws ->Ydc h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yak bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yi guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yrg ev cm kb ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeW h bs target ->YbG h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YgC bs pl bo tx log msg fence items cache ->
(w2n target+27<=w2n bs+80 \/ (w2n Yz<=w2n target/\ w2n target+20<=dimword 64)) ->w2n pl+64<=w2n ws ->Ycf h ws bs ->Yks pl bs msg cache ->Yf9 h tx ->G h ->R h items ->YbZ h bs tx ->w2n tx+72<=w2n address ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->YZ7 h t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Ih Older Run Good Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose(RM:=Yj0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head).
refine(YgKT h t ev(fun u=>YZ7 h u bs pl rows n bo arr tx log builder msg fence first)r lower M Ev Fr _ _(fun _ _ RX=>RX)Run Good Time).
- intros x y Mx Op;exact(Ygoe h x y kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Op).
- intros site f args x p ls rt v z In At Here Pre En Body Bound.
cbn[YVT List.map List.In]in In.
assert(Split:prefix_call f=true \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDd At))Ev)as Ex.
destruct(YIl h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(Ygod h x z kb bs pl rows n bo arr tx log builder msg fence first K88 ltac:(lia)Order Gl Dom Byte _ Pre).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(Yur ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+destruct(Ygoh head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache x site args At Here)as(Gx&Rx).
destruct(proj2(YgK8 head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&c&d&_& (fl&Car) &ML).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YDd At))Ev)as Ex.
pose proof(Qh2.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yv7)as ->.
set(e:=set_locals ls(dec_clock x))in*.
intros _ X RX;specialize(Pre(RM x Gx)X RX).
exact(YgnQ head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl c d prior kbuf address lo items v ltac:(lia)Mx Fr Ex(All site x At) (Yiv x e fl ev c d eq_refl Car)ML
Order PL Gap After O BA Low(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx)
(YcN x e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Body X(Ya4 x e bs tx msg fence first eq_refl X Pre)).
+destruct(Ygp7 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound)as(Rx&Step).
intros _;exact(YeO h x z bs tx msg fence first(Pre Rx)Step).
+assert(Ix:YbZ x bs tx).
{ destruct(YMd h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgKU head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache YoR u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_&_&Iu).
apply(YdO end0 x bs tx Close).
exact(proj2(YgVV input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target YoR read_args op ol ort value
D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Safe Ptr Cell Key Cache Sep OriginHead KeyHead(YAL pl bs msg cache ltac:(lia)ltac:(pose proof(proj1 Links)as(gp&_&_&_&_&_&gtop&gbt&gtf&gfm&gmf&gfh&_);lia)Loc)Gh Rh Visit Called Enter Read Tz)Iu). }
destruct(Ygp8 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep PW Placed Loc Position Gh Rh At Here En Body Bound Ix)as(Rx&Step).
intros _;exact(YeO h x z bs tx msg fence first(Pre Rx)Step).
+pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yz)with scratchStart in Lim;lia).
destruct(YSr h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Safe Ptr Cell At Here En)as(-> &Addr&KeyArg).
set(y:=set_locals ls(dec_clock x))in*.
destruct(YgW3 input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Safe Ptr Cell Key Cache Sep Position PW Placed Loc Marks Gh Rh Ih Run Time At Here)as(Gx&R0&Ix&_).
pose proof(YeU _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Site.
pose proof(YcN x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl R0)as Ry.
pose proof(YDf y bs pl rows n bo arr tx prior log kbuf kb address builder msg fence first lo items ltac:(lia)Ry)as Wy.
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx)as Gy.
pose proof(YdO x y bs tx eq_refl Ix)as Iy.
pose proof(Ygp4 input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v
D Map Sys(Yn _ _ _ _ _ _ Hit Site)U P Gy Wy PL Before After O BA Low Sponge Nib OriginHead Iy Position Addr KeyArg Older Body Bound)as Post.
intro Rt;refine(YeO h x z bs tx msg fence first(Pre(RM x Gx))_).
exact(YeO x y z bs tx msg fence first(Ya4 x y bs tx msg fence first eq_refl) (Post Rt)).
Qed.
End QbhF.
Module QbhG.
Import QlU Qcz QdD.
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
Import Qjh QGo QIx QbZ8 QB3 Qxl QbW5 Qwc Qb6 Qqz Qbgy Qbh0 QbhF QDN Qyq Qty Qar QY QT Qag QUe Qfa QRq QayV QayU Qan QaJ Qap QaF Qwo QaD QgB Qaww QdE QQ Q5I Qab Qai Qaf Qc2 QJ QaV QeI Qah Qaa Q8D QN SiteTracker QG Qaz Qbv QdX.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Theorem YgpA input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec a b kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YA s ->lower<=clock(snd(evaluate(main,sys))) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->YH ev ->w2n rec+104<=w2n ev ->YhG s ev rec ->Ydc s bs pl rows n bo arr tx log builder msg fence first ev a b ->YdR s bs pl rows n bo arr tx log builder msg fence first ->Yyi s ev msg bs ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->w2n(YE bs)+64<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n tx+72<=w2n address ->Yf9 s tx ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->YZ7 s t bs pl rows n bo arr tx log builder msg fence first/\YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec).
Proof.
intros D start main builder M Base Sys Path Time U P Sponge Nib OriginHead Kpl PL Fr Gap Live R Ix Loc Gs GapK After O BA LowF Older Marks K Layout Fetch Run.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&_&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(Yfw input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YHj input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc2.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YFk;constructor]. }
destruct(YG2 start sys Qc2.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yef=Some(ValWord kb0)).
{ rewrite(proj2(Yal _ _ Stable _ _ _ _(YP _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K in Key;injection Key as<-.
destruct Layout as(ws&cache&items&Work&PW&Placed&Location&Prefix&Sep&Rows).
destruct(YgVD s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Loc)as(cm&target&Ptr&Cell&Safe&Lookup).
pose proof(proj2(Yf5 s bs tx target(proj2(proj2 Ix))Lookup))as Account.
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
pose proof Top as Ceiling;change(w2n hp<=scratchStart)in Ceiling.
refine(Ygog 85(or_introl eq_refl)main sys s t ev rec bs pl rows n bo arr tx log builder msg fence first(proj1(proj1 Live))Path Fetch Ms Fr Gap(YcE s ev rec(proj1 Live))_ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yi guestFn_op_sstore)h)in Body.
change(evaluate(Yi guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yy _)Eq:Yy h=Yy s)as Data.
pose proof(Yol s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Ys2 s h ev rec Data Live)as Stack.
pose proof(YcK s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yef=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact K).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yi guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u At;exact(proj2(All p u(Yn _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Body))as End;rewrite Eval in End.
destruct Loc as(pm&addr&Ep&Ec&Position&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
unfold Yj in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
pose proof(Ykk input ctxt s0 k sys _ h D Sys Body)as HeadNib.
pose proof(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Prev.
assert(HereG:Ybr h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h).
{ exact(conj(proj1 Prev)(conj(proj1(proj2 Prev))(fun _ _=>eq_refl))). }
assert(Hm:Yf9 h tx)by(exact(proj2(Ygw s h tx msg Eq)Marks)).
pose proof(Ygp9 input ctxt s0 k lower sys h h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
first(n2w 0)address lo items ev kb a b ws cache cm target r D M Sys Body U P Sponge Nib HeadNib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh Kh K88 Kpl Order PL GapK After O BA LowF(fun p u A=>Sk p u(Yac _ _ _ _ A))Safe Ptr Cell(Yio s h bs target Eq Account)Ch Sep Position PW(Yoi s h ws bs Eq Placed)Location Hm
HereG(YcN s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(pose proof(proj1 Order);lia)After Eq Rows)
(YdO s h bs tx Eq(proj2(proj2 Ix)))Older Eval Good End)as Carry.
intro Tables;exact(YeO s h y bs tx msg fence first(Ya4 s h bs tx msg fence first Eq) (Carry Tables)).
Qed.
End QbhG.
Module QbhH.
Import QlU Qwc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QbZk QbZ8 QB3 Qoc Q8O Qbb5 QbbA QbhG Qbai QbZm Qyq QbXP Qty Qar QY QT Qav QUe Qan Qcx QaJ QZ QaF Qaj QaD QoT QQ Qbk Qai QJ QN QG Qaz QdX.
Import Q8Y.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YgpB input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
Yd9 s ->reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybc start pl ->w2n(YE bs)+64<=w2n log ->YvC s msg bs ->YgXW s bs pl rows n bo arr tx log buf address msg fence first ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YeQ bs pl rows n bo arr tx log builder msg fence first t ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->YeA bs tx msg fence first s ->YeA bs tx msg fence first t.
Proof.
intros D start main builder Copy Root Site U P Time Sponge Nib KeyGap Loc(head&cell&dir&floor&packet&stop&G&O&BA&Low&Older)After Key Kpl PL Layout Post(((B&Xs) &Chain) &_)
(Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Qav.Yae guestAst _ s0 D)as Base.
assert(Align:YhG s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold Yyk in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybp s ev 32)A). }
pose proof(proj1(proj2 Saved))as Marks.
pose proof(Ykk input ctxt s0 k sys _ s D Root Site)as HandlerOrigin.
assert(LocalG:Ybr s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s).
{ exact(conj(proj1 G)(conj(proj1(proj2 G))(fun _ _=>eq_refl))). }
destruct(YgpA input ctxt s0 k lower sys s s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec aa ak kb
D M Base Root Site Time U P Sponge Nib HandlerOrigin Kpl PL Fr Gap Align L(proj1 Ix) (Loc ev Ev)LocalG KeyGap After O BA Low Older Marks Key Layout Fetch Call)as(Pres&Et&Ct).
pose proof(YgW7 input ctxt s0 k lower sys s s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec aa ak kb
D M Base Root Site Time U P Sponge Nib HandlerOrigin Kpl PL Fr Gap Align L(proj1 Ix) (Loc ev Ev)LocalG KeyGap After O BA Low Older Marks Key Layout Fetch Call)as Records.
destruct Post as(_& (et&rt&atab&ktab&_&_&_&Stt&Tables&_&Links) &_).
pose proof Stt as(Epost&Cpost&_).
unfold YF in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
rewrite Ct in Cpost;injection Cpost as Eq;subst rt.
destruct Layout as(ws&cache&items&Work&PW&Placed&Location&Prefix&Sep&Rows).
destruct(YgVD s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (Loc ev Ev))as(cm&target&Ptr&Cell&Slot&Lookup).
destruct(Loc ev Ev)as(pm&addr&Ep&Ec&Position&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall a,w2n rec<=w2n a ->a<>(rec+n2w 32)%w ->
(forall i,i<=192 ->i<>112 ->i<>168 ->i<>176 ->a<>(ev+n2w i)%w) ->memory t a=memory s a).
{ intros a H Diff Ne.
refine(proj2(YgW5 input ctxt s0 k lower sys s s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec aa ak kb cm target items ws cache a D M Base Root Site Time U P Sponge Nib HandlerOrigin Kpl PL KeyGap After O BA Low
Marks(proj2(proj2(proj1 Ix)))Fr Gap Align L Key Slot Ptr Cell Position Work PW Placed Location Prefix Sep Rows LocalG Fetch Call
_ ltac:(lia)H(conj _ Diff)));intros i I;apply Ne;cbn in I;lia. }
refine(Y8q s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))N(proj1(proj2(proj1(proj2 X))))Stt _(Pres Tables)_ _ _(proj2 Records)Saved).
- intros a(Obs&Diff).
assert(Bound:w2n rec<=w2n a/\(w2n a<w2n ev \/w2n ev+280<=w2n a)).
{ destruct Obs as[(i&I& ->)|Hi];[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia. }
apply Keep;[lia|exact Diff|].
intros i I _ _ _ Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;lia.
- intros i I;destruct I as[<-|I];[exact(proj1 Records)|].
refine(YVI s t ev msg(proj2(proj2 L))Links _ i ltac:(cbn in I;lia)).
intros j H;unfold Yj;apply Keep.
+rewrite Off by lia;lia.
+intro Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;rewrite Yq in Q by(pose proof(w2n_lt ev);lia);lia.
+intros m Im _ A Bm Q;apply(f_equal w2n)in Q;rewrite !Off in Q by lia;lia.
- intros i Choice;unfold Yj;apply Keep.
+rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
+intro Q;apply(f_equal w2n)in Q;rewrite !Yq in Q by(pose proof(w2n_lt ev);lia);lia.
+intros m Im _ _ _ Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;rewrite Yq in Q by(pose proof(w2n_lt ev);lia);lia.
- unfold Yj;apply Keep.
+rewrite Off by lia;lia.
+intro Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;rewrite Yq in Q by(pose proof(w2n_lt ev);lia);lia.
+intros m Im A _ Bm Q;apply(f_equal w2n)in Q;rewrite !Off in Q by lia;lia.
Qed.
End QbhH.
Module QbhI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qbh2 Qbh5 Qbh7 QB3 Qoc Q9Q Q8Y QbhH Q8O Qbai Qyq Qar QY QT Qav QUe Qan Qcx QaJ QZ QaF Qaj QaD QoT QQ Qbk Qai QJ QN QG Qaz QdX.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YgpC input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
Yd9 s ->reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybc start pl ->w2n(YE bs)+64<=w2n log ->
(forall ev,YF s ev ->Ygoj s ev bs tx msg fence first) ->YgXW s bs pl rows n bo arr tx log buf address msg fence first ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YeQ bs pl rows n bo arr tx log builder msg fence first t ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->YeA bs tx msg fence first s ->YeA bs tx msg fence first t.
Proof.
intros D start main builder Copy Root Site U P Time Sponge Nib KeyGap Loc(head&cell&dir&floor&packet&stop&G&O&BA&Low&Older)After Key Kpl PL Layout Post(((B&Xs) &Chain) &_)
(Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Qav.Yae guestAst _ s0 D)as Base.
assert(Align:YhG s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold Yyk in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybp s ev 32)A). }
pose proof(proj1(proj2 Saved))as Marks.
destruct(Ygok input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec aa ak kb
D M Base Root Site Time U P Sponge Nib Kpl PL Fr Gap Align L(proj1 Ix) (Loc ev Ev)G KeyGap After O BA Low Older Marks Key Layout Fetch Call)as(Pres&Et&Ct).
pose proof(Ygoq input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec aa ak kb
D M Base Root Site Time U P Sponge Nib Kpl PL Fr Gap Align L(proj1 Ix) (Loc ev Ev)G KeyGap After O BA Low Older Marks Key Layout Fetch Call)as Records.
destruct Post as(_& (et&rt&atab&ktab&_&_&_&Stt&Tables&_&Links) &_).
pose proof Stt as(Epost&Cpost&_).
unfold YF in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
rewrite Ct in Cpost;injection Cpost as Eq;subst rt.
destruct Layout as(ws&cache&items&Work&PW&Placed&Location&Prefix&Sep&Rows).
destruct(YGL s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Saved ev Ev))as(cm&target&Ptr&Cell&Slot&Lookup).
destruct(Loc ev Ev)as(pm&addr&Ep&Ec&Position&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall a,w2n rec<=w2n a ->a<>(rec+n2w 32)%w ->
(forall i,i<=192 ->i<>112 ->i<>168 ->i<>176 ->a<>(ev+n2w i)%w) ->memory t a=memory s a).
{ intros a H Diff Ne.
refine(proj2(Ygoy input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec aa ak kb cm target items ws cache a D M Base Root Site Time U P Sponge Nib Kpl PL KeyGap After O BA Low
Marks(proj2(proj2(proj1 Ix)))Fr Gap Align L Key Slot Ptr Cell Position Work PW Placed Location Prefix Sep Rows G Fetch Call
_ ltac:(lia)H(conj _ Diff)));intros i I;apply Ne;cbn in I;lia. }
refine(Y8q s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))N(proj1(proj2(proj1(proj2 X))))Stt _(Pres Tables)_ _ _(proj2 Records)Saved).
- intros a(Obs&Diff).
assert(Bound:w2n rec<=w2n a/\(w2n a<w2n ev \/w2n ev+280<=w2n a)).
{ destruct Obs as[(i&I& ->)|Hi];[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia. }
apply Keep;[lia|exact Diff|].
intros i I _ _ _ Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;lia.
- intros i I;destruct I as[<-|I];[exact(proj1 Records)|].
refine(YVI s t ev msg(proj2(proj2 L))Links _ i ltac:(cbn in I;lia)).
intros j H;unfold Yj;apply Keep.
+rewrite Off by lia;lia.
+intro Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;rewrite Yq in Q by(pose proof(w2n_lt ev);lia);lia.
+intros m Im _ A Bm Q;apply(f_equal w2n)in Q;rewrite !Off in Q by lia;lia.
- intros i Choice;unfold Yj;apply Keep.
+rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
+intro Q;apply(f_equal w2n)in Q;rewrite !Yq in Q by(pose proof(w2n_lt ev);lia);lia.
+intros m Im _ _ _ Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;rewrite Yq in Q by(pose proof(w2n_lt ev);lia);lia.
- unfold Yj;apply Keep.
+rewrite Off by lia;lia.
+intro Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;rewrite Yq in Q by(pose proof(w2n_lt ev);lia);lia.
+intros m Im A _ Bm Q;apply(f_equal w2n)in Q;rewrite !Off in Q by lia;lia.
Qed.
Theorem YgpD input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
Yd9 s ->reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybc start pl ->w2n(YE bs)+64<=w2n log ->YgXW s bs pl rows n bo arr tx log buf address msg fence first ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YeQ bs pl rows n bo arr tx log builder msg fence first t ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->YeA bs tx msg fence first s ->YeA bs tx msg fence first t.
Proof.
intros D start main builder Copy Root Site U P Time Sponge Nib KeyGap Context After Key Kpl PL Layout Post Sep Joint Fetch Call Saved.
pose proof Joint as(_& (ev&rec&aa&ak&_&_&_& (Ev&_) &_) &_).
destruct(proj1 Saved ev Ev)as(pm&addr&Ptr&Cell& [K|K] &Place).
- refine(YgpB input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D Copy Root Site U P Time Sponge Nib KeyGap _ Context After Key Kpl PL Layout Post Sep Joint Fetch Call Saved).
intros e E;unfold YF in E,Ev;rewrite Ev in E;injection E as<-.
exists pm,addr;auto.
- refine(YgpC input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D Copy Root Site U P Time Sponge Nib KeyGap _ Context After Key Kpl PL Layout Post Sep Joint Fetch Call Saved).
intros e E;unfold YF in E,Ev;rewrite Ev in E;injection E as<-.
exists pm,addr;auto.
Qed.
End QbhI.
Module QbhJ.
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
Import QwN QbXi QbXh Qbbb Qaiy QT QU QbHP Qan Qaj QgB QOL Qr1 QQ QbS Qab Qai QJ QeI QnS Qaa QaI QNe QN QG Qaz QaQ QXJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YgpE input ctxt s0 k s t rv key lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_get_account_optional in
reached QG.entry_call start main s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->w2n YG<=w2n bs ->w2n bs<=w2n(YE bs) ->YdR s bs pl rows n bo arr tx log builder msg fence first ->Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return rv),t) ->YdR t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys U P Time Floor Low(R&C&Idx)Tk Bk Addr Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
set(buf:=YE bs).
refine(Y8w bs pl rows n bo arr tx log builder msg fence first main s Ms(fun x=>YfR x tx buf/\YbZ x bs tx)_ _ _ _ s t key rv(reached_root _ _)R Tk Bk Addr Run(conj C Idx)).
- intros x y _ E(A&B);exact(conj(Yi9 x y _ _ E A)(YdO x y _ _ E B)).
- intros x y a Rm _ Mx Q A Mark(Cache&_&Bl).
pose proof(Y2E x y bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" a Rm Cache(or_introl eq_refl)eq_refl Mx A Mark)as Cy.
pose proof(Y6K x y bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" a Rm Bl(or_introl eq_refl)Mx A Mark)as By.
destruct(Yg9Q x y bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32)"addr" 20 a(or_introl eq_refl)ltac:(cbn;lia)Mx Rm Q A Mark)as(_&hp&r&H&Slot&Row&Size&_).
split;[exact Cy|split;[exists hp,r;auto|exact By]].
- intros x y a v Rm _ Mx Q A Mark(Cache&Ac&_).
pose proof(YddV x y bs pl rows n bo arr tx log builder msg fence first v Rm Ac Mx Mark)as Ay.
pose proof(Ydbs x y bs pl rows n bo arr tx log builder msg fence first buf v Rm Cache Mx Mark)as Cy.
destruct(Yg9R x y bs pl rows n bo arr tx log builder msg fence first
a v Mx Rm Q A Mark)as(_&hp&r&H&Slot&Row&Size&_).
split;[exact Cy|split;[exact Ay|exists hp,r;auto]].
- intros x y v Hit Rx Read(Cache&Index).
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit Run Read)as End.
exact(YfgY input ctxt s0 k x y lower bs pl rows n bo arr tx log builder msg fence first buf v
D(Qaa.Yn _ _ _ _ _ _ Sys Hit)U P Rx Index Cache Low Floor Read ltac:(lia)).
Qed.
Theorem YgpF input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->Yao s bs pl rows n bo arr tx log builder msg fence first ->YGB bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(Q:=YGB bs pl rows n bo arr tx log builder msg fence first).
pose proof(@Y2d HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first)as Join.
refine(proj2(Y8w bs pl rows n bo arr tx log builder msg fence first(Yi guestFn_get_account_optional)s Ms(Q s)_ _ _ _ s t key ret(reached_root _ _)RM Kp Kb Ka Run(YgRq bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl))).
- intros x y R E I;exact(Join s x y I(YgRq bs pl rows n bo arr tx log builder msg fence first x y R E)).
- intros x y addr R T Mx _ A Mark I.
exact(Join s x y I(conj T(YgRo x y bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" addr R T(or_introl eq_refl) (or_introl eq_refl)Mx A Mark))).
- intros x y addr v R T Mx _ _ Mark I.
exact(Join s x y I(conj T(YgRp x y bs pl rows n bo arr tx log builder msg fence first v R T Mx Mark))).
- intros x y rv AtW Rm Read I.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxk input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
pose proof(YgRr bs pl rows n bo arr tx log builder msg fence first x y hp Rm(YVD input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep)as Change.
exact(conj(proj1 Change)(Join s x y I Change)).
Qed.
End QbhJ.
Module QbhK.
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
Import Qjh QwN QIx Qhe QCu Qb6 QbhJ QZl QT QU Qan Q1J Qr1 QbS Qa6 Qai QJ Qaj0 QeI Qgl Qaa Qbh QaI QN QG Qaz Qae Qbo.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YgpG input ctxt s0 k s t ret target lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock t ->w2n YG<=w2n bs ->let buf:=YE bs in
Yao s bs pl rows n bo arr tx log builder msg fence first ->YfR s tx buf ->YbZ s bs tx ->Yak bs tx ->Ya s(strlit "addr")target ->Ycb s bs tx msg fence first target ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->Yao t bs pl rows n bo arr tx log builder msg fence first/\YfR t tx buf/\YbZ t bs tx/\
Yb8 s t bs tx msg fence first/\Yfx s t tx msg.
Proof.
intros D start At U P Time Sponge buf Tables C Idx Order Addr Mode Run.
set(R:=fun u:state 64 HostMemory.HostMemory=>Yao u bs pl rows n bo arr tx log builder msg fence first/\YfR u tx buf/\YbZ u bs tx/\
Yb8 s u bs tx msg fence first/\Yfx s u tx msg).
change(R t).
refine(YMa input ctxt s0 k(Yi guestFn_get_account)s s t ret R D At(reached_root _ _)
(conj Tables(conj C(conj Idx(conj(fun _ V=>V)(Ygw s s tx msg eq_refl)))))_ _ _ _ Run).
- intros u v E(Ru&Cu&Iu&Own&Rec).
exact(conj(Ycm u v _ _ _ _ _ _ _ _ _ _ _ _ E Ru)
(conj(Yi9 u v _ _ E Cu)(conj(YdO u v _ _ E Iu)
(conj(fun X H=>Ya4 u v bs tx msg fence first E X(Own X H))
(YgG s u v tx msg Rec(Ygw u v tx msg E)))))).
- intros u(Ru&_&_).
pose proof Ru as(hp&old&fresh&warm&H&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
exists hp;split;[exact H|split;[exact Al|split;[lia|exact Lim]]].
- intros u v hp next(Ru&Cu&Iu&Own&Rec)HF.
pose proof Ru as(h0&old&fresh&warm&H0&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
pose proof(table_heap_before _ _ _ _ HF)as Hb.
unfold Yo in H0,Hb;rewrite Hb in H0;injection H0 as<-.
split;[exact(YIn u v _ _ _ _ _ _ _ _ _ _ _ _ hp next Ru HF)|split].
+exact(Ydbv u v hp next tx buf Cu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))ltac:(lia)
(table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(table_older_words _ _ _ _ HF)).
+split;[exact(YddY u v bs pl rows n bo arr tx log builder msg fence first hp next Ru Iu Hb(table_heap_after _ _ _ _ HF)(proj1(table_heap_span _ _ _ _ HF))
(table_memory_domain _ _ _ _ HF)(table_byte_order _ _ _ _ HF)(fun a _ Ha=>table_older_words _ _ _ _ HF a Ha))|].
split;[intros X H;exact(proj1(Yxy u v bs tx msg fence first hp next HF X(Own X H)))|].
exact(YgG s u v tx msg Rec(YgOc u v bs pl rows n bo arr tx log builder msg fence first hp Ru(YIn u v _ _ _ _ _ _ _ _ _ _ _ _ hp next Ru HF)Hb(table_memory_domain _ _ _ _ HF)
(table_byte_order _ _ _ _ HF)(fun a _ Ha=>table_older_words _ _ _ _ HF a Ha))).
- intros en last v Reach Eq AddrP(Re&Ce&Ie&Own&Rec)OptRun.
pose proof(Ya6 _ _ _ _ _ _ _ _ Reach Run OptRun)as Ck.
pose proof(Qaa.Yn _ _ _ _ _ _ At Reach)as Site.
destruct(Ylf en bs tx msg fence first target(Yca s en _ _ _ _ _ _ Own Mode)Ie)as(Tx&Bl).
destruct(YgpE input ctxt s0 k en last v target lower bs pl rows n bo arr tx log builder msg fence first
D Site U P ltac:(lia)Sponge ltac:(unfold Yak in Order;lia) (conj Re(conj Ce Ie))Tx Bl(AddrP target Addr)OptRun)as(Rl&Cl&Il).
refine(conj Rl(conj Cl(conj Il(conj _ _)))).
+intros X H;exact(YgaU input ctxt s0 k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P OptRun ltac:(lia)Sponge target Tx Bl(AddrP target Addr)Re X(Own X H)).
+exact(YgG s en last tx msg Rec(proj2(YgpF input ctxt s0 k en last v lower bs pl rows n bo arr tx log builder msg fence first
D Site U P OptRun ltac:(lia)Sponge target Tx Bl(AddrP target Addr)Re))).
Qed.
End QbhK.
Module QbhL.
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
Import Qjh QbXi QIx Qhe QbhK QbXp QHV Qee QbYf Qb6 QiA Qcs QT QU Qan QgB QQ Qa6 Qai Qao QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Lemma YgpH input ctxt initial k(x z:S)key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot site x ->YN site(strlit "get_account")[Var Local(strlit "originator")] ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped x ->YdR x bs pl rows n bo arr tx log builder msg fence first ->Ya x(strlit "originator")key ->Ycv bs tx msg fence first x key ->w2n YG<=w2n bs ->Yak bs tx ->QJ.entry_call x(strlit "get_account")[Var Local(strlit "originator")]body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yb8 x z bs tx msg fence first/\
YdR z bs pl rows n bo arr tx log builder msg fence first/\Ygg z/\Yfx x z tx msg.
Proof.
intros D boot Visit Here U P M I Orig Key Floor Order En Call Time.
pose proof(YeU _ _ _ _ _ _ _ _ _ Visit Here En)as Into.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Orig;rewrite Orig in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
pose proof(Yis x c bs pl rows n bo arr tx log builder msg fence first I eq_refl eq_refl eq_refl)as Ic.
destruct Key as[Key|Created].
2:{ destruct(YgpG input ctxt initial k c z v key lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Time Floor(proj1 Ic)(proj1(proj2 Ic))(proj2(proj2 Ic))Order eq_refl(Yca x c bs tx msg fence first key(Ya4 x c bs tx msg fence first eq_refl)Created)Call)as(Post&Cache&Ix&Pass&Records).
split;[exact(YeO x c z bs tx msg fence first(Ya4 x c bs tx msg fence first eq_refl)Pass)|].
split;[exact(conj Post(conj Cache Ix))|split;[|exact(YgG x c z tx msg(Ygw x c tx msg eq_refl)Records)]].
destruct Post as(hp&_&_&_&Hp&Al&Lim&BT&TF&FM&MF&FH&_).
exists hp;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|auto]].
}
assert(Mode:Yd6 c bs tx key).
{ destruct Key as[Low|Hi];[exact(YoS c bs pl rows n bo arr tx log builder msg fence first key Ic Low)|now left]. }
destruct Ic as(R&Cache&Ix).
destruct(Yf5 c bs tx key Ix Mode)as(Tx0&Bl0).
split.
{ intros owns X;exact(proj1(YgUX input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Call Time Floor key Tx0 Bl0 eq_refl R owns(Ya4 x c bs tx msg fence first eq_refl owns X))). }
split;[exact(Y92 input ctxt initial k c z v key lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Time Floor R Cache Ix Order eq_refl Mode Call)|].
destruct(Yf5 c bs tx key Ix Mode)as(Tx&Bl).
destruct(YgRv input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first
D Into U P Call Time Floor key Tx Bl eq_refl R)as(Post&Records).
split;[|exact(YgG x c z tx msg(Ygw x c tx msg eq_refl)Records)].
destruct Post as(hp&_&_&_&Hp&Al&Lim&BT&TF&FM&MF&FH&_).
exists hp;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|auto]].
Qed.
End QbhL.
Module QbhM.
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
Import Qbe Qjt QbW4 QIx QPl QDc QbYK QbhL QCd QbYL QOZ Qee QanQ Qb6 QbUD Qd0 Qcs QT Qag QU QtI Qcc QzE Qb0w Qan Qap QaF QgB Qet QAK QQ Qa6 QbO Qab Qai Qj0 QRa Qao QJ Qac Qjq Qaa QN SiteTracker QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Local Example second_checked:contextual_prefix_check(fun _=>false)YgTj YgTk YgTi=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgpI(x y:S)bs tx msg fence first key:Yln x y ->Ycv bs tx msg fence first x key ->Ycv bs tx msg fence first y key.
Proof.
intros Operand.
apply(Ylu bs tx msg fence first x y key).
apply(YVx x x y bs tx msg fence first Operand).
intros owns R;exists owns;auto.
Qed.
Lemma YgpJ(y x:S)ev bs tx msg fence first key site args:mapped y ->YH ev ->YF y ev ->Ycv bs tx msg fence first y key ->Ya y(strlit "originator")key ->lreach YgTi y site x ->YN site(strlit "get_account")args ->Ycv bs tx msg fence first x key.
Proof.
intros M Fr Ev I Orig At Here.
set(P:=fun u:S=>Ycv bs tx msg fence first u key).
assert(Move:forall s t:S,Yl t=Yl s ->P s ->P t).
{ intros s t E Is;exact(YgW s t bs tx msg fence first key(Ya4 s t bs tx msg fence first E)Is). }
assert(K:keeps_key(strlit "ev")Ymw YgTi=true)by(vm_compute;reflexivity).
assert(Calls:YlF YgTi y P YgTk).
{ intros q u f argv p ls rt Hit H Name En z v Run Pre.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Hit))as Mu.
apply(Move z(Yl z)eq_refl).
refine(YgpI u z bs tx msg fence first key _(Move(Yl u)u eq_refl Pre)).
apply orb_true_iff in Name as[Read|Gas].
- destruct En as(vs&_&Lk&_);rewrite(proj1 Mu)in Lk.
pose proof(YbV 8 f Read vs p ls rt Lk(set_locals ls(dec_clock u))z _(proj1 Mu)Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(conj(f_equal snd Eq)(conj D(conj B _)));intros;now rewrite(f_equal fst Eq:memory z=memory u).
- pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)K Hit))Ev)as Eu.
exact(Y4s u z ev f argv p ls rt _ Mu Fr Eu Gas En Run Logic.I). }
destruct(Yyn YgTj(strlit "get_account")YgTi
YgTl y x site args eq_refl At Here)as(mid&Prefix&Rest).
pose proof(Ydtl _ y P(fun _=>false)YgTj YgTk _ _ _ _(proj1 M)ltac:(intros p Bad;discriminate)Calls Prefix second_checked(lr0 _ _) (Move y(Yl y)eq_refl I))as Ready.
assert(Keep:Ya x(strlit "originator")key).
{ unfold Ya;rewrite(YiR(strlit "originator")YgTi y site x ltac:(vm_compute;reflexivity)At);exact Orig. }
unfold YgTl in Rest.
apply YeD in Rest;destruct Rest as[[->_]|[Branch|(z&_&Later)]].
- contradiction.
- destruct(QRa.call_leaf _ _ _ _ _ _ Branch Logic.I)as(-> & ->).
exact(Move(Yl mid)mid eq_refl Ready).
- exfalso;refine(YmK _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity.
Qed.
Theorem YgpK input ctxt initial k(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot opcode h ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped h ->Yl h=Yl o ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YcB bs tx msg fence first o ev ->w2n YG<=w2n bs ->Yak bs tx ->lreach opcode h site x ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->exists key,Ycv bs tx msg fence first x key/\
YdR x bs pl rows n bo arr tx log builder msg fence first/\
Ya x(strlit "originator")key/\args=[Var Local(strlit "originator")].
Proof.
intros D boot Visit U P M Eq B Loc Floor Order At Here En Call Time.
assert(Tx:lower<=clock x).
{ pose proof(evaluate_clock _ _ _ _ Call)as T;change(clock z<=clock x-1)in T;lia. }
destruct(Ygjj input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ lower
D Visit U P M Eq B Loc Floor Order At Here(or_introl eq_refl)Tx)as(y&key&My&I&Addr&Orig&Key&Path&Next).
exists key;assert(Ready:Ycv bs tx msg fence first x key/\YdR x bs pl rows n bo arr tx log builder msg fence first/\
Ya x(strlit "originator")key/\args=[Var Local(strlit "originator")]).
{ unfold Y3e in Next,Path.
apply YgU in Next;destruct Next as[[-> ->]|(p&l0&ret&val&u&E&Run&Sh&Shape&Later)].
- exact(conj Key(conj I(conj Orig(eq_sym(proj2 Here))))).
- set(w:=set_var(strlit "oa")val(set_locals(locals y)u))in*.
assert(Rw:reached opcode h YgTi w).
{ exact(reached_child _ _ _ _ _ _ Path(Yvh _ _ _ _(l_cont _ _ _ _ _ _ _ _ _ _ _ E Run Sh Shape))). }
assert(Tu:lower<=clock u)by(exact(N.le_trans _ _ _ Tx(Y6f _ _ _ _(Yac _ _ _ _ Later)))).
destruct(YgpH input ctxt initial k y u key lower bs pl rows n bo arr tx log builder msg fence first
_ p l0 ret val D(Yn _ _ _ _ _ _ Visit Path) (conj eq_refl eq_refl)U P My I Orig Key Floor Order E Run Tu)as(Pass&Iu&_).
destruct(YaN _ _ _(proj1 B))as((Fr&_) &_).
assert(Ev:YF w ev).
{ unfold YF;rewrite(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YvW Rw)).
exact(proj1(proj1(proj1(proj2(proj2 B))))). }
split.
{ exact(YgpJ w x ev bs tx msg fence first key site args(path_mapped _ _ _ _ M Rw)Fr Ev(YgW y w bs tx msg fence first key(YeO y u w bs tx msg fence first Pass(Ya4 u w bs tx msg fence first eq_refl))Key)
(Yfg6 y u(strlit "oa")(strlit "originator")val _ ltac:(discriminate)Orig)Later Here). }
exact(YgTn w x ev bs pl rows n bo arr tx log builder msg fence first key site args(path_mapped _ _ _ _ M Rw)Fr Ev(Yis u w _ _ _ _ _ _ _ _ _ _ _ _ Iu eq_refl eq_refl eq_refl)
(Yfg6 y u(strlit "oa")(strlit "originator")val _ ltac:(discriminate)Orig)Later Here). }
exact Ready.
Qed.
Theorem YgpL input ctxt initial k(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot opcode h ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped h ->Yl h=Yl o ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YcB bs tx msg fence first o ev ->w2n YG<=w2n bs ->Yak bs tx ->lreach opcode h site x ->YN site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yb8 x z bs tx msg fence first/\
YdR z bs pl rows n bo arr tx log builder msg fence first/\Ygg z/\Yfx x z tx msg.
Proof.
intros D boot Visit U P M Eq B Loc Floor Order At Here En Call Time.
assert(Where:reached QG.entry_call boot site x)by(exact(Yn _ _ _ _ _ _ Visit(Yac _ _ _ _ At))).
destruct(YgpK input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Time)as(key&Key&Ix&Ax& ->).
exact(YgpH input ctxt initial k x z key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v
D Where Here U P(path_mapped _ _ _ _ M(Yac _ _ _ _ At))Ix Ax Key Floor Order En Call Time).
Qed.
End QbhM.
Module QbhN.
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
Import Qbe QPl QbYK QbhL QCd QbhM QbYL QbYM QOZ Qee QanQ Qb6 QbUD QiA Qd0 QT Qag QU QtI Qcc QzE Qan Qap QbU QaF QgB Qet QAK QQ QbS Qa6 Qab Qai QRa Qao QJ Qac Qah Qjq Qaa QN SiteTracker QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Definition YgpM:=Eval vm_compute in match first_mark_before_call move_mark(strlit "move_ether")Y3e with Some p=>p|None=>Skip end.
Local Example getter_move_checked:contextual_prefix_check(fun _=>false)move_mark YgTs Y3e=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgpN input ctxt initial k lower main start(h x:S)ev bs pl rows n bo arr tx log builder msg fence first site args key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->reached main start Y3e h ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,start))) ->w2n YG<=w2n bs ->Yak bs tx ->Ya h(strlit "originator")key ->mapped h ->YF h ev ->YH ev ->YdR h bs pl rows n bo arr tx log builder msg fence first ->Ycv bs tx msg fence first h key ->lreach Y3e h site x ->YN site(strlit "move_ether")args ->Ycv bs tx msg fence first x key.
Proof.
intros D boot Sys Hit U P Time Floor Order Orig M Ev Fr Ih Key At Here.
set(R:=fun u:S=>YdR u bs pl rows n bo arr tx log builder msg fence first/\Ycv bs tx msg fence first u key).
assert(Move:forall s t:S,Yl t=Yl s ->R s ->R t).
{ intros s t E(Ix&K);exact(conj(Yis s t _ _ _ _ _ _ _ _ _ _ _ _ Ix(f_equal(@Yy _)E)(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E))
(YgW s t bs tx msg fence first key(Ya4 s t bs tx msg fence first E)K)). }
assert(Ek:keeps_key(strlit "ev")Ymw Y3e=true)by(vm_compute;reflexivity).
assert(Calls:YlF Y3e h R YgTs).
{ intros q u f argv p ls rt Path H Name En z v Run Pre.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Path))as Mu.
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Ek Path))Ev)as Eu.
apply(Move z(Yl z)eq_refl).
pose proof(Move(Yl u)u eq_refl Pre)as Pu.
apply orb_true_iff in Name as[Other|W].
2:{ apply Ymj in W.
assert(Get:f=strlit "get_account").
{ destruct W as[<-|[<-|[<-|[]]]];[exfalso|exfalso|reflexivity];refine(YmK _ _ _ _ _ _ _ Path H);vm_compute;reflexivity. }
subst f.
assert(Args:argv=[Var Local(strlit "originator")]).
{ pose proof(YfF _ _ _ _ _ _ Path H)as Arg;destruct Arg as[<-|[<-|[]]];reflexivity. }
subst argv.
assert(Au:Ya u(strlit "originator")key).
{ unfold Ya;rewrite(YiR(strlit "originator")Y3e h q u ltac:(vm_compute;reflexivity)Path);exact Orig. }
pose proof(Yn _ _ _ _ _ _ Hit(Yac _ _ _ _ Path))as Visit.
pose proof(YeU _ _ _ _ _ _ _ _ _ Visit H En)as Into.
assert(Bound:lower<=clock z).
{ destruct(evaluate(main,start))as[r last]eqn:E.
exact(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ Into E Run)). }
destruct(YgpH input ctxt initial k u z key lower bs pl rows n bo arr tx log builder msg fence first q p ls rt v
D(Yn _ _ _ _ _ _ Sys Visit)H U P Mu(proj1 Pu)Au(proj2 Pu)Floor Order En Run Bound)as(Pass&Iz&_).
exact(conj Iz(YgW u z bs tx msg fence first key Pass(proj2 Pu))). }
enough(O:Yln u z)by(exact(conj(YgTm u z bs pl rows n bo arr tx log builder msg fence first O(proj1 Pu))
(YgpI u z bs tx msg fence first key O(proj2 Pu)))).
apply orb_true_iff in Other as[Std|Mask].
2:{ apply bool_decide_spec in Mask;subst f.
exact(YWb u ev(strlit "to_address_masked")argv 0 p ls rt _ z eq_refl Mu Fr Eu En Run Logic.I). }
apply orb_true_iff in Std as[Read|Gas].
- destruct En as(vs&_&Lk&_);rewrite(proj1 Mu)in Lk.
pose proof(YbV 8 f Read vs p ls rt Lk(set_locals ls(dec_clock u))z _(proj1 Mu)Run)as Eq.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(conj(f_equal snd Eq)(conj Dom(conj B _)));intros;now rewrite(f_equal fst Eq:memory z=memory u).
- exact(Y4s u z ev f argv p ls rt _ Mu Fr Eu Gas En Run Logic.I). }
destruct(Yyn move_mark(strlit "move_ether")Y3e
YgpM h x site args eq_refl At Here)as(mid&Prefix&Rest).
pose proof(Ydtl _ h R(fun _=>false)move_mark YgTs _ _ _ _(proj1 M)ltac:(intros p Bad;discriminate)Calls Prefix getter_move_checked(lr0 _ _) (Move h(Yl h)eq_refl(conj Ih Key)))as Ready.
unfold YgpM in Rest.
apply YeD in Rest;destruct Rest as[[->_]|[Branch|(z&_&Later)]].
- contradiction.
- destruct(QRa.call_leaf _ _ _ _ _ _ Branch Logic.I)as(-> & ->).
exact(proj2(Move(Yl mid)mid eq_refl Ready)).
- exfalso;refine(YmK _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity.
Qed.
End QbhN.
Module QOi.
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
Import Qjt Q9o Qhe QXT QDc QbYK QbXn QCd QbhM QbYU QbYV QbYM QbhN Qee Qb6 QiA Qd0 QT Qag QU Qcc Qan QZ QaF Qm5 QQ QbS Qa6 QbO Qab Qai Qao QJ Qac Qaa QN QdC SiteTracker QG Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Lemma YgpO input ctxt initial k(x z:S)key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot site x ->YN site(strlit "get_account")[Var Local(strlit "originator")] ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped x ->Ybv x bs pl rows n bo arr tx log builder msg fence first ->Ya x(strlit "originator")key ->Ycv bs tx msg fence first x key ->w2n YG<=w2n bs ->QJ.entry_call x(strlit "get_account")[Var Local(strlit "originator")]body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ybv z bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D boot Visit Here U P M I Orig Key Floor En Call Time.
destruct Key as[Sep|Key].
{ exact(YgUC input ctxt initial k x z key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v
D Visit Here U P M I Orig Sep Floor En Call Time). }
pose proof(YeU _ _ _ _ _ _ _ _ _ Visit Here En)as Into.
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Orig;rewrite Orig in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
exact(proj1(YZd input ctxt initial k c z key lower bs pl rows n bo arr tx log builder msg fence first v
D Into U P(Yel x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl I)eq_refl(Yca x c bs tx msg fence first key(Ya4 x c bs tx msg fence first eq_refl)Key)Floor Call Time)).
Qed.
Theorem YgpP input ctxt initial k main start(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->reached main start opcode h ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped h ->Yl h=Yl o ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YcB bs tx msg fence first o ev ->w2n YG<=w2n bs ->Yak bs tx ->lower<=clock(snd(evaluate(main,start))) ->Ybv h bs pl rows n bo arr tx log builder msg fence first ->lreach opcode h site x ->YN site(strlit "move_ether")args ->Ybv x bs pl rows n bo arr tx log builder msg fence first/\
exists key,Ya x(strlit "originator")key/\Ycv bs tx msg fence first x key/\
Ya x(strlit "beneficiary")(ev+n2w 240)%w/\YcL bs(ev+n2w 240)%w/\
args=[Var Local(strlit "originator");Var Local(strlit "beneficiary");Var Local(strlit "bal")].
Proof.
intros D boot Sys Hit U P M Eq B Loc Floor Order Time Init At Here.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Visit.
destruct(YaN _ _ _(proj1 B))as((Fr&_) &_).
assert(Sep:YcL bs(ev+n2w 240)%w).
{ destruct Fr as(Pf&Rf&_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Early:forall q u,lreach opcode h q u ->lower<=clock u).
{ intros q u Trail.
pose proof(Yn _ _ _ _ _ _ Hit(Yac _ _ _ _ Trail))as T.
destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(q,u))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Ya6 _ _ _ _ _ _ _ _ T R E)(evaluate_clock _ _ _ _ E))). }
split.
2:{ destruct(Ygjj input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args _ lower
D Visit U P M Eq B Loc Floor Order At Here(or_intror(or_introl eq_refl)) (Early _ _ At))as(y&key&My&Iy&Addr&Orig&Ky&Path&Next).
assert(Ey:YF y ev).
{ unfold YF;rewrite(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YvW Path)).
exact(proj1(proj1(proj1(proj2(proj2 B))))). }
pose proof(YgpN input ctxt initial k lower main start y x ev bs pl rows n bo arr tx log builder msg fence first site args key
D Sys(Yn _ _ _ _ _ _ Hit Path)U P Time Floor Order Orig My Ey Fr Iy Ky Next Here)as Key.
exists key;refine(conj _(conj Key(conj _(conj Sep _)))).
- unfold Ya;rewrite(YiR(strlit "originator")Y3e y site x ltac:(vm_compute;reflexivity)Next);exact Orig.
- unfold Ya;rewrite(YiR(strlit "beneficiary")Y3e y site x ltac:(vm_compute;reflexivity)Next);exact Addr.
- pose proof(YfF _ _ _ _ _ _ At Here)as Arg.
destruct Arg as[<-|[]];reflexivity. }
refine(YgTw h x ev bs pl rows n bo arr tx log builder msg fence first site args M(proj1(proj1(proj1(proj2(proj2 B)))))Fr Init _ At Here).
clear At Here x site args.
intros site x f args body ls rt z v At Here Name En Call Tables.
pose proof(Yac _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
assert(Bound:lower<=clock z).
{ destruct(evaluate(main,start))as[r last]eqn:R.
exact(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Hit Into)R Call)). }
destruct Name as[<-|[<-|[<-|[]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
exact(YgUB x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z Mx Bx Floor Addr En Call Tables).
- destruct(YTw h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(_&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
exact(YgU8 input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Sep eq_refl(Yel x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)).
- destruct(YgpK input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key&Key&_&Ax& ->).
exact(YgpO input ctxt initial k x z key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v
D(Yn _ _ _ _ _ _ Visit Atx)Here U P Mx Tables Ax Key Floor En Call Bound).
Qed.
End QOi.
Module QbhO.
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
Import QaA QbYa QbXW QCu Qb6 Qbbb QZl QT QU Qan Qaj QOL QQ QbS Qab Qai QJ QiI QnS Qaa QaI QNe QN Qaq QG QaQ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YgpQ input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->Yao s bs pl rows n bo arr tx log builder msg fence first ->YgUI bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YR guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(Q:=YgUI bs pl rows n bo arr tx log builder msg fence first).
pose proof(@YgUK HostMemory.HostMemory bs pl rows n bo arr tx log builder msg fence first)as Join.
refine(proj2(Y8w bs pl rows n bo arr tx log builder msg fence first(Yi guestFn_get_account_optional)s Ms(Q s)_ _ _ _ s t key ret(reached_root _ _)RM Kp Kb Ka Run(YgUJ bs pl rows n bo arr tx log builder msg fence first s s RM eq_refl))).
- intros x y R E I;exact(Join s x y I(YgUJ bs pl rows n bo arr tx log builder msg fence first x y R E)).
- intros x y addr R T Mx _ A Mark I.
exact(Join s x y I(conj T(YgRN x y bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" addr R T(or_introl eq_refl) (or_introl eq_refl)Mx A Mark))).
- intros x y addr v R T Mx _ _ Mark I.
exact(Join s x y I(conj T(YgRO x y bs pl rows n bo arr tx log builder msg fence first v R T Mx Mark))).
- intros x y rv AtW Rm Read I.
pose proof(Qaa.Yn _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(Yxk input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
pose proof(YgUL bs pl rows n bo arr tx log builder msg fence first x y hp Rm(YVD input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv
D Where U P ltac:(lia)Rm Sponge Nib Before Read)H Dom Be Keep)as Change.
exact(conj(proj1 Change)(Join s x y I Change)).
Qed.
Theorem YgpR input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start(Yi guestFn_get_account_optional)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->forall key,Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->Yao s bs pl rows n bo arr tx log builder msg fence first ->YrT s t bs tx msg fence first.
Proof.
intros D start Visit U P Run Time Sponge key Kp Kb Ka RM X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij s bs tx msg fence first base X RM RX)as Tables.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
destruct(resident_layout input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Run Time Sponge key Kp Kb Ka RM O Tables BsR TxR MsgR P88)as(Post&Own&Keep).
split;[exact(YdY t bs tx msg fence first O X(fun ptr len I=>or_intror I)Own)|].
intros b len I After a Word;apply Keep;split.
- pose proof RX as(_&_&_&_&_&_&_&BT&TF&FM&_);unfold YB in Word;lia.
- exists b,len;exact(conj(or_intror I)Word).
Qed.
End QbhO.
Module QbhP.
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
Import Qjh QbXY QbXV Qhe Qbef QbXU QCu QbhO QKp QT QU Qax Qan Qco QbL Qvc QbS Qfl Qai QfE Qaf QJ Qah Qcn Qaa QN QdC QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YgpS input ctxt initial k(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let getter:=Yi guestFn_get_account in
let Tables:=fun u:S=>Ybv u bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call boot getter s ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->Tables s ->Ya s(strlit "addr")ca ->Ycb s bs tx msg fence first ca ->w2n YG<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Tables t/\YrT s t bs tx msg fence first/\YgRG s t tx msg.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
set(R:=fun u:S=>Tables u/\YrT s u bs tx msg fence first/\YgRG s u tx msg).
refine(YMa input ctxt initial k getter s s t ret R D Site(reached_root _ _)(conj I(conj(YvM s s bs tx msg fence first eq_refl)(YgRI s s tx msg eq_refl)))_ _ _ _ Call).
- intros u w Frame(L&Own&Msg).
split;[exact(Yel u w bs pl rows n bo arr tx log builder msg fence first(f_equal Yy Frame)(f_equal memaddrs Frame)(f_equal be Frame)L)|].
exact(conj(Yqg s u w bs tx msg fence first Own(YvM u w bs tx msg fence first Frame))
(YgRH s u w tx msg Msg(YgRI u w tx msg Frame))).
- intros u(((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next((Live&Indexes&Ord&Links) &Own&Msg)F.
pose proof(Yse u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord Links F)as Post.
split;[exact Post|split;[exact(Yqg s u w bs tx msg fence first Own(Yxy u w bs tx msg fence first hp next F))|]].
destruct F as[Before _ _ _ _ _ Dom Byte Keep].
exact(YgRH s u w tx msg Msg(YgRK u w bs pl rows n bo arr tx log builder msg fence first hp Live(proj1 Post)Before Dom Byte(fun a _=>Keep a))).
- intros en last rv At Fr Ad(L&Own&Msg)Opt.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(Qaa.Yn _ _ _ _ _ _ Site At)as Visit.
destruct(Ylf en bs tx msg fence first ca(Yca s en _ _ _ _ _ _(fun X V=>proj1(Own X V))Key)
(proj1(proj2 L)))as(Tx&Bl).
destruct(Ygi9 input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first ca
D Visit U P ltac:(lia)L Floor(Ad ca Addr)Tx Bl Opt)as(New&Words).
split;[exact New|split].
+exact(Yqg s en last bs tx msg fence first Own(YgpR input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor ca Tx Bl(Ad ca Addr)(proj1 L))).
+exact(YgRH s en last tx msg Msg(proj2(YgpQ input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Opt ltac:(lia)Floor ca Tx Bl(Ad ca Addr)(proj1 L)))).
Qed.
Local Abbreviation account:=(Yi guestFn_get_account).
Local Example account_heap_checked:YjY[]account=true/\Yhm account=true/\
excludes_site Yl1 Ymb account=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YgpT input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
reached QG.entry_call start account s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->Ya s(strlit "addr")key ->Ycb s bs tx msg fence first key ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->Ybv t bs pl rows n bo arr tx log builder msg fence first/\
YLu s t bs tx msg fence first.
Proof.
intros D start At U P Run Time Floor Addr Range Tables.
destruct(YgpS input ctxt initial k s t key lower bs pl rows n bo arr tx log builder msg fence first ret
D At U P Tables Addr Range Floor Run Time)as(Post&Own&Frame).
split;[exact Post|split;[|exact Own]].
destruct Tables as(R&Ix&_&Links).
destruct R as(hp&_&_&_&H&_&Hi&_).
destruct account_heap_checked as(Marks&Pure&No).
pose proof(YP _ start(evaluate_decls_functions _ guestAst initial D)_ _ At)as C.
destruct(Yhw account s t(w2n hp)ret C Marks Pure No(ex_intro _ hp(conj H(conj(N.le_refl _)Hi)))Run)as(top&Pt&Le&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Y5e s t tx msg hp top H Pt Le Dom Byte(marked_links s tx Links)Frame).
Qed.
End QbhP.
Module QbhQ.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaA QbXY QbXV Qhe QbXX QZk QCu Qb6 QKp QXe QY QT QFQ QFt QU QNo QaD QQ QgH QQ2 Qab Qbs QJ QeI Qah Qb9 QiI Qi5 Q0V QaI QTW Qas QnQ QaQ Qae Qea QlH QaW Qcp.
Open Scope N_scope.
Import panProps.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Theorem YgpU {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R s ->YbZ s bs tx ->Yb1 s tx ->
(forall spec,List.In spec tx_rows ->Yf1 s tx spec) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->reached commit en jset s ->Ya en(strlit "addr")ca ->Ycb s bs tx msg fence first ca ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->YLu s t bs tx msg fence first.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Addr NewKey Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Block&Ts&_).
destruct(YyK en s tx(proj1 Map)Visit Ts)as(tab&key&value&_&Field&T&K&V).
destruct(YDE jset s s t hp log tab key value ret(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)as(z&last&rv&stop&count&At&Eval&End&_&Tab&Key&Value&Align&Span&_&Names&Domain&Byte&Write).
assert(Stop:Yo z stop)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z/\YbZ z bs tx).
{ apply(Yfui s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YJ).
{ left;left;unfold Ybq;right;right;right;left;right;split;reflexivity. }
destruct(YTZ s z bs pl rows n bo arr tx log builder msg fence first
hp stop log YJ Tables Ptr Stop(proj1 Span)Own After Domain Byte(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells&RowFrame).
assert(Slot:Yj z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(YyY z bs pl rows n bo arr tx log builder msg fence first
account_row tab(proj1 Layout)Member Slot)as(h&row&Hp&Hi&Address&RowBinding&Ready&Apart).
unfold Yo in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
pose proof(Yx8 en s ca(proj1 Map)Addr Visit)as Exact.
change(FLOOKUP(locals s)(strlit "key")=Some(ValWord ca))in Exact.
assert(EqKey:key=ca)by(unfold Ya in K;rewrite Exact in K;now injection K).
subst key.
assert(Pass:Yb8 s z bs tx msg fence first).
{ intros X RX;refine(proj1(YgUT s z bs pl rows n bo arr tx log builder msg fence first
hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _ X RX)).
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
pose proof(YgVr z bs tx msg fence first ca account_row stop row(Yca s z _ _ _ _ _ _ Pass NewKey)Member eq_refl Slot Stop Ready)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaP z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))as(h&current&H&Current&Linked).
change(Yj z tx 16=Word(Yx current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Ya8 z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
split.
{ pose proof(YeZC z last bs pl rows n bo arr tx log builder msg fence first
transaction_fields account_row row stop ca value rv(proj1 Layout)Member Slot Row Stop Align Hi
Query MapZ Tab Key Value Eval)as TablesLast.
destruct(YoX z last stop rv MapZ Stop Align Hi Eval)as(_&top&Pt&_&Le).
refine(YGa s z t tx msg _(YGa z last t tx msg _(YMv last t tx msg(f_equal(@Yy F)End)(f_equal(@memaddrs 64 F)End)(f_equal(@be 64 F)End)))).
+refine(Y5e s z tx msg hp stop Ptr Stop(proj1 Span)Domain Byte(marked_links s tx Links)_).
exact(YgRP s z bs pl rows n bo arr tx log builder msg fence first hp log YJ
Tables(proj1 Layout)Ptr Own After Domain Byte(fun a Low Outside=>Write a(or_introl Low)ltac:(lia))).
+destruct(evaluate_invariants _ _ _ _ Eval)as(D&_&B&_).
refine(Y5e z last tx msg stop top Stop Pt(proj1 Le)D B(marked_links z tx(fun spec I=>RowFrame spec I(Links spec I)))_).
exact(YgRQ z last bs pl rows n bo arr tx log builder msg fence first account_row _ ca value rv(proj1 Layout)TablesLast Member ltac:(discriminate)ltac:(discriminate)Slot MapZ Tab Key Value Eval).
}
refine(Yqg s z t bs tx msg fence first _(Yqg z last t bs tx msg fence first _(YvM last t _ _ _ _ _ End))).
- refine(YgUT s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _).
+rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+rewrite Names,!FLOOKUP_UPDATE;reflexivity.
+intros addr Low Away;exact(Write addr(or_introl Low)Away).
- intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yij z bs tx msg fence first base X(proj1 Layout)RX)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:Yf2p z(Yx row)ca)by(exists stop,row;exact(conj Stop(conj eq_refl(conj Row Query)))).
destruct(Yf2s z last bs tx msg fence first account_row(Yx row)ca value rv
O BsR TxR MsgR MapZ Group Member Q Slot Tab Key Value Eval)as(Post&Keep&_).
split;[exact(YdY last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)|].
intros ptr len I _ p W;exact(Keep ptr len p(or_intror I)W).
Qed.
End QbhQ.
Module QbhR.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbe QbYg QbYj Qhe QbhQ Qbed Qbec QbYX QKp QT QCZ QU QaD QQ Qa6 Qab QHS QJ QeI Qac Qah Qew QbLo QbLn QaI QN QdC Qaz Qbv QaQ Qea QlH QaW QCI QbLq.
Open Scope N_scope.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yh(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yh(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yh arithmetic_reader.
Theorem YgpV {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yao st bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R en ->YbZ en bs tx ->Yb1 en tx ->
(forall spec,List.In spec tx_rows ->Yf1 en tx spec) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->Ya en(strlit "addr")ca ->Ycb en bs tx msg fence first ca ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->YLu en t bs tx msg fence first.
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\YbZ st bs tx/\Yb1 st tx/\
(forall spec,List.In spec tx_rows ->Yf1 st tx spec) /\
YLu en st bs tx msg fence first).
assert(Same:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Cov).
refine(conj(YzR u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables)
(conj(YEz u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data))
(conj _(conj _(YDK en u v bs tx msg fence first Cov(YuW u v bs tx msg fence first Data Dom Byte)))))).
- apply(YhK u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
- intros spec Member;exact(YBi u v tx spec Data Dom Byte(Linked spec Member)). }
assert(Writers:Yxj commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yl u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Cov).
pose proof(Ym9 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof(Yca en u bs tx msg fence first ca(fun X V=>proj1(proj2 Cov X V))CK)as Held.
destruct(Ygi4 en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr Held Eval)as(New&NewIndexes&NewOrder&NewLinks&_).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(YDK en u v bs tx msg fence first Cov _))))).
exact(YgpU en u v bs pl rows n bo arr tx log builder msg fence first value ca
Map Tables Indexes Ordered Linked Before After J C Visit Addr Held Eval).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y39 u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yl v)eq_refl eq_refl eq_refl).
refine(conj New(conj NewIndexes(conj NewOrder(conj NewLinks(YDK en u v bs tx msg fence first Cov _))))).
exact(YgUZ u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval). }
destruct(Y0o en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(YuW en en bs tx msg fence first eq_refl eq_refl eq_refl))))))as(_&_&_&_&Cov);exact Cov.
Qed.
Local Abbreviation move_body:= (Yi guestFn_move_ether).
Local Abbreviation copy_body:= (Yi guestFn_acct_copy).
Import Parameters.
Theorem YgpW {F}(en z t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sender recipient ret:let R:=fun s=>Ybv s bs pl rows n bo arr tx log builder msg fence first in
mapped en ->R z ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(YoB tx sender \/Ycb z bs tx msg fence first sender) ->
(YoB tx recipient \/Ycb z bs tx msg fence first recipient) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->reached move_body en commit z ->evaluate(commit,z)=(Some(panSem.Return ret),t) ->R t/\YLu z t bs tx msg fence first.
Proof.
intros R Map Live Sender Recipient SenderRange RecipientRange Order Buffer Before After Log Cap Entered Run.
pose proof(path_mapped _ _ _ _ Map Entered)as Ms.
destruct Live as(Layout&Indexes&Floor&Links).
pose proof(Ym9 en z move_body commit(or_intror(or_intror eq_refl))(proj1 Map)Entered)as Bind.
assert(B:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Buffer|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
assert(J:FLOOKUP(globals z)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals z)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(Case:exists key,Ya z(strlit "addr")key/\
(YoB tx key \/Ycb z bs tx msg fence first key)).
{ destruct(YNd en z sender recipient(proj1 Map)Sender Recipient Entered)as[From|To].
- exists sender;auto.
- exists recipient;auto. }
destruct Case as(key&Addr& [Sep|Own]).
- destruct(YgUE z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as(New&NewIndexes&NewFloor&NewLinks&High&Message).
pose proof(YgUc z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Sep Run)as Step.
split;[exact(conj New(conj NewIndexes(conj NewFloor NewLinks)))|].
exact Step.
- destruct(Ygi5 z t bs pl rows n bo arr tx log builder msg fence first
ret key Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run)as(New&NewIndexes&NewFloor&NewLinks&Keep&High&Message).
split;[exact(conj New(conj NewIndexes(conj NewFloor NewLinks)))|].
exact(YgpV z t bs pl rows n bo arr tx log builder msg fence first ret key
Ms Layout Indexes Floor Links Order B Before After J C Addr Own Run).
Qed.
End QbhR.
Module QbhS.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbXY QbYb QbXV QbhP Qhe QbhR Qbf3 QbXU QbYf QCu Qb6 QKp QT QCZ QU QcR Qan Qaj Qvc Qm5 QaD QQ QbS Qa6 Qfb QbM0 Qab Qai QdT Qaf QJ Qaa QN QdC QG Qaz Qbv Qam Q1Y.
Open Scope N_scope.
Local Abbreviation move:= (Yi guestFn_move_ether).
Local Abbreviation get:= (strlit "get_account").
Local Abbreviation account:= (Yi guestFn_get_account).
Local Example get_declaration:FLOOKUP Yh get=Some([(strlit "addr",One)],(account,One)) /\YeH get=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Theorem YgpX input ctxt initial k en fin value lower
bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in
let R:=fun s=>Ybv s bs pl rows n bo arr tx log builder msg fence first in
reached QG.entry_call start move en ->R en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(move,en)=(Some(panSem.Return value),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->
(YcL bs sender \/Ycb en bs tx msg fence first sender) ->
(YcL bs recipient \/Ycb en bs tx msg fence first recipient) ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)) ->R fin/\YLu en fin bs tx msg fence first.
Proof.
intros D start R Root Live Releases Saved Whole Low Sponge Sender Recipient SenderRange RecipientRange
Order Buffer Before After Log Cap.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))initial D)]).
pose proof(path_mapped _ _ _ _ Map Root)as M.
set(P:=fun x=>R x/\ YLu en x bs tx msg fence first).
assert(Range:forall addr,YcL bs addr ->YoB tx addr).
{ pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&Al&Max&BsTx&_).
intros addr[Older|Upper];[left;lia|right;exact Upper]. }
apply(Yfvf en fin P value M(conj Live(YuW en en bs tx msg fence first eq_refl eq_refl eq_refl)));[| | | | |exact Whole].
- intros x y Same Domain Byte(Tables&Word);split.
+exact(Yel x y bs pl rows n bo arr tx log builder msg fence first Same Domain Byte Tables).
+exact(YDK en x y bs tx msg fence first Word(YuW x y bs tx msg fence first Same Domain Byte)).
- intros x((Tables&_) &_);destruct Tables as(hp&old&fresh&warm&Ptr&Al&Max&_);exists hp;auto.
- intros x y hp top Mx My((Tables&Idx&Floor&Links) &Word)Frame Upper _ _;split.
+exact(Yse x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame).
+pose proof(Yse x y bs pl rows n bo arr tx log builder msg fence first hp top Tables Idx Floor Links Frame)as Post.
refine(YDK en x y bs tx msg fence first Word(conj _(Yxy x y bs tx msg fence first hp top Frame))).
destruct Frame as[Ptr Pt Al Span _ _ Dom Byte Old].
refine(Y5e x y tx msg hp top Ptr Pt(proj1 Span)Dom Byte(marked_links x tx Links)_).
exact(YgRK x y bs pl rows n bo arr tx log builder msg fence first hp Tables(proj1 Post)Ptr Dom Byte(fun a _=>Old a)).
- intros site args Here x body ls rt r y At(Tables&Word)Enter Run Flow.
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YcD x y get args body ls rt r C(proj2 get_declaration)Enter Run Flow)as[v ->].
pose proof Enter as(vs&_&Lookup&_);pose proof(Yaj x _ _ _ _ _ _ _ _ C(proj1 get_declaration)Lookup)as ->.
set(z:=set_locals ls(dec_clock x))in*.
pose proof(YbN _ _ _ _ _ _ _ _ _ At Here Enter)as Seen.
pose proof(Yn _ _ _ _ _ _ Root Seen)as Visit.
pose proof(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ Seen Whole Run))as Time.
pose proof(Yel x z bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tz.
assert(Oz:Yb8 en z bs tx msg fence first).
{ intros X V;exact(Ya4 x z _ _ _ _ _ eq_refl X(proj1(proj2 Word X V))). }
assert(Case:exists key,Ya z(strlit "addr")key/\
(YcL bs key \/Ycb z bs tx msg fence first key)).
{ destruct(YRG en z sender recipient(proj1 M)Seen Sender Recipient)as[From|To].
- exists sender;split;[exact From|].
destruct SenderRange as[K|K];[now left|right;exact(Yca en z _ _ _ _ _ _ Oz K)].
- exists recipient;split;[exact To|].
destruct RecipientRange as[K|K];[now left|right;exact(Yca en z _ _ _ _ _ _ Oz K)]. }
destruct Case as(key&Addr&Safe).
assert(Out:R y/\YLu z y bs tx msg fence first).
{ destruct Safe as[K|K].
- split.
+exact(proj1(Y0x input ctxt initial k z y key lower bs pl rows n bo arr tx log builder msg fence first v
D Visit Releases Saved Tz Addr K Sponge Run Time)).
+exact(conj(YgUQ input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz)
(YgUY input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz)).
- exact(YgpT input ctxt initial k z y v lower bs pl rows n bo arr tx log builder msg fence first key
D Visit Releases Saved Run Time Sponge Addr K Tz). }
exact(conj(proj1 Out)(YDK en x y bs tx msg fence first Word(YDK x z y bs tx msg fence first(YuW x z bs tx msg fence first eq_refl eq_refl eq_refl)(proj2 Out)))).
- intros u last rv Seen(Ready&Word)Run.
assert(Lift:forall key,YcL bs key \/Ycb en bs tx msg fence first key ->YoB tx key \/Ycb u bs tx msg fence first key).
{ intros key[K|K];[left;exact(Range key K)|right;exact(Yca en u _ _ _ _ _ _(fun X V=>proj1(proj2 Word X V))K)]. }
destruct(YgpW en u last bs pl rows n bo arr tx log builder msg fence first sender recipient rv M Ready
Sender Recipient(Lift _ SenderRange) (Lift _ RecipientRange)Order Buffer Before After Log Cap Seen Run)as(New&Upper).
exact(conj New(YDK en u last bs tx msg fence first Word Upper)).
Qed.
End QbhS.
Module QbhT.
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
Import QEy Qjt QIx Qbf7 QCd QOM QOi Qee QbhS Qb6 QKp QiA QgK QeH Qcs QT Qag QU Qav Qan QaJ QZ QaT Qaj Qa7 Qm5 QaD QxR Qb7 Qbi QQ Qa6 Qn5 Qab Qai Qc9 Qaf Qao Qts QJ Qac Qah Qaa QN Qaq QdC SiteTracker QG Qaz Qbv QaW.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters.
Import SourceSemantics.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Local Abbreviation move:= (Yi guestFn_move_ether).
Theorem YgpY input ctxt s0 k lower en v t bs pl rows n bo arr tx log builder msg fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start move en ->evaluate(move,en)=(Some(panSem.Return v),t) ->lower<=clock t ->Ybv en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Ya en(strlit "sender")sender ->Ya en(strlit "recipient")recipient ->Ycv bs tx msg fence first en sender ->YcL bs recipient ->Ygg t/\Ybv t bs pl rows n bo arr tx log builder msg fence first/\YLu en t bs tx msg fence first/\Yfx en t tx msg/\
(forall p,scratchStart<=w2n p ->YST move en p ->memory t p=memory en p).
Proof.
intros D start U P Pro Whole Cut Live Journal Sender Recipient SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct ProofBatch0087.Qts.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q&st&Q&Init&Path).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YCy input ctxt s0 k st move en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yal _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YIc input ctxt s0 k st D Init)as(buf&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(YAU start st M(Yae _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlR;lia).
assert(Order:Yak block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yal _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yal _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbH)))by(rewrite(proj2(Yal _ _ CK _ _ _ _ C CapStable Path));exact Cap).
assert(Cell:YB msg 176(msg+n2w 32)%w).
{ unfold YB;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
destruct(Ygiv input ctxt s0 k en t v lower block pl rows n bo arr tx j builder msg fence first
sender recipient D Pro Live U P Whole Cut Sponge Sender Recipient SR(or_introl RR)Order Buf Before BeforeTx Log Cap0)as((Post&_&_&Fields) &_&High&Same).
split.
- destruct Post as(hp&_&_&_&H&A&L&BT&TF&FM&MF&FH&_).
exists hp;split;[exact H|split;[change(2701132496<=w2n block)in Sponge;unfold sourceBase;lia|auto]].
- destruct(YgpX input ctxt s0 k en t v lower block pl rows n bo arr tx j builder msg fence first
sender recipient D Pro Live U P Whole Cut Sponge Sender Recipient SR(or_introl RR)Order Buf Before BeforeTx Log Cap0)as(Tables&Cov).
split;[exact Tables|split;[exact Cov|split;[|exact High]]].
split;[exact(Same _ Cell)|intros _;split;apply Fields;cbn[QaW.tx_rows List.In];tauto].
Qed.
Theorem YgpZ input ctxt initial k main start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->reached main start opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "move_ether")args ->QJ.entry_call x(strlit "move_ether")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ygg z/\Ybv z bs pl rows n bo arr tx log builder msg fence first/\YLu x z bs tx msg fence first/\Yfx x z tx msg/\
(forall p,scratchStart<=w2n p ->YST body(set_locals ls(dec_clock x))p ->memory z p=memory x p).
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yel s h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)as Ih.
destruct(YgpP input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower
D Sys Hit U P Mh Eq(Ygc s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Loc Floor Order Time Ih At Here)as(Ix&key&Sender&SR&Recipient&RR& ->).
pose proof(Yac _ _ _ _ At)as Path.
pose proof(path_mapped _ _ _ _ Mh Path)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Path Here En)as Into.
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ assert(Keep:keeps_key(strlit "journal")Ydm opcode=true)by(vm_compute;reflexivity).
rewrite(proj2(Yal _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 Mh)Keep Path)).
exact(eq_trans(f_equal(fun st=>FLOOKUP(globals st)(strlit "journal"))Eq)Journal). }
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Sender,Recipient;rewrite Sender,Recipient in Read.
destruct(FLOOKUP(locals x)(strlit "bal"))as[amount|]eqn:A in Read;[injection Read as<-|discriminate].
assert(Fn:FLOOKUP Yh(strlit "move_ether")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yi guestFn_move_ether,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))as Visit.
destruct(YgpY input ctxt initial k lower y v z bs pl rows n bo arr tx log builder msg fence first key(ev+n2w 240)%w
D U P Visit Call Bound(Yel x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Ix)Jx eq_refl eq_refl(YgW x y bs tx msg fence first key(Ya4 x y bs tx msg fence first eq_refl)SR)RR)as(Range&Tables&Cov&Records&High).
exact(conj Range(conj Tables(conj(YDK x y z bs tx msg fence first(YuW x y bs tx msg fence first eq_refl eq_refl eq_refl)Cov)
(conj(YgG x y z tx msg(Ygw x y tx msg eq_refl)Records)High)))).
Qed.
End QbhT.
Module QbhU.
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
Import Qjh QbI Qhe QHV Qee Qbf5 QT QU QgB QQ QbS Qn5 Qc5 Qaf QOQ QJ QgG QnS QN Qqq QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem Ygpa input ctxt s0 k s t ret addr bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_get_account)s ->mapped s ->YdR s bs pl rows n bo arr tx log builder msg fence first ->forall key,Ycv bs tx msg fence first s key ->Ya s(strlit "addr")key ->scratchStart<=w2n addr ->YST(Yi guestFn_get_account)s addr ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros D start Root M Tbl key Range Ka Floor Witness Run.
assert(C:panSem.code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C _ _ Root)as Cs.
destruct(Yd9T input ctxt s0 k s t ret D Root Run)as(args&ls&result&z&A&L&Get&HighK).
pose proof Run as Run1;rewrite Yv1 in Run1.
assert(R0:reached(Yi guestFn_get_account)s(DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"]
(Seq(If Yqz Ygj panLang.Skip)(panLang.Return(loc "a"))))s)by(rewrite<-Yv1;exact(reached_root _ _)).
destruct(YKa _ _ _ _ _ _ _ _ _ _ R0 Run1)as(vs&b&ls1&rt&v&mid&last&A1&L1&Visit&Get1&_&_&_).
rewrite A in A1;injection A1 as<-.
rewrite Cs,L in L1;injection L1 as Eb Els _;subst b ls1.
assert(Same:(Some(panSem.Return v),mid)=(Some(panSem.Return result),z))by(rewrite<-Get1,<-Get;reflexivity).
injection Same as<- <-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit Run Get)as Tz.
pose proof L as L0;destruct(Yd2 _ _ _ _ _ _ _ _ optional_decl_k L0)as(m0& -> &Lm&_).
assert(Em:m0=key).
{ cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ka;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Ka;rewrite Ka in A;injection A as E;exact(eq_sym E). }
subst m0.
assert(Key:Ya en(strlit "addr")key)by(unfold Ya,en;cbn[set_locals locals];exact Lm).
pose proof(Yis s en _ _ _ _ _ _ _ _ _ _ _ _ Tbl eq_refl eq_refl eq_refl)as Ren.
rewrite(HighK addr Floor).
destruct Range as[Sep|Own].
- assert(Mode:Yd6 en bs tx key).
{ destruct Sep as[Low|Hi];[exact(YoS en bs pl rows n bo arr tx log builder msg fence first _ Ren Low)|now left]. }
destruct(Yf5 en bs tx _(proj2(proj2 Ren))Mode)as(Tx&Bl).
exact(Yf5Z _ _ en mid key v addr bs pl rows n bo arr tx log builder msg fence first
M Visit(proj1 Ren)Tx Key Floor Witness Get).
- destruct(Ylf s bs tx msg fence first key Own(proj2(proj2 Tbl)))as(Tx&_).
exact(Ygit _ _ en mid key v addr bs pl rows n bo arr tx log builder msg fence first
M Visit(proj1 Ren) (YnK s en tx 8 20 key eq_refl Tx)Key Floor Witness Get).
Qed.
End QbhU.
Module QbhV.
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
Import Qjh Qjt Q9o QbYo QbYb QbYp QbXV QbhP Qhe QbXn QbhT QCd QbhM QbYU QbYO QbYs QbXf QbhU QOi Qee QbYq QbYr QbYf Qb6 QKp QiA QT QU Qan QaJ QZ Qm5 QgB QaN QQ QbS Qa6 QbO Qab Qai Qao QJ Qac Qah Qaa QN QdC SiteTracker QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem YJN input ctxt initial k main start(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->reached main start opcode h ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped start ->reached main start YA o ->eval o Yaq=Some(ValWord(n2w 255)) ->Yl h=Yl o ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->YcB bs tx msg fence first o ev ->w2n YG<=w2n bs ->Yak bs tx ->lower<=clock(snd(evaluate(main,start))) ->Ybv o bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->caller_path emit_mark YgTz x opcode h ->forall addr,YgRk ev rec l addr ->Ybv x bs pl rows n bo arr tx log builder msg fence first/\covered_step o x tx msg/\memory x addr=memory o addr.
Proof.
intros D boot Sys Hit U P Map Site Fetch Eq Bo Loc Floor Order Time Io Journal At addr Watch.
destruct(YgRl input ctxt initial k main start h o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P Site Eq Bo Time addr Watch)as(High&Place&Witness).
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(Ygc o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(Yel o h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Io)as Init.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Visit.
destruct(YaN _ _ _(proj1 B))as((Fr&_) &_).
assert(Sep:YcL bs(ev+n2w 240)%w).
{ destruct Fr as(Pf&Rf&_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Early:forall q u,lreach opcode h q u ->lower<=clock u).
{ intros q u Trail.
pose proof(Yn _ _ _ _ _ _ Hit(Yac _ _ _ _ Trail))as T.
destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(q,u))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Ya6 _ _ _ _ _ _ _ _ T R E)(evaluate_clock _ _ _ _ E))). }
enough(Both:Ybv x bs pl rows n bo arr tx log builder msg fence first/\covered_step h x tx msg/\memory x addr=memory h addr).
{ destruct Both as(Rx&Cov&Kept);split;[exact Rx|split].
- exact(YGa o h x tx msg(YMv o h tx msg(f_equal(@Yy _)Eq)
(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq))Cov).
- exact(eq_trans Kept(f_equal(fun u:S=>memory u addr)Eq)). }
refine(YgUl h x ev bs pl rows n bo arr tx log builder msg fence first addr M(proj1(proj1(proj1(proj2(proj2 B)))))Fr Init Place _ At).
clear At x.
intros site x f args body ls rt z v At Here Name En Call Tables.
pose proof(Yac _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
assert(Bound:lower<=clock z).
{ destruct(evaluate(main,start))as[r last]eqn:R.
exact(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Hit Into)R Call)). }
pose proof(Witness _ _ _ _ Into Call Bound)as Safe.
destruct Name as[<-|Name].
{ destruct(YgpZ input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_&T&Cov&_&Keep).
exact(conj T(conj(proj1 Cov) (Keep addr High Safe))). }
destruct Name as[<-|[<-|[<-|[]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
split;[exact(YgUB x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z Mx Bx Floor Addr En Call Tables)|].
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YgUn y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx(Ygc o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)eq_refl Call)as(_&Frame&Keep).
split;[|exact(Keep addr High)].
exact(YgUk x y z _ v bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl)Mx eq_refl Tables Call Frame).
- destruct(YTw h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(_&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
split.
+exact(YgU8 input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Sep eq_refl(Yel x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)).
+pose proof(Yel x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Ty.
assert(Mode:Yd6 y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(transfer_low_key y bs pl rows n bo arr tx log builder msg fence first _(proj1 Ty) (proj1(proj2 Ty))Low)|now left]. }
destruct(Yf5 y bs tx _(proj1(proj2 Ty))Mode)as(Tx&Bl).
destruct(YgUm input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Tx Bl eq_refl(proj1 Ty))as(_&Frame).
split;[|exact(YgUp y z v addr _ bs pl rows n bo arr tx log builder msg fence first
Mx(proj1 Ty)Tx eq_refl High Safe Call)].
exact(YgUk x y z _ v bs pl rows n bo arr tx log builder msg fence first(or_intror eq_refl)Mx eq_refl Tables Call Frame).
- destruct(YgpK input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key&Key&Ix&Ax& ->).
split.
+exact(YgpO input ctxt initial k x z key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v
D(Yn _ _ _ _ _ _ Visit Atx)Here U P Mx Tables Ax Key Floor En Call Bound).
+destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Ax;rewrite Ax in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
pose proof(Yel x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc.
assert(Cov:YLu c z bs tx msg fence first).
{ destruct Key as[K|K].
- exact(conj(YgUQ input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor eq_refl K Tc)
(YgUY input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor eq_refl K Tc)).
- exact(proj2(YgpT input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor eq_refl(Yca x c bs tx msg fence first key(Ya4 x c bs tx msg fence first eq_refl)K)Tc)). }
split;[exact(YGa x c z tx msg(YMv x c tx msg eq_refl eq_refl eq_refl)(proj1 Cov))|].
pose proof(Yis x c bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Ic.
exact(Ygpa input ctxt initial k c z v addr bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)Mx Ic key(YgW x c bs tx msg fence first key(Ya4 x c bs tx msg fence first eq_refl)Key)eq_refl High Safe Call).
Qed.
Theorem Ygpb input ctxt initial k main start(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->reached main start opcode h ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped start ->reached main start YA o ->eval o Yaq=Some(ValWord(n2w 255)) ->Yl h=Yl o ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->YcB bs tx msg fence first o ev ->w2n YG<=w2n bs ->Yak bs tx ->lower<=clock(snd(evaluate(main,start))) ->Ybv o bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->lreach opcode h site x ->YN site(strlit "emit_transfer_log")args ->forall addr,YgRj ev l addr ->covered_step o x tx msg/\memory x addr=memory o addr.
Proof.
intros D boot Sys Hit U P Map Site Fetch Eq Bo Loc Floor Order Time Io Journal At Here addr Watch.
exact(proj2(YJN input ctxt initial k main start h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P Map Site Fetch Eq Bo Loc Floor Order Time Io Journal(YCO h x site args At Here)addr(or_introl Watch))).
Qed.
End QbhV.
Module QbhW.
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
Import Qjt QIx QbXV QbYS QbXn QbhT QbhM QbYn QbXS QbXR QbXf Qb83 QbhV Qee QHf Qyq Qty Qar Qcs QY QT QDA Qan QaJ QfQ QaF QQ Qa6 QbO Qab Qai Qao QJ Qac Qaa QN QdC SiteTracker QG Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem Ygpc input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->List.In f(List.map strlit["move_ether";"emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YN site f args ->Ygg x ->Yfx s x tx msg ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ygg z/\Yfx s z tx msg) ->evaluate(YA,s)=(None,t) ->Yfx s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Writers Run.
refine(YgSD input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Floor Time _ Run).
intros h site f args x body ls rt v z Hit Eq[<-|Other]At Here Hx Rx En Call Bound.
2:{ exact(Writers h site f args x body ls rt v z Hit Eq Other At Here Hx Rx En Call Bound). }
destruct(YgpL input ctxt initial k h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D(Yn _ _ _ _ _ _ Sys Hit)U P(path_mapped _ _ _ _ M Hit)Eq(Ygc s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)Loc Floor Order At Here En Call Bound)as(_&_&Range&Records).
exact(conj Range(YgG s x z tx msg Rx Records)).
Qed.
Theorem Ygpd input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybv s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->List.In f(List.map strlit["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YN site f args ->Ygg x ->Yfx s x tx msg ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ygg z/\Yfx s z tx msg) ->evaluate(YA,s)=(None,t) ->Yfx s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Writers Run.
refine(Ygpc input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time _ Run).
intros h site f args x body ls rt v z Hit Eq[<-|Other]At Here Hx Rx En Call Bound.
2:{ exact(Writers h site f args x body ls rt v z Hit Eq Other At Here Hx Rx En Call Bound). }
destruct(YgpZ input ctxt initial k main start s h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Hit Eq At Here En Call Bound)as(Range&_&_&Records&_).
exact(conj Range(YgG s x z tx msg Rx Records)).
Qed.
Theorem Ygpe input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YrE msg tx s ->Yf9 s tx ->
(forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->List.In f(List.map strlit["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YN site f args ->Ygg x ->Yfx s x tx msg ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ygg z/\Yfx s z tx msg) ->evaluate(YA,s)=(None,t) ->Yfx s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links.
destruct(Y7y base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
exact(Ygpd input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Init Journal).
Qed.
Theorem Ygpf input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YrE msg tx s ->Yf9 s tx ->Ycu s ev rec ->YjO s bs tx msg fence first ev ->
(forall h site args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "htab_set")args ->Ygg x ->Yfx s x tx msg ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Ygg z/\Yfx s z tx msg) ->evaluate(YA,s)=(None,t) ->Yfx s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Packet Res Setter.
refine(Ygpe input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links _).
intros h site f args x body ls rt v z Hit Eq[<-|[<-|[]]]At Here Hx Rx En Call Bound.
2:{ exact(Setter h site args x body ls rt v z Hit Eq At Here Hx Rx En Call Bound). }
destruct(YaN _ _ _(proj1 B))as((Fr&_) &_).
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
assert(Msg:w2n msg+176<=w2n hp)by lia.
assert(Tx:w2n tx+72<=w2n hp)by lia.
pose proof(YgR9 s ev rec bs tx msg fence first hp Fr Packet Res Ptr Hi Msg Tx)as Seed.
destruct(Y7y base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
pose proof(Ygpb input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b site args lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time
Init Journal At Here)as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFZ s x ev l Slot(fun p Watch=>proj2(Prefix p Watch)))as Header.
destruct(proj1(Prefix _(or_introl eq_refl))hp Ptr)as(top&_&_&Words).
pose proof(YgRD s x ev tx msg hp rec Fr Packet Ptr Seed Header Words)as Live.
assert(G:globals h=globals s)by exact(f_equal(@globals 64 _)Eq).
assert(Eh:YF h ev)by(unfold YF;rewrite G;exact Ev).
assert(Ph:Yo h hp)by(unfold Yo;rewrite G;exact Ptr).
destruct(YgUj input ctxt initial k h x z hp ev tx msg site args body ls rt v D(Yn _ _ _ _ _ _ Sys Hit)Fr Eh Ph Hi Msg Tx At Here Hx Live En Call)as(Post&Keep).
exact(conj Post(YgG s x z tx msg Rx Keep)).
Qed.
Theorem Ygpg input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YrE msg tx s ->Yf9 s tx ->YjO s bs tx msg fence first ev ->
(forall h site args x,reached main start opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "htab_set")args ->Ygg x ->Yfx s x tx msg ->covered_step s x tx msg/\ (forall tab,Yj s ev 136=Word tab ->forall p,YxY s tab ev p ->memory x p=memory s p)) ->evaluate(YA,s)=(None,t) ->Yfx s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Prefix.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycu s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
refine(Ygpf input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Packet Log _).
intros h site args x body ls rt v z Hit Eq At Here Hx Rx En Call Bound.
destruct(YaN _ _ _(proj1 B))as((Fr&_) &_).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
assert(Msg:w2n msg+176<=w2n hp)by lia.
assert(Tx:w2n tx+72<=w2n hp)by lia.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(G:globals h=globals s)by exact(f_equal(@globals 64 _)Eq).
assert(Eh:YF h ev)by(unfold YF;rewrite G;exact Ev).
destruct(Prefix h site args x Hit Eq At Here Hx Rx)as(Cov&Cells).
destruct(YgU7 s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr Msg Tx Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(Post&Keep&_).
exact(conj Post(YgG s x z tx msg Rx Keep)).
Qed.
End QbhW.
Module QbhX.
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
Import Qjh Qjt Q9o QbYb QbhP Qhe QbXn QbhT QbhM QbYU QbYO QbYM QOi Qee QbYf QbYw QCu QbYx Qb6 QKp QiA QT QU Qan QaJ QZ Qm5 QgB QaN QQ QbS Qa6 QbO Qab Qai QJ Qac Qah Qkk Qaa QN Qaq QdC SiteTracker QG Qae Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem Y0g input ctxt initial k main start(h x o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->reached main start opcode h ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped start ->reached main start YA o ->eval o Yaq=Some(ValWord(n2w 255)) ->Yl h=Yl o ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->YcB bs tx msg fence first o ev ->w2n YG<=w2n bs ->Yak bs tx ->lower<=clock(snd(evaluate(main,start))) ->Ybv o bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->caller_path emit_mark YgTz x opcode h ->forall base len,Yev o ev base len ->forall p,YB base len p ->memory x p=memory o p.
Proof.
intros D boot Sys Hit U P Map Site Fetch Eq Bo Loc Floor Order Time Io Journal At base len Seg p Cell.
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(Ygc o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(Yel o h bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yy _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Io)as Init.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Visit.
destruct(YaN _ _ _(proj1 B))as((Fr&_) &_).
assert(Sep:YcL bs(ev+n2w 240)%w).
{ destruct Fr as(Pf&Rf&_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Early:forall q u,lreach opcode h q u ->lower<=clock u).
{ intros q u Trail.
pose proof(Yn _ _ _ _ _ _ Hit(Yac _ _ _ _ Trail))as T.
destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(q,u))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Ya6 _ _ _ _ _ _ _ _ T R E)(evaluate_clock _ _ _ _ E))). }
destruct(proj1(proj2(proj1(proj2 Bo))))as(owns&Rt&Res).
destruct(Res ev rec(or_introl eq_refl)base len Seg)as(I&Above).
enough(Step:YrT o x bs tx msg fence first)by exact(proj2(Step owns Rt)base len I Above p Cell).
clear I Above Cell Seg base len p Res owns Rt.
set(Pred:=fun u:S=>Ybv u bs pl rows n bo arr tx log builder msg fence first).
set(J:=fun u:S=>Pred u/\YrT o u bs tx msg fence first).
refine(proj2(YgU0 h x ev J M(proj1(proj1(proj1(proj2(proj2 B)))))Fr(conj Init(YvM o h _ _ _ _ _ Eq))_ _ _ At)).
- intros u z E(T&A);split.
*exact(Yel u z _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yy _)E)
(f_equal(@memaddrs 64 _)E)(f_equal(@be 64 _)E)T).
*exact(Yqg o u z _ _ _ _ _ A(YvM u z _ _ _ _ _ E)).
- intros u z Op _(T&A);split;[exact(YgTv u z _ _ _ _ _ _ _ _ _ _ _ _ Op T)|].
destruct Op as(G&Dm&Byte&W).
pose proof(proj1 T)as(hp&_&_&_&H&Al&Cap&_).
refine(Yqg o u z _ _ _ _ _ A(Yxy u z _ _ _ _ _ hp hp _)).
constructor;try assumption;try now rewrite G.
*unfold Yo;now rewrite G.
*split;[apply N.le_refl|exact Cap].
*intros p E;apply W;exact(N.le_trans _ _ _ E Cap).
- clear At x.
intros site x f args body ls rt z v At Here Name En Call(Tables&Prev).
enough(Both:Pred z/\YrT x z bs tx msg fence first)by exact(conj(proj1 Both)(Yqg o x z _ _ _ _ _ Prev(proj2 Both))).
pose proof(Yac _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
assert(Bound:lower<=clock z).
{ destruct(evaluate(main,start))as[r last]eqn:R.
exact(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _(Yn _ _ _ _ _ _ Hit Into)R Call)). }
destruct Name as[<-|Name].
{ destruct(YgpZ input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_&T&Cov&_&Keep).
exact(conj T(proj2 Cov)). }
destruct Name as[<-|[<-|[<-|[]]]].
+destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
split;[exact(YgUB x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b body ls rt v z Mx Bx Floor Addr En Call Tables)|].
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
refine(Yqg x y z _ _ _ _ _(YvM x y _ _ _ _ _ eq_refl)_).
exact(YgUv y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx(Ygc o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)eq_refl Call).
+destruct(YTw h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(_&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
split.
*exact(YgU8 input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Sep eq_refl(Yel x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)).
*pose proof(Yel x y bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Ty.
assert(Mode:Yd6 y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(transfer_low_key y bs pl rows n bo arr tx log builder msg fence first _(proj1 Ty) (proj1(proj2 Ty))Low)|now left]. }
destruct(Yf5 y bs tx _(proj1(proj2 Ty))Mode)as(Tx&Bl).
refine(Yqg x y z _ _ _ _ _(YvM x y _ _ _ _ _ eq_refl)_).
exact(YgUu input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Tx Bl eq_refl(proj1 Ty)).
+destruct(YgpK input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key&Key&Ix&Ax& ->).
split.
*exact(YgpO input ctxt initial k x z key lower bs pl rows n bo arr tx log builder msg fence first site body ls rt v
D(Yn _ _ _ _ _ _ Visit Atx)Here U P Mx Tables Ax Key Floor En Call Bound).
*destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Ax;rewrite Ax in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
pose proof(Yel x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc.
assert(Cov:YLu c z bs tx msg fence first).
{ destruct Key as[K|K].
- exact(conj(YgUQ input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor eq_refl K Tc)
(YgUY input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor eq_refl K Tc)).
- exact(proj2(YgpT input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first key
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor eq_refl(Yca x c bs tx msg fence first key(Ya4 x c bs tx msg fence first eq_refl)K)Tc)). }
exact(Yqg x c z _ _ _ _ _(YvM x c _ _ _ _ _ eq_refl) (proj2 Cov)).
Qed.
End QbhX.
Module QbhY.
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
Import Qjh Qjt QbXn QbhT QCd QbhM QbXO QbZ1 QbZ2 QbYs QHV QbhU Qee QbYr Qb6 QiA QY QT QU Qan QaJ QZ QaF Qm5 QgB QQ Qa6 QbO Qab Qai Qao QJ Qac Qaa QN QdC SiteTracker QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem Ygph input ctxt initial k main start(o t:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped start ->reached main start YA o ->eval o Yaq=Some(ValWord(n2w 255)) ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->YcB bs tx msg fence first o ev ->w2n YG<=w2n bs ->Yak bs tx ->lower<=clock(snd(evaluate(main,start))) ->Ybv o bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl o ->List.In f(List.map strlit["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall p,Y5n ev p ->memory z p=memory x p) ->evaluate(YA,o)=(None,t) ->YF t ev/\Yj t ev 112=Yj o ev 112/\
(forall x,w2n ev+280<=w2n x ->memory t x=memory o x).
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal Last Run.
destruct(YaN _ _ _(proj1 Bo))as((Fr&Gap&_) &_).
refine(YgV3 main start o t ev rec lower(proj1(proj1(proj1(proj1(proj2 Bo)))))Site Fetch Map Fr Gap Time _ Run).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound addr Watch.
destruct(YgV4 input ctxt initial k main start h o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P Site Eq Bo Time addr Watch)as(High&Place&Witness).
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(Ygc o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Visit.
pose proof(Yac _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
pose proof(Witness _ _ _ _ Into Call Bound)as Safe.
destruct Name as[<-|[<-|[<-|[<-|Other]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YgUn y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx(Ygc o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)eq_refl Call)as(_&Frame&Keep).
exact(Keep addr High).
- destruct(YTw h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(Ix&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Yis x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Ty.
assert(Sep:YcL bs(ev+n2w 240)%w).
{ destruct Fr as(Pf&Rf&_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Mode:Yd6 y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(YoS y bs pl rows n bo arr tx log builder msg fence first _ Ty Low)|now left]. }
destruct(Yf5 y bs tx _(proj2(proj2 Ty))Mode)as(Tx&Bl).
exact(YgUp y z v addr _ bs pl rows n bo arr tx log builder msg fence first
Mx(proj1 Ty)Tx eq_refl High Safe Call).
- destruct(YgpK input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key&Key&Ix&Ax& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Ax;rewrite Ax in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
pose proof(Yis x c bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Tc.
exact(Ygpa input ctxt initial k c z v addr bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)Mx Tc key(YgW x c bs tx msg fence first key(Ya4 x c bs tx msg fence first eq_refl)Key)eq_refl High Safe Call).
- destruct(YgpZ input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_&T&Cov&_&Keep).
exact(Keep addr High Safe).
- exact(Last h site f args x body ls rt v z Hit Eq Other At Here En Call Bound addr Watch).
Qed.
End QbhY.
Module QbhZ.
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
Import Qjt QIx QbYS QbXd QbXg QbYP QbZ3 QbXR QbYO QbXf Qb83 QbhW QbhV QbhX Qee QbhY QHf Qyq Qty Qar Qcs QY QT Qan QaJ QZ QfQ QaF Qco QaN QQ Qa6 QbO Qab Qai Qao QJ Qac Qkk Qaa QN Qaq SiteTracker QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem Ygpi input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YrE msg tx s ->Yf9 s tx ->YjO s bs tx msg fence first ev ->
(forall h mid,reached main start opcode h ->Yl h=Yl s ->caller_path emit_mark YgTz mid opcode h ->forall b len,Yev s ev b len ->forall p,YB b len p ->memory mid p=memory s p) ->forall h site args x,reached main start opcode h ->Yl h=Yl s ->lreach opcode h site x ->YN site(strlit "htab_set")args ->Ygg x/\YgRd s x ev tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log HeapKeep.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycu s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
intros h site args x Hit Eq At Here.
destruct(YaN _ _ _(proj1 B))as((Fr&_) &_).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
assert(Msg:w2n msg+176<=w2n hp)by lia.
assert(Tx:w2n tx+72<=w2n hp)by lia.
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
destruct(Y7y base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
refine(YgU4 h x site args(fun u=>Ygg u/\YgRd s u ev tx msg)Mh
_ _ _ At Here).
- intros u v Data Dom Be(Range&Pre).
split;[apply(Yb28 u v);[now rewrite(f_equal snd Data:globals v=globals u)|exact Range]|].
exact(YgRe s u v ev tx msg Data Dom Be Pre).
- intros mid Path.
pose proof(YJN input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path)as Prefix.
split.
{ destruct(proj1(proj1(Prefix _(or_introl(or_introl eq_refl)))))as(top&_&_&_&Hp&Al&Max&BT' &TF' &FM' &MF' &FH' &_).
exists top;split;[exact Hp|split;[change(2701132496<=w2n bs)in Floor;unfold sourceBase;lia|exact(conj Max Al)]]. }
split;[exact(proj1(proj2(Prefix _(or_introl(or_introl eq_refl)))))|].
intros tab Pub p Cell.
destruct(YgRm s ev rec l hp tab p Packet Fr Ptr Slot Pub Cell)as[Watch|(base' &len&Seg&Word)].
+exact(proj2(proj2(Prefix p Watch))).
+exact(HeapKeep h mid Hit Eq Path base' len Seg p Word).
- intros q u argv body ls rt z v Trail Name En Call(_&Pre).
pose proof(YJN input ctxt initial k main start h u s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCO h u q argv Trail Name))as Prefix.
pose proof(YFZ s u ev l Slot(fun p Watch=>proj2(proj2(Prefix p(or_introl Watch)))))as Header.
pose proof(YgR9 s ev rec bs tx msg fence first hp Fr Packet Log Ptr Hi Msg Tx)as Seed.
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
exact(YgRf input ctxt initial k s h u z hp ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first q argv body ls rt v
D(Yn _ _ _ _ _ _ Sys Hit)Fr Eh Ptr Msg Tx Packet Seed Header(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor)
(proj1(Prefix _(or_introl(or_introl eq_refl))))Trail Name En Call Pre).
Qed.
Theorem Ygpj input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YrE msg tx s ->Yf9 s tx ->YjO s bs tx msg fence first ev ->
(forall h mid,reached main start opcode h ->Yl h=Yl s ->caller_path emit_mark YgTz mid opcode h ->forall b len,Yev s ev b len ->forall p,YB b len p ->memory mid p=memory s p) ->evaluate(YA,s)=(None,t) ->Yfx s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log HeapKeep.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycu s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
refine(Ygpg input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log _).
intros h site args x Hit Eq At Here Hx Rx.
exact(proj2(Ygpi input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log HeapKeep h site args x Hit Eq At Here)).
Qed.
Theorem Ygpk input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YrE msg tx s ->Yf9 s tx ->YjO s bs tx msg fence first ev ->evaluate(YA,s)=(None,t) ->Yfx s t tx msg.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log.
refine(Ygpj input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log _).
intros h mid Hit Eq Path.
destruct(Y7y base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
exact(Y0g input ctxt initial k main start h mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal Path).
Qed.
Theorem Ygpl input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YrE msg tx s ->Yf9 s tx ->YjO s bs tx msg fence first ev ->evaluate(YA,s)=(None,t) ->Yfx s t tx msg/\
YF t ev/\Yj t ev 112=Yj s ev 112/\
(forall x,w2n ev+280<=w2n x ->memory t x=memory s x).
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run.
split;[exact(Ygpk input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run)|].
destruct(Y7y base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
refine(Ygph input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower
D Sys U P M Site Fetch B Loc Floor Order Time Init Journal _ Run).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Watch.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycu s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaN _ _ _(proj1 B))as((Fr&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
assert(Above:w2n ev<=w2n p).
{ destruct Watch as[->|Hi];[|lia].
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Name as[<-|[<-|[]]].
- pose proof(YJN input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCO h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFZ s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
exact(YgV7 input ctxt initial k s h x z ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first site args body ls rt v
D(Yn _ _ _ _ _ _ Sys Hit)Fr Eh Packet Header(proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call p Above).
- destruct(Ygpi input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log(fun h' mid H E Path=>Y0g input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgU7 s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(_&_&Keep).
exact(Keep p Above).
Qed.
End QbhZ.
Module Qbha.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbe QhN QDc QbXO Qbfs QbZ0 QiA QT Qd2 Qcc QaJ QZ Qap QaG QbU QaF QaU QAK QpQ QQ QbS Qab QdT Qce Qao QJ QaV Qac Qah Qkx QhC QN SiteTracker Qam.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Definition Ygpm(ev rec a:word 64):=
((exists i,i<=96/\a=(rec+n2w i)%w) \/a=(ev+n2w 168)%w \/a=(ev+n2w 176)%w) /\
a<>(rec+n2w 32)%w.
Lemma Ygpn ev rec a:YH ev ->w2n rec+104<=w2n ev ->Ygpm ev rec a ->w2n rec<=w2n a/\(w2n a+8<=w2n rec+104 \/w2n ev<=w2n a) /\
YglI ev rec a/\YeF ev rec a/\YKB ev a/\w2n a+8<=w2n ev+240.
Proof.
intros(_&Roof&_)Gap(Loc&Diff);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Band:w2n rec<=w2n a/\w2n a+8<=w2n rec+104 \/w2n a=w2n ev+168 \/w2n a=w2n ev+176).
{ destruct Loc as[(i&I& ->)|[->| ->]];[rewrite Yq by(pose proof(w2n_lt ev);lia)|rewrite Off by lia|rewrite Off by lia];lia. }
split;[lia|split;[lia|split]].
- destruct Loc as[(i&I& ->)|[->| ->]];[left;exists i;split;[lia|reflexivity]|right;rewrite Off by lia;lia|right;rewrite Off by lia;lia].
- split;[split;[|exact Diff]|split;[|lia]];intros i I E;apply(f_equal w2n)in E;cbn in I;rewrite Off in E by lia;lia.
Qed.
Theorem Ygpo {F}(h t:state 64 F)ev r lower a:mapped h ->YF h ev ->YH ev ->YKB ev a ->w2n a+8<=w2n ev+240 ->
(forall site f args x body ls rt v z,List.In f YMx ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->memory z a=memory x a) ->evaluate(opcode,h)=(r,t) ->Yaf r ->lower<=clock t ->memory t a=memory h a.
Proof.
intros M Ev Fr Slots MaskRange Write Run Good Time.
assert(Active:forall q x,lreach opcode h q x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev)).
{ intros q x L;exact(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YvW L))Ev). }
refine(YEt opcode h(fun u=>memory u a=memory h a)YOC YCN M _ _ _ destruct_checked r t eq_refl Run _).
- intros x y _ Eq _ _;now rewrite(f_equal fst Eq:memory y=memory x).
- intros q Check x o z L Px Body Flow.
refine(eq_trans _ Px).
pose proof(proj1 M)as C.
specialize(Active q x L).
apply orb_true_iff in Check as[Check|Sq].
+assert(Read:YlJ(fun _=>false)q=true).
{ destruct q;cbn[Yqe]in Check;try discriminate Check;cbn[Qah.YlJ Qac.YlJ];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
pose proof(Yf7 _ NoCalls q Read x z o(Yc2 _ _ _ _ C L)Body)as Eq.
rewrite(f_equal fst Eq:memory z=memory x);reflexivity.
+destruct q;try discriminate Sq.
lazymatch type of Sq with Yvv _ ?a ?e=true=>rename a into dstExp;rename e into valExp end.
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dstExp)as[[[dst]| |]|]eqn:A,(eval x valExp)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YAq _ _ _ x ev dst v Sq Active A V)as(i&wv&In& -> & ->).
apply(proj2(proj2(YbK _ _ _ _ _ _ A V Body)));destruct In as[<-|[]];apply Slots;cbn;tauto.
- intros site f args Check Here x body ls rt o z L Px En Body Flow.
refine(eq_trans _ Px).
pose proof(Yac _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YCN in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[[Read|Gas]|Mask]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(YbV 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
rewrite(f_equal fst Eq:memory z=memory x);reflexivity.
+exact(YgV0 x z ev f args body ls rt o Mx Fr(Active site x L)Gas En Body Flow a Slots).
+apply bool_decide_spec in Mask;subst f.
destruct En as(vs&_&Look&_);set(en:=set_locals ls(dec_clock x))in*.
destruct o as[[| | | |v|tag ex|evt]|];try contradiction Flow.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;rewrite(proj1 Mx)in Look.
exact(Ynd 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs body ls rt Look en z ex(proj1 Mx)Body). }
assert(D:FLOOKUP Yh(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yi guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
apply(proj2(YwL en z ev v(proj1 Mx)(Active site x L)ltac:(lia)Body));lia.
+apply Ymj in W.
pose proof((proj1(List.forallb_forall _ _))YgRY f W)as Quiet.
destruct(YcD _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
pose proof(YeU _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya6 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
exact(Write site f args x body ls rt v z W L Here En Body ltac:(lia)).
- destruct r;exact Good||contradiction.
Qed.
Theorem Ygpp {F} main(start s t:state 64 F)ev rec lower:Ya5 s ev rec ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->mapped start ->YH ev ->w2n rec+104<=w2n ev ->lower<=clock(snd(evaluate(main,start))) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->List.In f YMx ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall a,Ygpm ev rec a ->memory z a=memory x a) ->evaluate(YA,s)=(None,t) ->forall a,Ygpm ev rec a ->memory t a=memory s a.
Proof.
intros St Site Fetch M Fr Gap Time Write Call a Watch.
destruct(Ygpn ev rec a Fr Gap Watch)as(_&_&_&Hand&Slots&Range).
refine(proj2(YgR1 255(or_intror(or_introl eq_refl))main start s t ev rec a St Site Fetch(path_mapped _ _ _ _ M Site)Fr Gap Hand _ Call)).
intros h y r Hit Eq Eval Good.
change(reached main start opcode h)in Hit;change(evaluate(opcode,h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Hit))as End;rewrite Eval in End.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1 St)).
rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s).
refine(Ygpo h y ev r lower a(path_mapped _ _ _ _ M Hit)Ev Fr Slots Range _ Eval Good End).
intros site f args x body ls rt v z W L Here En Body Bound.
exact(Write h site f args x body ls rt v z Hit Eq W L Here En Body Bound a Watch).
Qed.
End Qbha.
Module Qbhb.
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
Import Qjh Qjt QbYm QbXn QbYL QbXe QbYs QHV QbW5 QbYr Qbha QiA QT QU QuJ Qav Qfa Qan QaJ QZ Qaj Qm5 QgB QQ QbS Qa6 QbO Qn5 Qab Qai Qao QJ Qac Qaa QN QdC SiteTracker QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Lemma Ygpq input ctxt initial k main start(h o:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->reached main start opcode h ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->reached main start YA o ->Yl h=Yl o ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->lower<=clock(snd(evaluate(main,start))) ->forall p,Ygpm ev rec p ->scratchStart<=w2n p/\w2n rec<=w2n p/\
forall q x y r,reached opcode h q x ->evaluate(q,x)=(r,y) ->lower<=clock y ->YST q x p.
Proof.
intros D boot Sys Hit U P Site Eq(N& ((Exec&Packet&Bank&Slot) &_) &_)Time p Watch.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)
(Qaj.YR guestAst(set_structs ctxt(sourceInitialState input))initial D)).
assert(Cut:lower<=clock o).
{ destruct(evaluate(main,start))as[r last]eqn:R;cbn in Time.
destruct(evaluate(YA,o))as[v z]eqn:E.
exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(Ya6 _ _ _ _ _ _ _ _ Site R E)(evaluate_clock _ _ _ _ E))). }
destruct(YyM boot o lower M(Yae _ _ _ D)U P(Yn _ _ _ _ _ _ Sys Site)Cut)as(hp&fp&sp& (_&Fp&Sp) &_&_&_&Ord&_).
pose proof(YcE o ev rec Exec)as Low.
destruct Exec as(_& (base&cap&top&_&_&T&Le&_) &_).
rewrite Sp in T;injection T as<-.
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(Ygpn ev rec p Fr Gap Watch))as Above.
assert(Hi:scratchStart<=w2n p)by lia.
assert(Below:w2n sp<=w2n p)by lia.
split;[exact Hi|split;[exact Above|]].
apply(YgRi input ctxt initial k h p lower D U P(Yn _ _ _ _ _ _ Sys Hit)Hi).
rewrite(f_equal(@globals 64 _)Eq:globals h=globals o);exists fp,sp;auto.
Qed.
Theorem Ygpr input ctxt initial k main start(o t:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped start ->reached main start YA o ->eval o Yaq=Some(ValWord(n2w 255)) ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->Yyi o ev msg bs ->w2n YG<=w2n bs ->Yak bs tx ->lower<=clock(snd(evaluate(main,start))) ->Ybv o bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl o ->List.In f(List.map strlit["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall p,Ygpm ev rec p ->memory z p=memory x p) ->evaluate(YA,o)=(None,t) ->forall p,Ygpm ev rec p ->memory t p=memory o p.
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal Last Run.
destruct(YaN _ _ _(proj1 Bo))as((Fr&Gap&_) &_).
refine(Ygpp main start o t ev rec lower(proj1(proj1(proj1(proj1(proj2 Bo)))))Site Fetch Map Fr Gap Time _ Run).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound addr Watch.
destruct(Ygpq input ctxt initial k main start h o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P Site Eq Bo Time addr Watch)as(High&Place&Witness).
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(Ygc o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Visit.
pose proof(Yac _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
pose proof(Witness _ _ _ _ Into Call Bound)as Safe.
destruct Name as[<-|[<-|[<-|[<-|Other]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YgUn y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx(Ygc o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)eq_refl Call)as(_&Frame&Keep).
exact(Keep addr High).
- destruct(YTw h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(Ix&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Yis x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Ty.
assert(Sep:YcL bs(ev+n2w 240)%w).
{ destruct Fr as(Pf&Rf&_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Mode:Yd6 y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(YoS y bs pl rows n bo arr tx log builder msg fence first _ Ty Low)|now left]. }
destruct(Yf5 y bs tx _(proj2(proj2 Ty))Mode)as(Tx&Bl).
exact(YgUp y z v addr _ bs pl rows n bo arr tx log builder msg fence first
Mx(proj1 Ty)Tx eq_refl High Safe Call).
- destruct(YgTo input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key&Key&Ix&Ax& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Ax;rewrite Ax in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
pose proof(Yis x c bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Tc.
assert(Mode:Yd6 c bs tx key).
{ destruct Key as[Low|Hi];[exact(YoS c bs pl rows n bo arr tx log builder msg fence first _ Tc Low)|now left]. }
destruct(Yf5 c bs tx _(proj2(proj2 Tc))Mode)as(Tx&Bl).
exact(YgUo input ctxt initial k c z v addr bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into) (proj1 Tc)key Tx eq_refl High Safe Call).
- destruct(destruct_move_site input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_&T&Cov&_&Keep).
exact(Keep addr High Safe).
- exact(Last h site f args x body ls rt v z Hit Eq Other At Here En Call Bound addr Watch).
Qed.
End Qbhb.
Module Qbhc.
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
Import Qjh Qjt QbXn QbhT QCd QbhM QbYs QHV QbhU Qee QbYr Qb6 Qbhb Qbha QiA QT QU Qan QaJ QZ Qm5 QgB QQ Qa6 QbO Qab Qai Qao QJ Qac Qaa QN QdC SiteTracker QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem Ygps input ctxt initial k main start(o t:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped start ->reached main start YA o ->eval o Yaq=Some(ValWord(n2w 255)) ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->YcB bs tx msg fence first o ev ->w2n YG<=w2n bs ->Yak bs tx ->lower<=clock(snd(evaluate(main,start))) ->Ybv o bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl o ->List.In f(List.map strlit["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall p,Ygpm ev rec p ->memory z p=memory x p) ->evaluate(YA,o)=(None,t) ->forall p,Ygpm ev rec p ->memory t p=memory o p.
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal Last Run.
destruct(YaN _ _ _(proj1 Bo))as((Fr&Gap&_) &_).
refine(Ygpp main start o t ev rec lower(proj1(proj1(proj1(proj1(proj2 Bo)))))Site Fetch Map Fr Gap Time _ Run).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound addr Watch.
destruct(Ygpq input ctxt initial k main start h o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys Hit U P Site Eq Bo Time addr Watch)as(High&Place&Witness).
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(Ygc o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Visit.
pose proof(Yac _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
pose proof(Witness _ _ _ _ Into Call Bound)as Safe.
destruct Name as[<-|[<-|[<-|[<-|Other]]]].
- destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
destruct(YgUn y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx(Ygc o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)eq_refl Call)as(_&Frame&Keep).
exact(Keep addr High).
- destruct(YTw h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(Ix&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Yis x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Ty.
assert(Sep:YcL bs(ev+n2w 240)%w).
{ destruct Fr as(Pf&Rf&_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Mode:Yd6 y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(YoS y bs pl rows n bo arr tx log builder msg fence first _ Ty Low)|now left]. }
destruct(Yf5 y bs tx _(proj2(proj2 Ty))Mode)as(Tx&Bl).
exact(YgUp y z v addr _ bs pl rows n bo arr tx log builder msg fence first
Mx(proj1 Ty)Tx eq_refl High Safe Call).
- destruct(YgpK input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key&Key&Ix&Ax& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Ax;rewrite Ax in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
pose proof(Yis x c bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Tc.
exact(Ygpa input ctxt initial k c z v addr bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)Mx Tc key(YgW x c bs tx msg fence first key(Ya4 x c bs tx msg fence first eq_refl)Key)eq_refl High Safe Call).
- destruct(YgpZ input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_&T&Cov&_&Keep).
exact(Keep addr High Safe).
- exact(Last h site f args x body ls rt v z Hit Eq Other At Here En Call Bound addr Watch).
Qed.
End Qbhc.
Module Qbhd.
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
Import QbXS QbWX QbWZ Qb6 QHf QT Qa2 QZ Qap QfQ QaF QbCv QQ Qab Qf7 QJ QeN Qn0 QWw QaI QaR QN QG.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
 
Lemma Ygpt {F}(s x:state 64 F)bs tx msg fence first hp owns more base len a:Yb8 s x bs tx msg fence first ->Y7 s bs tx msg fence first more ->more base len ->w2n msg+176<=w2n base ->YfQf x hp bs tx msg owns a ->w2n a+8<=w2n base \/w2n base+len<=w2n a.
Proof.
intros Pre R Own Above(old&fresh&warm&L1&L2&L3&Gr&A).
destruct(YfIc x bs tx msg fence first more base len(Pre more R)Own Above)as(h&old' &fresh' &warm' &H&B1&B2&B3&Ready&Apart).
assert(Rl:forall r,List.In r((old++fresh)++warm) ->Ybd x hp r)by(intros r I;exact(proj1(proj1 Gr r I))).
assert(E1:old=old').
{ apply(Yhx x hp h bs _ _ _ L1 B1);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;left;exact I. }
assert(E2:fresh=fresh').
{ apply(Yhx x hp h tx _ _ _ L2 B2);intros r I;[apply Rl|apply Ready];apply in_or_app;left;apply in_or_app;right;exact I. }
assert(E3:warm=warm').
{ apply(Yhx x hp h msg _ _ _ L3 B3);intros r I;[apply Rl|apply Ready];apply in_or_app;right;exact I. }
subst old' fresh' warm'.
exact(Apart a A).
Qed.
Local Abbreviation emitter:=(Yi guestFn_emit_transfer_log).
Local Example emit_keys:forallb(fun key=>call_global_check key(preserves_key key 8)emitter)[strlit "bs";strlit "ts"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ygpu input ctxt s0 k s en t ev rec bs tx msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped start ->reached QG.entry_call start emitter en ->YH ev ->YF en ev ->Ycu s ev rec ->YjO s bs tx msg fence first ev ->YgRB s en ev ->Yb8 s en bs tx msg fence first ->evaluate(emitter,en)=(Some(panSem.Return ret),t) ->Yb8 s t bs tx msg fence first.
Proof.
intros D start M Enter Fr Ev Packet Res(Pub&Header)Pre Run owns R.
pose proof(Pre owns R)as Tables.
pose proof Tables as(hp&_&_&_&H&Al&Max&_).
pose proof(path_mapped _ _ _ _ M Enter)as Me.
destruct(YgOd en t _ hp ret(or_introl eq_refl)Me H Al Max Run)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(fun key I=>YbI key _(Ybx key 8)_(proj1(forallb_forall _ _)emit_keys key I)en t _(proj1 Me)Run)as Keys.
refine(Yeyd en t bs tx msg fence first hp top owns Tables H Stop Align Span(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))Dom Byte _).
intros old fresh warm Bl Tr W G a A.
assert(Fz:YfQf en hp bs tx msg owns a)by(exists old,fresh,warm;auto).
pose proof(YfQg en hp bs tx msg fence first owns Tables H a Fz)as Bound.
refine(YZl input ctxt s0 k en t ev hp ret a D M Enter Fr Ev H Max Bound _ Run).
destruct Packet as(tab&keys&nodes&ord&max&size&stride&_&_&_&
(l&data&n&cap&Slot&Vec&Low&Gap&Pos&Fit&End&_) &_).
exists l,data,n,cap;rewrite Pub;split;[exact Slot|split].
- unfold Yfg;rewrite !Header by(first[exact Slot|cbn;auto]);exact Vec.
- refine(conj Low(conj Gap(conj Pos(conj Fit(conj End _))))).
destruct Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
change(w2n hp<=scratchStart)in Max.
assert(Off:forall i,List.In i[0;8;16] ->w2n(l+n2w i)%w=w2n l+i).
{ intros i In;apply Yq;change(dimword 64)with 18446744073709551616;cbn in In;intuition lia. }
intros p[->| ->].
+intros[(i&In& ->)|Inside];[rewrite Off in Bound by exact In;lia|].
assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Res l data cap Slot(proj1 Vec)(proj2(proj2 Vec))Small ltac:(lia))as(Above&more&Rt&O).
destruct(Ygpt s en bs tx msg fence first hp owns more data _ a Pre Rt O Above Fz);lia.
+assert(Top:w2n(ev+n2w 88)%w=w2n ev+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros[(i&In&E)|Inside];[apply(f_equal w2n)in E;rewrite Off in E by exact In;cbn in In;intuition lia|lia].
Qed.
End Qbhd.
Module Qbhe.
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
Import QbXV QbYS QDc Qb6 Qbhd QSn QEM Qd0 Qcs QY QT QU QDA QXR Qb9z QzS QAT Qcc Qsq QZ Qap QfQ QaF QAK QbCv QQ Qiw Qab Qbl Qao QJ QeN Qkk QWw QN QyQ Qip SiteTracker QcY QhO Qae Qam Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma Ygpv {F}(s x:state 64 F)h X ev rec tail bs tx msg fence first hp tab ok on oo oc size stride a:Ycr s bs tx msg fence first((ev,rec)::tail) ->Yo s hp ->Yj s ev 136=Word tab ->YrW tab ok on oo ev stride oc ->YmV s tab ok on oo oc size stride ->w2n a+8<=scratchStart ->Yb8 s x bs tx msg fence first ->YfQf x h bs tx msg X a ->YNI s tab stride a.
Proof.
intros(owns&Rt&Res)Ptr Pub(Lo&ON&NK&KT&_)R Low Prev Watch keys nodes ord cap K N O C Small.
pose proof R as(keys' &nodes' &ord' &pos&next&root&tag&cap' & (O' &Head&Lay&Rs) &KN&Mapped&Shape&Nc&Ev&C2&Cb&Sb&Bsz&Width&An&Hi&Floor&Place).
pose proof Lay as(_&_&_&_&_&_&_&_&Ks&Ns&_&Os).
assert(V80:Yj s tab 80=panSem.Word(n2w cap'))by exact(proj2(Head 80 _(or_intror(or_intror(or_introl eq_refl))))).
rewrite V80 in C;injection C as Eq.
rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616 in*;lia);subst cap.
rewrite(proj2 Ks)in K;injection K as<-.
rewrite(proj2 Ns)in N;injection N as<-.
rewrite(proj2 Os)in O;injection O as<-.
change(w2n Yz)with scratchStart in*.
destruct Place as[(Ek&En&Eo&Ec&Hn&_)|(Sk&KE&NO&top&Pt&End&Limit)].
- subst ok on oo oc;unfold Yth;repeat split;left;lia.
- change(w2n top<=scratchStart)in Limit.
pose proof(Yc3 s hp top Ptr Pt)as Id;subst top.
assert(Seg:Yev s ev keys'(w2n ord'+(cap'+1)*8-w2n keys')).
{ exists tab,keys',nodes',ord',cap'.
refine(conj Pub(conj(proj2 Ks)(conj(proj2 Ns)(conj(proj2 Os)(conj V80(conj Cb(conj _(conj eq_refl _))))))));lia. }
destruct(Res ev rec(or_introl eq_refl)_ _ Seg)as(Own&Above).
assert(Outside:w2n a+8<=w2n keys' \/w2n ord'+(cap'+1)*8<=w2n a).
{ destruct(Ygpt s x bs tx msg fence first h X owns keys' _ a Prev Rt Own Above Watch);[left|right];lia. }
unfold Yth;repeat split;lia.
Qed.
Theorem Ygpw {F}(s x t:state 64 F)ev rec tail bs tx msg fence first hp tab ok on oo oc size stride key value ret:Ycr s bs tx msg fence first((ev,rec)::tail) ->Yo s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->Yj s ev 136=Word tab ->YrW tab ok on oo ev stride oc ->YmV s tab ok on oo oc size stride ->w2n rec+104<=w2n oo ->covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall a,YQt s tab a ->memory x a=memory s a) ->mapped x ->Ygg x ->Ya x(strlit "t")tab ->Ya x(strlit "key")key ->FLOOKUP(locals x)(strlit "value")=Some(Val value) ->evaluate(Yi guestFn_htab_set,x)=(Some(panSem.Return ret),t) ->
(Yb8 s x bs tx msg fence first ->Yb8 s t bs tx msg fence first) /\
(forall p,scratchStart<=w2n p ->(w2n p+8<=w2n rec+104 \/w2n ev<=w2n p) ->memory t p=memory x p).
Proof.
intros Res H Msg Tx Pub Order R BoundRec Step Dom Keep M(h&P&Lo&Max&A)T K V Run.
destruct(Step hp H)as(z&Z&Le&Cover).
pose proof(Yc3 x h z P Z)as Id;subst z.
assert(Rx:YmV x tab ok on oo oc size stride).
{ apply(YUN s x tab ok on oo oc size stride R Dom);[|exact Keep].
intros low(q&Q&Bound&_);pose proof(Yc3 s hp q H Q)as Eq;subst q.
exists h;exact(conj P(conj(N.le_trans _ _ _ Bound Le)Max)). }
split.
2:{ intros p High Band.
refine(Yf7n x t tab ok on oo key p oc size stride value ret Rx M T K V Run High _).
destruct Order as(Floor&O&N&Kt&Tab);unfold YFl,Yth;lia. }
destruct(YGG(w2n h)x t _ M(ex_intro _ h(conj P(conj(N.le_refl _)Max)))Run Logic.I)as(top&Pt&More&Cap).
destruct(YYQ x t _ M(ex_intro _ h(conj P A))Run Logic.I)as(q&Q&Al);rewrite Pt in Q;injection Q as<-.
intros Pre owns R0.
pose proof(Pre owns R0)as Tables.
pose proof(YB9 x t ret M Run)as Keys.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
refine(Yeyd x t bs tx msg fence first h top owns Tables P Pt Al(conj More Cap)
(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))D Byte _).
intros old fresh warm Bl Tr W G a A0.
assert(Fz:YfQf x h bs tx msg owns a)by(exists old,fresh,warm;auto).
pose proof(YfQg x h bs tx msg fence first owns Tables P a Fz)as Bound.
apply(Yf9P x t tab ok on oo key a oc size stride value ret Rx M T K V Run).
- exists h;exact(conj P(conj Bound Max)).
- assert(Hd:forall off,off<88 ->Yj x tab off=Yj s tab off).
{ intros off Small;unfold Yj;apply Keep;left.
pose proof Order as(_&_&_&_&Room);pose proof(w2n_lt ev).
rewrite Yq by lia;lia. }
intros keys nodes ord cap A1 A2 A3 A4 Small.
rewrite Hd in A1,A2,A3,A4 by lia.
exact(Ygpv s x h owns ev rec tail bs tx msg fence first hp tab ok on oo oc size stride a
Res H Pub Order R(N.le_trans _ _ _ Bound Max)Pre Fz keys nodes ord cap A1 A2 A3 A4 Small).
Qed.
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem Ygpx {F}(s h x t:state 64 F)ev rec tail bs tx msg fence first hp site args body ls rt ret:mapped h ->YF h ev ->YH ev ->Ycr s bs tx msg fence first((ev,rec)::tail) ->Yo s hp ->w2n msg+176<=w2n hp ->w2n tx+72<=w2n hp ->Ycu s ev rec ->covered_step s x tx msg ->memaddrs x=memaddrs s ->
(forall tab,Yj s ev 136=Word tab ->forall a,YxY s tab ev a ->memory x a=memory s a) ->Ygg x ->lreach opcode h site x ->YN site(strlit "htab_set")args ->QJ.entry_call x(strlit "htab_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return ret),t) ->
(Yb8 s x bs tx msg fence first ->Yb8 s t bs tx msg fence first) /\
(forall p,scratchStart<=w2n p ->(w2n p+8<=w2n rec+104 \/w2n ev<=w2n p) ->memory t p=memory x p).
Proof.
intros M Ev Fr Res H Msg Tx(tab&ok&on&oo&oc&size&stride&Pub&R&Order&_&BoundRec&_)Step Dom Keep Heap At Here(vs&Args&Look&Tick)Run.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mu.
pose proof(eq_trans(proj2(YpI _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YvW At))Ev)as Eu.
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mu)setter_decl Look)as Eq;subst body.
rewrite(proj1 Mu)in Look;destruct(Y0y _ _ _ Look)as(d&key&val& -> &T&K&V).
pose proof(YfF _ _ _ _ _ _ At Here)as In;rewrite deletion_arguments in In.
destruct In as[<-|[]].
destruct(Qd0.mmap_nth _ _ _ 0%nat _ Args eq_refl)as(w& [= <-] &Arg).
assert(Slot:Yj x ev 136=Word tab).
{ unfold Yj;rewrite(Keep tab Pub _(or_intror(or_introl eq_refl)));exact Pub. }
change(eval x(Ygp 136)=Some(ValWord d))in Arg.
rewrite(YeI x ev 136 tab Eu(Ycg x ev 136 Mu Fr ltac:(lia)eq_refl)Slot)in Arg.
injection Arg as<-.
set(y:=set_locals ls(dec_clock x)).
pose proof(YGa s x y tx msg Step(YMv x y tx msg eq_refl eq_refl eq_refl))as Sy.
destruct(Ygpw s y t ev rec tail bs tx msg fence first hp tab ok on oo oc size stride key(Word val)ret
Res H Msg Tx Pub Order R BoundRec Sy Dom(fun a D=>Keep tab Pub a(or_intror(or_intror D)))Mu Heap T K V Run)as(Pres&Words).
split;[|exact Words].
intro Pre;exact(Pres(YeO s x y _ _ _ _ _ Pre(Ya4 x y _ _ _ _ _ eq_refl))).
Qed.
End Qbhe.
Module Qbhf.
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
Import Qjh Qjt QDc QbXn QbhT QbhM QbYO QbXb QbXf Qb83 QHV QbhZ QbhV QbhX Qbhc Qee QbYw QCu QbYx Qb6 QHf Qbhe Qbha Qbhd Qbfs Qbgy Qbh0 Qyq Qty QiA Qar QY QT Qag QU Qfa Qcc Qan QaJ QZ QfQ QaF Qaj Qm5 QgB QaU QQ Qa6 QbO Qab Qai Qao QJ QaV Qac Qaa Qm3 QN QdC SiteTracker QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem Ygpy input ctxt initial k main start(o t:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped start ->reached main start YA o ->eval o Yaq=Some(ValWord(n2w 255)) ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->YcB bs tx msg fence first o ev ->w2n YG<=w2n bs ->Yak bs tx ->lower<=clock(snd(evaluate(main,start))) ->Ybv o bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl o ->List.In f(List.map strlit["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yb8 o x bs tx msg fence first ->Yb8 o z bs tx msg fence first) ->evaluate(YA,o)=(None,t) ->Qbgy.YZ7 o t bs pl rows n bo arr tx log builder msg fence first/\YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec).
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal Last Run.
destruct(YaN _ _ _(proj1 Bo))as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj2 Bo)))as X.
pose proof(proj1(proj1 X))as Stack.
assert(Body:forall h y r,reached main start opcode h ->Yl h=Yl o ->evaluate(opcode,h)=(r,y) ->Yaf r ->Yb8 o y bs tx msg fence first).
{ intros h out r Hit Eq Eval Good.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Hit))as End;rewrite Eval in End.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals o);exact(proj1 Stack)).
refine(YgRZ h out ev(fun u=>Yb8 o u bs tx msg fence first)r lower(path_mapped _ _ _ _ Map Hit)Ev Fr _ _(Ya4 o h _ _ _ _ _ Eq)Eval Good End).
- intros x z Mx(G&Dm&Byte&W)Pre owns Rt.
exact(Yi0 x z bs tx msg fence first owns(Pre owns Rt)Dm Byte(fun key _=>f_equal(fun gs=>FLOOKUP gs key)G)W).
- intros site f args x body ls rt v z Name At Here Prev En Call Bound.
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(Ygc o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Visit.
pose proof(Yac _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
destruct Name as[<-|[<-|[<-|[<-|Other]]]].
5:{ exact(Last h site f args x body ls rt v z Hit Eq Other At Here En Call Bound Prev). }
3:{ destruct(YgpL input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(Pass&_).
intros owns Rt;exact(Pass owns(Prev owns Rt)). }
all:enough(Rel:YrT x z bs tx msg fence first)by(intros owns Rt;exact(proj1(Rel owns(Prev owns Rt)))).
+destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
refine(Yqg x y z _ _ _ _ _(YvM x y _ _ _ _ _ eq_refl)_).
exact(YgUv y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx(Ygc o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)eq_refl Call).
+destruct(YTw h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(Ix&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Yis x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Ty.
assert(Sep:YcL bs(ev+n2w 240)%w).
{ destruct Fr as(Pf&Rf&_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Mode:Yd6 y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(YoS y bs pl rows n bo arr tx log builder msg fence first _ Ty Low)|now left]. }
destruct(Yf5 y bs tx _(proj2(proj2 Ty))Mode)as(Tx&Bl).
refine(Yqg x y z _ _ _ _ _(YvM x y _ _ _ _ _ eq_refl)_).
exact(YgUu input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Tx Bl eq_refl(proj1 Ty)).
+destruct(YgpZ input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_&T&Cov&_&Keep).
exact(proj2 Cov).
}
refine(Ygog 255(or_intror(or_introl eq_refl))main start o t ev rec bs pl rows n bo arr tx log builder msg fence first
Stack Site Fetch(path_mapped _ _ _ _ Map Site)Fr Gap(YcE o ev rec(proj1 X))_ Run).
intros h y r Hit Eq Eval Good _;exact(Body h y r Hit Eq Eval Good).
Qed.
Theorem Ygpz input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->YcB bs tx msg fence first s ev ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YrE msg tx s ->Yf9 s tx ->YjO s bs tx msg fence first ev ->evaluate(YA,s)=(None,t) ->YZ7 s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
(forall p,Ygpm ev rec p ->memory t p=memory s p).
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run.
destruct(Y7y base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
pose proof(YcE s ev rec(proj1(proj1(proj1(proj2 B)))))as Low.
assert(Last:forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->List.In f(List.map strlit["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
(Yb8 s x bs tx msg fence first ->Yb8 s z bs tx msg fence first) /\
(forall p,Ygpm ev rec p ->memory z p=memory x p)).
{
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycu s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaN _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(YJN input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCO h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFZ s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yac _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)YvW Trail))Eh)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yh(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yi guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
split.
+intro Pre;exact(Ygpu input ctxt initial k s y z ev rec bs tx msg fence first v D M0(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header(YeO s x y _ _ _ _ _ Pre(Ya4 x y _ _ _ _ _ eq_refl))Call).
+intros p Watch.
destruct(Ygpn ev rec p Fr Gap Watch)as(Above&Band&W&_).
destruct(proj1(proj1(Prefix _(or_introl(or_introl eq_refl)))))as(top&_&_&_&Ptr&_&Hi&_).
refine(YgRb input ctxt initial k y z ev top v p D M0(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ex Ptr Hi(or_intror(N.le_trans _ _ _ Low Above))_ Call).
destruct Header as(Pub&Head).
destruct(YglK s y ev rec l(YglJ s ev rec Fr Low Packet)Slot(eq_trans Pub Slot) (Head l Slot))as(q&d&n0&cap&A&V&F&G&Pos&Fit&End&Clear).
exists q,d,n0,cap;refine(conj A(conj V(conj F(conj G(conj Pos(conj Fit(conj End _))))))).
intros a0[->| ->];apply Clear;[exact W|right].
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(Ygpi input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log(fun h' mid H E Path=>Y0g input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Ygpx s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(Keep&Words).
split;[exact Keep|intros p Watch].
destruct(Ygpn ev rec p Fr Gap Watch)as(Above&Band&_);apply Words;lia.
}
destruct(Ygpy input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower
D Sys U P M Site Fetch B Loc Floor Order Time Init Journal(fun h site f args x body ls rt v z H E N A C I R T=>proj1(Last h site f args x body ls rt v z H E N A C I R T))Run)as(Pres&Act&Cur).
refine(conj Pres(conj Act(conj Cur _))).
exact(Ygps input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower
D Sys U P M Site Fetch B Loc Floor Order Time Init Journal(fun h site f args x body ls rt v z H E N A C I R T=>proj2(Last h site f args x body ls rt v z H E N A C I R T))Run).
Qed.
End Qbhf.
Module Qbhg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb83 Qr3 Qoc QbhZ Qbhf Q8Y Q8O QbbA Qyq Qar QT Qan QaJ QZ QaF Qaj Qwo QoT Qqv QQ Qbk Qab Qai QJ Qaa QN QG.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem Ygq0 input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->YrE msg tx s ->log_ready s bs tx msg fence first ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YeQ bs pl rows n bo arr tx log builder msg fence first t ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(YA,s)=(None,t) ->YeA bs tx msg fence first s ->YeA bs tx msg fence first t.
Proof.
intros D start main builder Root Site U P Time Floor Orders Res Layout Post(((B&Xs) &Chain) &_)
(Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved.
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
pose proof(Yfw input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(Ygpz input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P Ms Site Fetch(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev)Order Floor Time Layout Orders Marks(Res ev Ev)Call)as(Pres&Et&Ct&Keep).
destruct(Ygpl input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P Ms Site Fetch(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev)Order Floor Time Layout Orders Marks(Res ev Ev)Call)as((Msg&Mark) &_&Slot&High).
destruct Post as(_& (et&rt&atab&ktab&_&_&_&Stt&Tables&_&Links) &_).
pose proof Stt as(Epost&Cpost&_).
unfold YF in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
rewrite Ct in Cpost;injection Cpost as Eq;subst rt.
refine(Y8q s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))N(proj1(proj2(proj1(proj2 X))))Stt _(Pres Tables)_ _ Slot Mark Saved).
- intros a([(i&I& ->)|HiA] &Diff);[|exact(High _ HiA)].
apply Keep;split;[left;exists i;split;[lia|reflexivity]|exact Diff].
- intros i I;destruct I as[<-|I];[exact Msg|].
refine(YVI s t ev msg(proj2(proj2 L))Links _ i ltac:(cbn in I;lia)).
intros j H;apply Keep;split.
+right;destruct H as[->| ->];auto.
+intro Q;apply(f_equal w2n)in Q;destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite !Yq in Q by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i Choice;apply Keep;split;[left;exists i;split;[lia|reflexivity]|exact(proj2(proj2(YAe ev rec i Fr Gap Choice)))].
Qed.
End Qbhg.
Module Qbhh.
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
Import Qtv Qr3 QgR QfP QbRF Qoc QfL Qbfr Q8Y Qbft QbgI QbbA Qyq QbVo Qdb Qar QT Qan QaJ FrameIterationWork Qba QbZ Qak Qaj QcM QaD QoT Qbx Qa1 QQ QaK Qcg Qai QJ Qac Qaa QN QG Qaz Qau.
Import QbgN Qea QUe QbgT Qbgn Qqz Qbai QmA QdX QbhI Qbhg Qb83.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Ygq1(op:word 8):Prop:=List.In(w2n op)Yfr/\~160<=w2n op<=164/\
~((w2n op=49 \/w2n op=63 \/w2n op=59) \/w2n op=60).
 
Lemma Ygq2(op:word 8):Ygq1 op ->w2n op<>93 ->w2n op<>71 ->w2n op<>84 ->w2n op<>85 ->w2n op<>255 ->List.In(w2n op)[240;241;242;244;245;250].
Proof.
intros(In&Logs&Accounts)No Balance Sload Sstore Destruct.
unfold Yfr in In.
repeat destruct In as[Eq|In];try contradiction;rewrite<-Eq in*;cbn[List.In];first[tauto|lia].
Qed.
Section Writers.
Context(bs tx msg fence first:word 64).
Local Abbreviation Live:=(YeA bs tx msg fence first).
Definition Ygq3(head:S)hi lo:Prop:=exists x y pc(op:word 8)u,let en:=Ybk(Ya0(dec_clock x))pc in
Qbx.driver_prefix head x/\Yam Yap x=true/\
evaluate(YU,dec_clock x)=(None,y) /\Yam Yap y=true/\
lo<=clock y/\clock y<clock x/\clock x<=hi/\Live(dec_clock x) /\~Live y/\
eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc/\eval en Yaq=Some(ValWord(w2w op)) /\
reached YU(dec_clock x)YA en/\evaluate(YA,en)=(None,u) /\
Yl y=Yl u/\YgYf en op/\List.In(w2n op)[240;241;242;244;245;250].
Lemma Ygq4 input ctxt s0 k sys head cut hi lower pl rows n bo arr log buf address lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys driver head ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n(YE bs)+64<=w2n log ->
(forall en,reached QG.entry_call start Yb7 en ->cut<=clock en ->Y8 en) ->Yra head cut ->
(forall z,Qbx.driver_prefix head z ->Yam Yap z=true ->cut<=clock z ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo z/\
YbS start z/\YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock z)) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->
(forall p v,reached driver head p v ->FLOOKUP(globals v)Yef=Some(ValWord kb)) ->
(forall z,Qbx.driver_prefix head z ->cut<clock z ->Yb1 z tx/\
log_ready z bs tx msg fence first/\storage_layout start z bs pl rows n bo arr tx log buf address msg fence first lo kb) ->w2n YG<=w2n pl ->Ybc start pl ->
(forall z,Qbx.driver_prefix head z ->cut<clock z ->Yby z msg/\YgXW(dec_clock z)bs pl rows n bo arr tx log buf address msg fence first) ->Ygn2 bs tx msg fence first head hi cut ->Ygq3 head hi cut.
Proof.
intros D start main Sys Route U P Time Floor Before After Key Arena Credit Past Kpl PL Stable Earlier SP Nib Storage(x&y&pc&op&u&Path&On&Run&Next&Low&Less&High&Old&Bad&Pc&Fetch&At&Call&End&Long&Bytes).
exists x,y,pc,op,u.
refine(conj Path(conj On(conj Run(conj Next(conj Low(conj Less(conj High(conj Old(conj Bad(conj Pc(conj Fetch(conj At(conj Call(conj End(conj Long _))))))))))))))).
set(en:=Ybk(Ya0(dec_clock x))pc)in*.
destruct(Past x Path On ltac:(lia))as(Sep&Bank&J).
destruct(Earlier x Path ltac:(lia))as(Fields&Logs&Layout).
pose proof(Yt6 start x en eq_refl ltac:(change(clock x-1<=clock x);lia)Bank)as Bn.
pose proof(YzU start start x en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl Bn Sep)as Here.
pose proof(Ynu bs tx msg fence first(dec_clock x)en eq_refl Old)as Init.
assert(Stop:~Live u)by(intro K;exact(Bad(Ynu bs tx msg fence first u y End K))).
pose proof(Yn _ _ _ _ _ _ Route(Yck head x Path))as Loop.
destruct(YeL x On)as(w&Enter&Pos&Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as Iter.
pose proof(Yn _ _ _ _ _ _ Iter At)as Site.
pose proof(proj1(YqM x en(Credit x Path On ltac:(lia))eq_refl))as Copy.
pose proof(Ypv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl J)as Joint.
pose proof(proj2(proj2(Past y(Qbx.prefix_next head x y Path On Run)Next Low)))as AfterHead.
pose proof(Ypv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock y)u(eq_sym End)AfterHead)as Post.
apply(Ygq2 op).
6:{ intro Hit;apply Stop;unfold w2w in Fetch;rewrite Hit in Fetch.
exact(Ygq0 input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D Sys Site U P Time Floor(Y76 msg tx x en eq_refl(conj(proj1(Storage x Path ltac:(lia)))Fields))
(fun e A=>YsI x en bs tx msg fence first e eq_refl(Logs e A))
(Yjj start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)Post Here Joint Fetch Call Init). }
5:{ intro Hit;apply Stop;unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(Storage x Path ltac:(lia))as(_&origin&cell&dir&floor&packet&stop&State&Bounds).
refine(YgpD input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D Copy Sys Site U P Time SP Nib Key _ After(Stable _ _(Yck head x Path))Kpl PL(Yjj start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)Post Here Joint Fetch Call Init).
exists origin,cell,dir,floor,packet,stop.
exact(conj(Yco origin bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(dec_clock x)en eq_refl State)Bounds). }
4:{ intro Hit;apply Stop;unfold w2w in Fetch;rewrite Hit in Fetch.
destruct(Storage x Path ltac:(lia))as(Warm&origin&cell&dir&floor&packet&stop&State&Bounds).
refine(Ygo7 input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D Copy Sys Site U P Time SP Nib Key Warm _ After Fields(Stable _ _(Yck head x Path))Kpl PL(Yjj start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)Post Here Joint Fetch Call Init).
exists origin,cell,dir,floor,packet,stop.
exact(conj(Yco origin bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop(dec_clock x)en eq_refl State)Bounds). }
3:{ intro Hit;apply Stop;unfold w2w in Fetch;rewrite Hit in Fetch.
exact(YgnG input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo
D Sys Site U P Time Floor Fields Post Here Joint Fetch Call Init). }
2:{ intro Hit;apply Stop.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
exact(Ygn9 input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D Copy Sys Site U P Cut After Fields(Stable _ _(Yck head x Path))Kpl PL(Yjj start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)Post Here Joint Fetch Call Init). }
split;[exact Bytes|];split.
- intro Hit;apply Stop.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
exact(YglQ start en u bs pl rows n bo arr tx log buf address msg fence first lo op
M(Yn _ _ _ _ _ _ Sys Site) (Arena x(Yn _ _ _ _ _ _ Sys Loop)ltac:(lia))
(fun e A=>YsI x en bs tx msg fence first e eq_refl(Logs e A))Here Bn Copy Hit Fetch Call Init).
- change(eval en Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
intros[Acc|Ext];apply Stop.
+exact(YglG input ctxt s0 k sys en u(w2n op)lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D Acc Sys Site U P Time Floor Before After Key Here Joint(Yjj start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)Fetch Call Init).
+rewrite Ext in Fetch.
exact(YglH input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo
D Copy Sys Site U P Time Floor Before After Key Here Joint Fetch Call Init).
Qed.
End Writers.
End Qbhh.
Module Qbhi.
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
Import QG1 QJ9 QO6 Qd2 Qfa Qes QaJ QZ QfQ QSD QtV Qgv QQ QbO Qbk Qs5 QwS Qcr QJ QN QG QkJ.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate dispatcher.
Theorem Ygq5 {F} conditional(a out:state 64 F)root stack ev rec tail l:eval a Yaq=Some(ValWord(n2w(YFy conditional))) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->evaluate(YA,a)=(None,out) ->forall x,Yed a ev x ->memory out x=memory a x.
Proof.
intros Fetch M N Live Call.
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcE a ev rec Sx)as Low.
pose proof Ps as(Act&Tl&_).
pose proof Act as(tab0&k0&n0&o0&c0&z0&st0&_&R0&_).
destruct(ready_heap a tab0 k0 n0 o0 c0 z0 st0 R0)as(hp&Hp&Hi).
set(op:=(n2w(YFy conditional)):word 8).
assert(Fop:eval a Yaq=Some(ValWord(w2w op)))by(destruct conditional;exact Fetch).
assert(Pr:YeK a op)by(left;right;right;right;right;left;exists conditional;destruct conditional;reflexivity).
destruct(YFI a out ev rec hp op Pr Fop M Fe Low Gap(proj1 Sx)Hp Hi Call)as(_&Keys&Wlow).
pose proof(YfLi conditional a out ev rec Fetch M Fe Gap Sx Call)as(_&Obs).
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B&S&C&Size&Limit&Lw&Fit&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->Yua a ev x).
{ intros x X b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;exact X. }
 
assert(Kc:forall x,(w2n x+8<=scratchStart \/(w2n rec+104<=w2n x/\w2n x<w2n ev) \/x=(ev+n2w 88)%w \/x=(ev+n2w 136)%w) ->Yua a ev x ->memory out x=memory a x).
{ intros x X Bx.
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;destruct X as[X|[X|[X|X]]];
[rewrite Off in X by(cbn in I;intuition lia);lia|rewrite Off in X by(cbn in I;intuition lia);lia| |];apply(f_equal(@w2n 64))in X;rewrite !Off in X by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Nr:x<>(rec+n2w 32)%w).
{ intro E;subst x;destruct X as[X|[X|[X|X]]];[rewrite R32 in X;lia|rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
apply(YfMo conditional a out ev rec x Fetch M Fe Gap).
- split;[destruct X as[X|[X|[X|X]]];[left;exact X|right;exact(proj1 X)|right;subst x;rewrite Off by lia;lia|right;subst x;rewrite Off by lia;lia]|].
intros i I;apply Ne;cbn in I|-*;intuition.
- apply Ne;cbn;tauto.
- split;[intros i I;apply Ne;cbn in I|-*;intuition|exact Nr].
- exact(conj Sx(conj Bx eq_refl)).
- exact Call. }
intros x A.
pose proof(YRQ a ev rec base(w2n cap)hp(YeM a ev rec Act)Fe Hp Lw Fit
ltac:(destruct(Pl base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
apply Kc;[|exact(Ba x Bm)].
destruct(YfAs a ev rec hp x(YeM a ev rec Act)Fe Hp A)as[X|[X|[->| ->]]];auto.
Qed.
Theorem Ygq6 input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(n2w 53)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->evaluate(YA,a)=(None,out) ->forall x,Yed a ev x ->memory out x=memory a x.
Proof.
intros D start Site Fetch M N Live Call.
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcE a ev rec Sx)as Low.
destruct calldata_nullary_route as(R&Fn).
pose proof Ps as(Act&Tl&_).
pose proof Act as(tab0&k0&n0&o0&c0&z0&st0&_&R0&_).
destruct(ready_heap a tab0 k0 n0 o0 c0 z0 st0 R0)as(hp&Hp&Hi).
set(op:=(n2w 53):word 8).
assert(Fop:eval a Yaq=Some(ValWord(w2w op)))by exact Fetch.
assert(Pr:YeK a op)by(left;right;right;right;left;reflexivity).
destruct(YFI a out ev rec hp op Pr Fop M Fe Low Gap(proj1 Sx)Hp Hi Call)as(_&Keys&Wlow).
pose proof(proj2(YfMh input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call))as Obs.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B&S&C&Size&Limit&Lw&Fit&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->Yua a ev x).
{ intros x X b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;exact X. }
assert(Kc:forall x,((w2n rec+104<=w2n x/\w2n x<w2n ev/\scratchStart<=w2n x) \/x=(ev+n2w 88)%w \/x=(ev+n2w 136)%w) ->Yua a ev x ->memory out x=memory a x).
{ intros x X Bx.
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;destruct X as[X|[X|X]];
[rewrite Off in X by(cbn in I;intuition lia);lia| |];apply(f_equal(@w2n 64))in X;rewrite !Off in X by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Nr:x<>(rec+n2w 32)%w).
{ intro E;subst x;destruct X as[X|[X|X]];[rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
assert(Sa:scratchStart<=w2n x)by(destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]).
assert(Cls:YlY ev rec x).
{ split;[right;destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]|].
intros i I;apply Ne;cbn in I|-*;intuition. }
assert(Hd:YeF ev rec x)by(split;[intros i I;apply Ne;cbn in I;repeat destruct I as[<-|I];cbn;tauto|exact Nr]).
exact(YfNC input ctxt s0 k a out ev rec _ _ _ x D R Fn(YfNB input ctxt s0 k ev rec x(memory a x)D Fe Gap Cls Sa)Site Fetch M Fe Gap Hd(conj Sx(conj Bx eq_refl))Call). }
intros x A.
destruct(YyH a ev rec hp x(YeM a ev rec Act)Fe Hp A)as[X|X];[exact(Wlow x X)|].
pose proof(YRQ a ev rec base(w2n cap)hp(YeM a ev rec Act)Fe Hp Lw Fit
ltac:(destruct(Pl base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
exact(Kc x X(Ba x Bm)).
Qed.
End Qbhi.
Module Qbhj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QFm Qij QbaF QbVs Q6P QbRE Qoc QbaH QY Qag Qj2 Qfa Qes QaJ FrameIterationWork Qba QbZ QcM QaD Qbx Qa1 QQ QbO Qbk Qab QaE Qcr QzT QbCX Qkk QN Qat Qae.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yh dispatcher guestAst.
Import Parameters.
Import SourceSemantics.
Import QbaG.
Section Bank.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>YfB x bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Ygq7(s t:state 64 F)ev rec tail root stack l(op:word 8):w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yp9(w2n op)=true ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->evaluate(YA,s)=(None,t) ->Good s ->Good t.
Proof.
intros Before After Check Fetch M N X Run Head.
pose proof(proj1 X)as Exec.
pose proof(proj1(proj1 Exec))as Ev.
pose proof(proj2(proj1 Head)ev Ev)as(prior& (rn&L&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
destruct(YaN _ _ _ N)as((Fr&Gap&_) &_).
pose proof(YcE s ev rec Exec)as Low.
destruct(YFI s t ev rec hp op(or_introl(YfMk op Check))Fetch M Fr Low Gap(proj1 Exec)H Max Run)as(_&K&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(xinv_extended_bank_byteLog s s t root stack ev rec tail l hp(w2n op)Check Fetch M N H Max(conj X(logFields_refl s ev))Run)as(Y&_&_&Logs).
destruct(xinv_extended_bank_byteQ(Yev s ev)s t root stack ev rec tail l hp(w2n op)Check Fetch M N H Max(conj X(fun b len R=>R))Run)as(_&Del).
refine(YgWo s t ev hp hp bs pl rows n bo arr tx log buf address msg fence first lo Head Ev(proj1(proj1(proj1 Y)))_ Logs _(YgAy s t op Check M Fetch Run)_(or_intror eq_refl)Before After).
- intros b len[S|(header&cap&Slot&Data&Size&Rest)];[left;exact(Del b len S)|].
destruct(Logs header b cap Slot Data Size)as(P&R&C).
right;exists header,cap;exact(conj P(conj R(conj C Rest))).
- constructor;[exact H|unfold Yo;rewrite K by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Max)|apply K;cbn;tauto|apply K;cbn;tauto|exact D|exact B|exact W].
- exact(Yar _ _(proj1 ws_pointer_after_init) (YA,s) (proj1 M)eq_refl _ _ Run).
Qed.
End Bank.
End Qbhj.
Module Qbhk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qij Qbhj QbaF QbVs Q6P QLP Qoc QbRm Q45 QO6 QY Qag Qj2 Qfa Qes QaJ QZ QcW FrameIterationWork Qba QbZ QfQ Qak QaF QcM QaD Qbx Qa1 QQ QbO Qbk Qs5 Qab QaE Qcr QoF QP3 QN Q8I QiR Qat Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Section Short.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>YfB x bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma Ygq8(en out:state 64 F)root stack ev rec tail l(op:word 8):w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(YrK en op \/Yrz en op) ->eval en Yaq=Some(ValWord(w2w op)) ->mapped en ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->evaluate(YA,en)=(None,out) ->Good en ->Good out.
Proof.
intros Before After Short Fetch M N Live Call Head.
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof Ps as(Act&Tl&_).
pose proof(YcE en ev rec Sx)as Low.
pose proof(proj1(proj1 Sx))as Ev.
pose proof(proj2(proj1 Head)ev Ev)as(prior& (rn&L&_&_&_&_& (hp&old&fresh&warm&Hp&Al&Hi&_) &_) &_).
change(w2n hp<=scratchStart)in Hi.
destruct(YfgH en out ev rec op Short Fetch M Fe Gap(proj1 Sx)Call)as(J&Cells).
assert(Foot:(forall k,List.In k YiF ->FLOOKUP(globals out)k=FLOOKUP(globals en)k) /\
forall a,w2n a+8<=scratchStart ->memory out a=memory en a).
{ destruct Short as[E|S].
- exact(proj2(Yesu en out ev rec op E Fetch M Fe Low Gap(proj1 Sx)Call)).
- exact(proj2(Yesn en out ev rec op S Fetch M Fe Low Gap(proj1 Sx)Call)). }
destruct Foot as(Keys&W).
assert(Fields:forall i,i=8 \/i=88 \/i=136 \/i=232 ->Yj out ev i=Yj en ev i).
{ intros i I;destruct(YgCj ev rec i Fe Gap I);now apply Cells. }
assert(Bank:YdA en out ev rec).
{ destruct Short as[E|(other&Active&Test)].
- exact(YfgF en out ev rec op E Fetch M Fe Gap Sx Call).
- unfold YF in Active;rewrite(proj1(proj1 Sx))in Active;injection Active as<-.
exact(Yg4A en out ev rec op M Fe Gap Sx Test Fetch Call). }
destruct Bank as(Wo&Obs).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
assert(Own:forall a,Yed en ev a ->memory out a=memory en a).
{ intros a A;destruct(YyH en ev rec hp a(YeM en ev rec Act)Fe Hp A)as[X|X].
- apply W;lia.
- destruct(YfNd ev rec a Fe Low Gap X)as(_&Hd&_).
destruct X as[(_&Lt&_)|[->| ->]];[|apply Fields;auto|apply Fields;auto].
apply Cells;[split;[|lia]|exact Hd].
intro E;subst a;rewrite Yq in Lt by(pose proof(proj1(proj2 Fe))as Roof;change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia. }
refine(YgWo en out ev hp hp bs pl rows n bo arr tx log buf address msg fence first lo Head Ev(proj1(proj1 Wo)) (YgWn en out ev rec Act Own)_ _ J _(or_intror eq_refl)Before After).
- intros header data cap Slot Data Size.
rewrite Fields in Slot by auto.
unfold Yj in Data,Size.
rewrite Own in Data by(right;exists header;split;[exact Slot|exists 0;cbn;auto]).
rewrite Own in Size by(right;exists header;split;[exact Slot|exists 16;cbn;auto]).
exact(conj Slot(conj Data Size)).
- constructor;[exact Hp|unfold Yo;rewrite Keys by(cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Hi)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Be|intros a Bound;apply W;lia].
- exact(Yar _ _(proj1 ws_pointer_after_init) (YA,en) (proj1 M)eq_refl _ _ Call).
Qed.
Definition log_pending(s t:state 64 F)j:Prop:=YbP s t j \/ ~YbP s t j/\exists pc(b:word 8),eval s(Ya9(strlit "ev")0)=Some pc/\
eval(Ybk(Ya0 s)pc)Yaq=Some(ValWord(w2w b)) /\
List.In(w2n b)YfUq/\~YrK s b/\~Yrz s b.
Definition Ygq9(head:state 64 F)cut(C:state 64 F->Prop):Prop:=exists x y j,Qbx.driver_prefix head x/\Yam Yap x=true/\
evaluate(YU,dec_clock x)=(None,y) /\Yam Yap y=true/\
cut<=clock y/\C x/\Good(dec_clock x) /\~Good y/\
source_work YI YU(dec_clock x)=Some j/\log_pending(dec_clock x)y j.
Lemma YgqA(start head:state 64 F)lower cut(C:state 64 F->Prop):mapped head ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->lower<cut ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo x) ->YgNG bs pl rows n bo arr tx log buf address msg fence first lo head cut C ->Ygq9 head cut C.
Proof.
intros M Before After Lt Past Loss.
destruct Loss as(x&y&P&On&Run&Next&Bound&Layout&H&Bad).
destruct(YaL YI YU(dec_clock x))as(j&W).
exists x,y,j;refine(conj P(conj On(conj Run(conj Next(conj Bound(conj Layout(conj H(conj Bad(conj W _))))))))).
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
pose proof(YVL start bs pl rows n bo arr tx log buf address msg fence first lo x(Past x P On ltac:(lia)))as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &_) &_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
assert(Mx:mapped(dec_clock x))by exact(path_mapped _ _ _ _ M(Yck head x P)).
destruct(YmY _ _ _(proj1 Mx)Run W)as[Finish|(pc&u&b&w&Pc&Fetch&Call&Grade&End&Cost)];[now left|].
set(en:=Ybk(Ya0(dec_clock x))pc)in*.
pose proof(Yv4 bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)en eq_refl H)as Hen.
destruct(Yp9(w2n b))eqn:Check.
{ exfalso;apply Bad;apply(Yv4 bs pl rows n bo arr tx log buf address msg fence first lo u y End).
exact(Ygq7 bs pl rows n bo arr tx log buf address msg fence first lo(Ybk(Ya0(dec_clock x))pc)u ev rec tail root stack l b Before After Check Fetch Mx Nest Xs Call Hen). }
destruct(classic(YbP(dec_clock x)y j))as[Cleanup|Non];[now left|right;split;[exact Non|]].
exists pc,b;split;[exact Pc|split;[exact Fetch|split]].
{ apply in_map_iff;exists(N.to_nat(w2n b));split;[apply N2Nat.id|].
apply filter_In;split;[apply List.in_seq;pose proof(w2n_lt b);change(dimword 8)with 256 in*;lia|].
now rewrite N2Nat.id,Check. }
assert(No:~(YrK en b \/Yrz en b)).
{ intro Short;apply Bad;apply(Yv4 bs pl rows n bo arr tx log buf address msg fence first lo u y End).
exact(Ygq8 en u root stack ev rec tail l b Before After Short Fetch Mx Nest Xs Call Hen). }
change(~YrK en b/\~Yrz en b);tauto.
Qed.
End Short.
End Qbhk.
Module Qbhl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QxD Qij Qb4M QbaF QbVs Qbhi Q6P Qbhk Qoc QO6 QY Qag Qfa Qes QaJ QcW FrameIterationWork Qba QbZ Qak Qaj QcM QaD QtV Qgv Qbx Qa1 QQ QaK QbO Qcg Qbk Qs5 Qab QaE Qcr Qm9 QJ QP3 Qaa QN QiR QG Qat Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Section LoadCases.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 HostMemory.HostMemory=>YfB x bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YgqB(head:state 64 HostMemory.HostMemory)cut(C:state 64 HostMemory.HostMemory->Prop):Prop:=exists x y j,Qbx.driver_prefix head x/\Yam Yap x=true/\
evaluate(YU,dec_clock x)=(None,y) /\Yam Yap y=true/\
cut<=clock y/\C x/\Good(dec_clock x) /\~Good y/\
source_work YI YU(dec_clock x)=Some j/\
(YbP(dec_clock x)y j \/ ~YbP(dec_clock x)y j/\exists pc(b:word 8),eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc/\
eval(Ybk(Ya0(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) /\
List.In(w2n b)YfUq/\~YrK(dec_clock x)b/\~Yrz(dec_clock x)b/\
w2n b<>53/\w2n b<>86/\w2n b<>87).
Lemma YgqC input ctxt s0 k head lower cut(C:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->mapped head ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->lower<cut ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo x) ->YgNG bs pl rows n bo arr tx log buf address msg fence first lo head cut C ->YgqB head cut C.
Proof.
intros D start At Mh Before After Lt Past Loss.
destruct(YgqA bs pl rows n bo arr tx log buf address msg fence first lo start head lower cut C Mh Before After Lt Past Loss)as(x&y&j&PastX&On&Step&Next&Bound&Layout&H&Bad&W&Pending).
exists x,y,j;refine(conj PastX(conj On(conj Step(conj Next(conj Bound(conj Layout(conj H(conj Bad(conj W _))))))))).
destruct Pending as[Clean|(NC&pc&b&Pc&Fetch&Other)];[now left|right;split;[exact NC|]].
exists pc,b;split;[exact Pc|split;[exact Fetch|]].
destruct(classic(w2n b=53 \/w2n b=86 \/w2n b=87))as[Cases|No];[exfalso|].
2:{ destruct Other as(O&E&S);refine(conj O(conj E(conj S _)));clear - No;tauto. }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(Loop:reached QG.entry_call start Yb7 x)by exact(Yn _ _ _ _ _ _ At(Yck head x PastX)).
destruct(YeL x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YU(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(YkU _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Site.
pose proof(evaluate_clock _ _ _ _ Step)as Le;change(clock y<=clock x-1)in Le.
pose proof(YVL start bs pl rows n bo arr tx log buf address msg fence first lo x(Past x PastX On ltac:(lia)))as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &_) &_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YmY(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
pose proof(Yi3(dec_clock x)pc pc b byte Pc Pc Fetch B0)as Eq.
set(en:=Ybk(Ya0(dec_clock x))pc)in*.
assert(Men:mapped en)by exact Mx.
assert(Xen:xinv ev rec tail l en)by exact(Yhq(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs).
assert(Test:w2n byte=53 \/exists c,w2n byte=YFy c).
{ rewrite<-Eq;destruct Cases as[Num|[Num|Num]];[now left|right;exists false;exact Num|right;exists true;exact Num]. }
assert(Price:Yess byte)by(unfold Yess;clear - Test;tauto).
assert(Key:YR5(w2w byte)=true).
{ change(YR5(n2w(w2n byte))=true);apply Yete;lia. }
apply Bad;apply(Yv4 bs pl rows n bo arr tx log buf address msg fence first lo u y End).
pose proof(Yv4 bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)en eq_refl H)as Hen.
assert(Post:xinv ev rec tail l u/\forall a,Yed en ev a ->memory u a=memory en a).
{ change(eval en Yaq=Some(ValWord(n2w(w2n byte))))in B0.
destruct Test as[D53|(c&Bc)].
- rewrite D53 in B0.
exact(conj(YfNG input ctxt s0 k en u root stack ev rec tail l D Site B0 Men Nest Xen Call)
(Ygq6 input ctxt s0 k en u root stack ev rec tail l D Site B0 Men Nest Xen Call)).
- rewrite Bc in B0.
exact(conj(YfMt c en u root stack ev rec tail l B0 Men Nest Xen Call)
(Ygq5 c en u root stack ev rec tail l B0 Men Nest Xen Call)). }
destruct Post as((Wo&_&_&Lout) &Own).
pose proof Xen as(Sx& (Act&_) &_&Lin).
pose proof(YcE en ev rec Sx)as Low.
pose proof(proj2(proj1 Hen)ev Ev)as(prior& (rn&L&_&_&_&_& (hp&old&fresh&warm&Hp&Al&Hi&_) &_) &_).
destruct(YFI en u ev rec hp byte(or_introl Price)B0 Men Fr Low Gap(proj1 Sx)Hp Hi Call)as(_&Keys&Wlow).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
refine(YgWo en u ev hp hp bs pl rows n bo arr tx log buf address msg fence first lo Hen Ev(proj1(proj1 Wo)) (YgWn en u ev rec Act Own)_ _(YR9 en u _ Men B0 Key Call)_(or_intror eq_refl)Before After).
- intros header data cap Slot Data Size.
rewrite Lout,<-Lin in Slot.
unfold Yj in Data,Size.
rewrite Own in Data by(right;exists header;split;[exact Slot|exists 0;cbn;auto]).
rewrite Own in Size by(right;exists header;split;[exact Slot|exists 16;cbn;auto]).
exact(conj Slot(conj Data Size)).
- constructor;[exact Hp|unfold Yo;rewrite Keys by(clear;cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Hi)|apply Keys;clear;cbn;tauto|apply Keys;clear;cbn;tauto|exact Dom|exact Be|exact Wlow].
- exact(Yar _ _(proj1 ws_pointer_after_init) (YA,en) (proj1 Men)eq_refl _ _ Call).
Qed.
End LoadCases.
End Qbhl.
Module Qbhm.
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
Import QbEx QcI Qb4M QbaF QfM Q6P QbRc QbRB Qyq Qar QY QfQ QaF QaD Qs5 Qdv QN Qaq Qae QbNr.
Open Scope N_scope.
Local Opaque Yh evaluate.
Lemma YgqD {F}(start s t:state 64 F)ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb:YfB s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YgAr s bs tx msg fence first ->YF s ev ->YF t ev ->Ycu s ev rec ->
(forall a,Yed s ev a ->memory t a=memory s a) ->
(forall k,List.In k Yl2 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall k,List.In k rollback_counter_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->memaddrs t=memaddrs s ->be t=be s ->
(forall hp,Yo s hp ->forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->YfB t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros((Res&Pack) &Clear&Capacity) (ws&item&L&_&PW&_&Loc& (Cache&_) &_)
(P&Rt&Prefix&_)E Et Pk Keep K J W D B Words PL Before After.
pose proof Rt as(hp&old&fresh&warm&Ptr&Al&Max&BT&TF&FM&_).
specialize(Words hp Ptr).
assert(Top:Yo t hp)by(unfold Yo;rewrite K by(clear;cbn;tauto);exact Ptr).
assert(Id:forall e,YF t e ->e=ev).
{ intros e A;unfold YF in A,Et;rewrite Et in A;now injection A. }
pose proof(YgWn s t ev rec Pk Keep)as Back.
change(w2n hp<=scratchStart)in Max.
split;[split|split].
4:{ intros e Ae l0 data Slot Data Tiny;rewrite(Id e Ae)in Slot.
destruct Pk as(tab&keys&nodes&ord&max&size&stride&Name&_).
unfold Yj in Slot,Data,Tiny.
rewrite Keep in Slot by(left;exists tab;split;[exact Name|now left]).
rewrite Keep in Data by(right;exists l0;split;[exact Slot|exists 0;cbn;auto]).
rewrite Keep in Tiny by(right;exists l0;split;[exact Slot|exists 16;cbn;auto]).
exact(Capacity ev E l0 data Slot Data Tiny). }
- intros e A l data cap Slot Data Size Small Heap;rewrite(Id e A)in Slot.
destruct Pk as(tab&keys&nodes&ord&max&size&stride&Name&_).
unfold Yj in Slot,Data,Size.
rewrite Keep in Slot by(left;exists tab;split;[exact Name|now left]).
rewrite Keep in Data by(right;exists l;split;[exact Slot|exists 0;cbn;auto]).
rewrite Keep in Size by(right;exists l;split;[exact Slot|exists 16;cbn;auto]).
destruct(Res ev E l data cap Slot Data Size Small Heap)as(H&owns&R&O).
split;[exact H|exists owns;split;[|exact O]].
apply(YfbJ s t bs tx msg fence first owns P(w2n bs)R Rt Prefix(N.le_refl _));
[apply K;clear;cbn;tauto|apply K;clear;cbn;tauto|apply K;clear;cbn;tauto|exact D|exact B|].
intros h Hh;unfold Yo in Hh,Ptr;rewrite Ptr in Hh;injection Hh as<-.
intros;apply Words;lia.
- intros e A;rewrite(Id e A).
apply(packet_interval s t ev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo hp hp(Pack ev E)Ptr Top Al(conj(N.le_refl _)Max)Before After D B).
+intros key Ik;destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[apply J;clear;cbn;tauto|apply K;clear;cbn;tauto].
+intros;apply Words;lia.
+intros b len U;left;exact(Back b len U).
- intros e A(w&q&b&len&c&k&Late&Alloc&Seg&Rest);rewrite(Id e A)in Alloc.
assert(Ct:YaC t ws item).
{ destruct Cache as(h&H&_&_&Low&Ready).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
exists hp;refine(conj Top(conj Al(conj Max(conj Low _)))).
refine(Yiz s t hp hp ws item Ready(N.le_refl _)W D B _).
intros base bytes a Region Fit.
pose proof(Yk3 s hp ws item Low Ready base bytes Region).
unfold YB in Fit;apply Words;[|lia].
destruct Region as[(-> &_)|I];[lia|destruct(Loc base bytes I);lia]. }
destruct(live_cache_unique t ws item w q Ct Late)as(Ew&Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,k;exact(conj Cache(conj(Back b len Alloc)(conj Seg Rest))).
Qed.
End Qbhm.
Module Qbhn.
Import Qae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbEx QbV1 Qij Qbhl QbaK QbVs Qbhm Q6P Qoc QbRB QiE Qyq QbVo Qag Qfa Qes QaJ QcW FrameIterationWork Qba QbZ Qak Qaj QcM QaD Qbx Qa1 QQ QaK QbO Qcg Qbk Qab QaE Qcr QqQ Qm9 QJ QP3 QeN Qaa QN QhQ QiR QG Qat.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Section LogCases.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 HostMemory.HostMemory=>YfB x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Layout:=(fun start kb(x:S)=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Definition YgqE(head:S)cut(C:S->Prop)(R:S->word 8->Prop):Prop:=exists x y j,Qbx.driver_prefix head x/\Yam Yap x=true/\
evaluate(YU,dec_clock x)=(None,y) /\Yam Yap y=true/\
cut<=clock y/\C x/\Good(dec_clock x) /\~Good y/\
source_work YI YU(dec_clock x)=Some j/\
(YbP(dec_clock x)y j \/ ~YbP(dec_clock x)y j/\exists pc(b:word 8),eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc/\
eval(Ybk(Ya0(dec_clock x))pc)Yaq=Some(ValWord(w2w b)) /\
R(dec_clock x)b).
Definition YgqF(a:S)(b:word 8):Prop:=List.In(w2n b)YfUq/\~YrK a b/\~Yrz a b/\
w2n b<>53/\w2n b<>86/\w2n b<>87.
Lemma YgqG(start head:S)lower cut kb(R NextR:S->word 8->Prop):mapped start ->reached QG.entry_call start driver head ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->lower<cut ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo x) ->
(forall x y j pc b u root stack ev rec tail l,let en:=Ybk(Ya0(dec_clock x))pc in
Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->cut<=clock y ->source_work YI YU(dec_clock x)=Some j ->~YbP(dec_clock x)y j ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->R(dec_clock x)b ->reached QG.entry_call start YA en ->mapped en ->eval en Yaq=Some(ValWord(w2w b)) ->evaluate(YA,en)=(None,u) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->Ycr en bs tx msg fence first((ev,rec)::tail) ->YgAr en bs tx msg fence first ->Layout start kb en ->Good en ->~Good u ->NextR(dec_clock x)b) ->YgqE head cut(Layout start kb)R ->YgqE head cut(Layout start kb)NextR.
Proof.
intros M At Before After Lt Past Filter(x&y&j&PastX&On&Step&Next&Bound&LayoutX&H&Bad&W&Pending).
exists x,y,j;refine(conj PastX(conj On(conj Step(conj Next(conj Bound(conj LayoutX(conj H(conj Bad(conj W _))))))))).
destruct Pending as[Clean|(NC&pc&b&Pc&Fetch&Other)];[now left|right;split;[exact NC|]].
exists pc,b;split;[exact Pc|split;[exact Fetch|]].
assert(Loop:reached QG.entry_call start Yb7 x)by exact(Yn _ _ _ _ _ _ At(Yck head x PastX)).
destruct(YeL x On)as(w&G&Pos&Cl).
assert(Iter:reached QG.entry_call start YU(dec_clock x))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Cl)).
pose proof(path_mapped _ _ _ _ M Iter)as Mx.
pose proof(YkU _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Site.
pose proof(evaluate_clock _ _ _ _ Step)as Le;change(clock y<=clock x-1)in Le.
pose proof(YVL start bs pl rows n bo arr tx log buf address msg fence first lo x(Past x PastX On ltac:(lia)))as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YmY(dec_clock x)y j(proj1 Mx)Step W)as[Clean|(p&u&byte&j' &P0&B0&Call&W' &End&Cost)];[contradiction|].
rewrite Pc in P0;injection P0 as<-.
set(en:=Ybk(Ya0(dec_clock x))pc)in*.
apply(Filter x y j pc b u root stack ev rec tail l PastX On Step Next Bound W NC Pc Other Site Mx Fetch Call Nest).
- exact(Yhq(dec_clock x)en root stack ev rec tail l Nest eq_refl eq_refl Xs).
- exact(Yku(dec_clock x)en _ _ _ _ _ _ eq_refl eq_refl eq_refl eq_refl(CR ev rec tail(conj Ev(conj Cur Spill)))).
- exact(owned_packet_frame(dec_clock x)en _ _ _ _ _ eq_refl Owned).
- exact(Yjj start x en bs pl rows n bo arr tx log buf address msg fence first lo kb Before After eq_refl LayoutX).
- exact(Yv4 bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)en eq_refl H).
- intro Hu;apply Bad;exact(Yv4 bs pl rows n bo arr tx log buf address msg fence first lo u y End Hu).
Qed.
Definition YgqH(a:S)(b:word 8):Prop:=YgqF a b/\~Ykn b.
Lemma YgqI input ctxt s0 k head lower cut kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->YhA start pl ->w2n pl+64<=w2n bs ->mapped head ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->lower<cut ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo x) ->YgNG bs pl rows n bo arr tx log buf address msg fence first lo head cut(Layout start kb) ->YgqE head cut(Layout start kb)YgqH.
Proof.
intros D start At Digits PL Mh Before After Lt Past Loss.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
refine(YgqG start head lower cut kb YgqF YgqH M At Before After Lt Past _(YgqC bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k head lower cut(Layout start kb)D At Mh Before After Lt Past Loss)).
intros x y j pc b u root stack ev rec tail l en Pr On Step Next Bound W NC Pc Other Site Men Fetch Call Nest Xen Cen Prefix LayoutEn Hen Bad.
split;[exact Other|intro Ar;apply Bad].
destruct(YgWu b Ar)as(Check&Price).
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Placed:Ycl en).
{ exists ev,rec;exact(conj Fr(conj(YcE en ev rec(proj1 Xen))(conj Gap(proj1(proj1 Xen))))). }
destruct(YgLf input ctxt s0 k en u b pl D M Site Ar Fetch Call Digits Placed)as(_&Keys&_&J&Mem).
pose proof(YfbI input ctxt s0 k en u root stack ev rec tail l _ bs tx msg fence first D Site Check Price Fetch Men Nest Xen Cen Call)as Xu.
pose proof(YgWv input ctxt s0 k en u root stack ev rec tail l _ bs tx msg fence first D Site Check Price Fetch Men Nest Xen Cen Call)as Own.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
refine(YgqD start en u ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb Hen LayoutEn Prefix(proj1(proj1(proj1 Xen))) (proj1(proj1(proj1 Xu))) (proj1(proj1(proj2 Xen)))Own(fun key I=>Keys key(in_or_app _ _ _(or_introl I)))J(Yar _ _(proj1 ws_pointer_after_init) (YA,en) (proj1 Men)eq_refl _ _ Call)Dom Be _ PL Before After).
intros hp Ptr a LowA HighA.
destruct Prefix as(Pw& (top&_&_&_&Pt&_&Max&_) &_).
unfold Yo in Ptr,Pt;rewrite Pt in Ptr;injection Ptr as<-.
change(w2n top<=scratchStart)in Max;apply Mem;lia.
Qed.
End LogCases.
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
Import asm.
Import lemmas.
Import SourceSemantics.
Import QTY QbUw Qij QcI QbRB Qyq QEP Qag QUe Qfa Qb0 QaJ Qap Qaj Qa7 QayX Qwo QCC QQ Qbk QJ QoF QN Qaq QG Qaz Qbv Qfj Qae QbDb Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst dispatcher.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydm YA=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgqJ input ctxt s0 k(a out:state 64 HostMemory.HostMemory)ev rec op
bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->
(op=64 \/op=92) ->eval a Yaq=Some(ValWord(n2w op)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->Yaz a ev rec ->YgAr a bs tx msg fence first ->storage_layout start a bs pl rows n bo arr tx log buf address msg fence first lo kb ->FLOOKUP(globals a)Yef=Some(ValWord kb) ->evaluate(YA,a)=(None,out) ->exists ws item,YaC a ws item/\YaC out ws item.
Proof.
intros D start Site Cases Fetch M Fe Gap Sx(P&Rp&Pfx&Pk)
(ws&item&Ls&Work&PW&Placed&Loc& (Cache&KeyAway&BufAway&_) &_)Kb Call.
exists ws,item;split;[exact Cache|].
pose proof(Yla a ws bs item Cache Placed)as(_&Span).
destruct Cache as(hp&Hp&Al&Max&Low&Ready).
pose proof Rp as(h&_&_&_&Ptr&_&_&BT&TF&FM&MF&FH&Bs&Ts&_).
assert(h=hp)by(unfold Yo in Ptr;rewrite Hp in Ptr;injection Ptr;auto).
subst h.
change(w2n hp<=scratchStart)in Max.
assert(Lb:w2n bs+80<=scratchStart)by lia.
pose proof(YcE a ev rec Sx)as Rec.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Effect:(forall key,List.In key YiF ->FLOOKUP(globals out)key=FLOOKUP(globals a)key) /\
forall b len x,YnZ ws item b len ->YB b len x ->memory out x=memory a x).
{ destruct Cases as[->| ->].
- destruct(YgLV start a out ev rec _ bs Ms Site ancestor_byte_checked Fetch Fe Rec Gap(proj1 Sx)Bs Lb Call)as(_&Keys&Mem).
split;[exact Keys|].
intros b len x I Fit;pose proof(Yk3 a hp ws item Low Ready b len I).
unfold YB in Fit;apply Mem;[|lia].
unfold YOY;destruct I as[(-> & ->)|I];[lia|destruct(Loc b len I);lia].
- destruct(YKh input ctxt s0 k a D Site)as(block&key&Al0&B&K&Space).
rewrite Bs in B;injection B as<-.
rewrite Kb in K;injection K as<-.
pose proof(Yfw input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(change(w2n Yz)with scratchStart;lia))as(Ok1&Ok2).
assert(Sk:forall q u,reached YA a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylm input ctxt s0 k a q u D Site R)as(b' &B' &K').
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(Y6G input ctxt s0 k a out ev rec kb(YE bs)D Site Fetch Fe Rec Gap(proj1 Sx)Kb Sk ltac:(lia)ltac:(lia)Call)as(_&Keys&Mem).
split;[exact Keys|].
intros b len x I Fit;pose proof(Yk3 a hp ws item Low Ready b len I).
specialize(KeyAway b len I);specialize(BufAway b len I).
unfold YB in Fit;unfold YV in KeyAway,BufAway;apply Mem;[unfold YS5;split;lia|lia]. }
destruct Effect as(Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
exists hp;split;[unfold Yo;rewrite Keys by(clear;cbn;tauto);exact Hp|].
refine(conj Al(conj Max(conj Low(Yiz a out hp hp ws item Ready(N.le_refl _)_ Dom Be Keep)))).
exact(Yar _ _(proj1 ws_pointer_after_init) (YA,a) (proj1 M)eq_refl _ _ Call).
Qed.
End Qbho.
Module Qbhp.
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
Import QOd QTY QHL Q45 QO6 Qag Qfa Qes QaJ QZ QfQ Qaj Qa7 QayX Qwo QCC QQ QbO Qbk Qs5 QwS QiJ QJ QeN Qkk QN Qaq QG QkJ Qaz Qbv Qfj Qae QbDb Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst dispatcher.
Local Example tload_keeps_bs:keeps_key(strlit "bs")Ydm YA=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgqK input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l op bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->YfK8 op=true ->Y0b op=true ->eval a Yaq=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Ycr a bs tx msg fence first((ev,rec)::tail) ->evaluate(YA,a)=(None,out) ->forall x,Yed a ev x ->memory out x=memory a x.
Proof.
intros D start Site Check Priced Fetch M N Live C Call.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcE a ev rec Sx)as Low.
pose proof C as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yz)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
pose proof Ps as(Act&Tl&_).
destruct(YfNc start a out ev rec op bs Ms Site Check Fetch Fe Low Gap(proj1 Sx)Bs Lb Call)as(_&Keys&Wint).
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->Yua a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->Yev a p b len ->forall x,YB b len x ->w2n bs+72<=w2n x/\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_&Mb).
assert(Pp:YBU a p r)by(destruct I as[E|I];[injection E as<- <-;exact(YeM a ev rec Act)|exact(YeM a p r(Tl p r I))]).
destruct(YHd a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yo in Hp;rewrite Hp in H;injection H as<-.
unfold YB in Cw;split;lia. }
intros x A.
destruct(YyH a ev rec hp x(YeM a ev rec Act)Fe Hp A)as[X|X].
+destruct(YJH a ev rec hp x(YeM a ev rec Act)Fe Hp A X)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x S1 S2).
+pose proof(YRQ a ev rec base(w2n cap)hp(YeM a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
destruct(YfNd ev rec x Fe Low Gap X)as(Cls&Hd&Sa).
assert(Rm:w2n bs+72<=w2n x)by lia.
exact(YfNZ start a out ev rec x bs op Ms Site Check Fetch Fe Gap Cls Hd Bs Lb(or_intror Rm)(conj Sx(conj(Ba x Bm)eq_refl))Call).
Qed.
Theorem YgqL input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(n2w 92)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Ycr a bs tx msg fence first((ev,rec)::tail) ->evaluate(YA,a)=(None,out) ->forall x,Yed a ev x ->memory out x=memory a x.
Proof.
intros D start Site Fetch M N Live C Call.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcE a ev rec Sx)as Low.
pose proof C as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
change(w2n Yz)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YKh input ctxt s0 k a D Site)as(block&kb&Al0&B&Kb&Space).
rewrite Bs in B;injection B as<-.
pose proof(Yfw input ctxt s0 k a bs tx D Site Bs Ts BT ltac:(change(w2n Yz)with scratchStart;lia))as(Ok1&Ok2).
assert(Sk:forall q u,reached YA a q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ylm input ctxt s0 k a q u D Site R)as(b' &B' &K').
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 M)tload_keeps_bs R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
assert(KF:w2n kb+32<=scratchStart)by lia.
assert(SF:w2n(YE bs)+52<=scratchStart)by lia.
pose proof Ps as(Act&Tl&_).
destruct(Y6G input ctxt s0 k a out ev rec kb(YE bs)D Site Fetch Fe Low Gap(proj1 Sx)Kb Sk KF SF Call)as(_&Keys&Wint).
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->Yua a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->Yev a p b len ->forall x,YB b len x ->YS5 kb(YE bs)x/\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_&Mb).
assert(Pp:YBU a p r)by(destruct I as[E|I];[injection E as<- <-;exact(YeM a ev rec Act)|exact(YeM a p r(Tl p r I))]).
destruct(YHd a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yo in Hp;rewrite Hp in H;injection H as<-.
unfold YB in Cw;split;[split;right;lia|lia]. }
intros x A.
destruct(YyH a ev rec hp x(YeM a ev rec Act)Fe Hp A)as[X|X].
+destruct(YJH a ev rec hp x(YeM a ev rec Act)Fe Hp A X)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x S1 S2).
+pose proof(YRQ a ev rec base(w2n cap)hp(YeM a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
destruct(YfNd ev rec x Fe Low Gap X)as(Cls&Hd&Sa).
exact(YfUN input ctxt s0 k a out ev rec x D Site Fetch M Fe Gap Cls Hd Sa(conj Sx(conj(Ba x Bm)eq_refl))Call).
Qed.
End Qbhp.
Module Qbhq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QTY QHL Qb4M Qbhn QbaF Qbho Qbhp QfM Q6P QbRd Qoc QbRc Qyq Q45 Qar QY QUe Qes QaJ Qba QaF Qaj QcM QaD Qbx Qa1 QQ QaK QbO Qbk Qs5 QJ QN Qaq QG Qaz Qae QbDb QbNr.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Section LogCases.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 HostMemory.HostMemory=>YfB x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Layout:=(fun start kb(x:S)=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Definition YgqM(a:S)(b:word 8):Prop:=YgqH a b/\~(w2n b=64 \/w2n b=92).
Lemma YgqN input ctxt s0 k head lower cut kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->
(forall p x,reached driver head p x ->FLOOKUP(globals x)Yef=Some(ValWord kb)) ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->lower<cut ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo x) ->YgqE bs pl rows n bo arr tx log buf address msg fence first lo head cut(Layout start kb)YgqH ->YgqE bs pl rows n bo arr tx log buf address msg fence first lo head cut(Layout start kb)YgqM.
Proof.
intros D start At Stable Key Before After Lt Past Loss.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
refine(YgqG bs pl rows n bo arr tx log buf address msg fence first lo start head lower cut kb
YgqH YgqM M At Before After Lt Past _ Loss).
intros x y j pc b u root stack ev rec tail l en Pr On Step Next Bound W NC Pc Other Site Men Fetch Call Nest Xen Cen Prefix LayoutEn Hen Bad.
split;[exact Other|intro Cases;apply Bad].
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
set(op:=w2n b)in Cases.
change(eval en Yaq=Some(ValWord(n2w op)))in Fetch.
destruct(YgqJ input ctxt s0 k en u ev rec op bs pl rows n bo arr tx log buf address msg fence first lo kb
D Site Cases Fetch Men Fr Gap(proj1 Xen)Prefix LayoutEn(Stable _ _(Yck head x Pr))Call)as(ws&item&Cache&Late).
destruct(lookup_effects input ctxt s0 k en u ev rec op bs tx msg fence first D Site Cases Fetch Men Fr Gap(proj1 Xen)Prefix Call)as(Order&Keys&Fields&Keep).
pose proof(YR9 en u _ Men Fetch(YgCH op Cases)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
assert(Post:xinv ev rec tail l u/\forall a,Yed en ev a ->memory u a=memory en a).
{ destruct Cases as[Eq|Eq];rewrite Eq in Fetch.
- assert(Pz:Y0b(n2w 64)=true)by(vm_compute;reflexivity).
exact(conj(YfNe input ctxt s0 k en u root stack ev rec tail l(n2w 64)bs tx msg fence first D Site ancestor_byte_checked Pz Fetch Men Nest Xen Cen Call)
(YgqK input ctxt s0 k en u root stack ev rec tail l(n2w 64)bs tx msg fence first D Site ancestor_byte_checked Pz Fetch Men Nest Xen Cen Call)).
- exact(conj(YfUZ input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first D Site Fetch Men Nest Xen Cen Call)
(YgqL input ctxt s0 k en u root stack ev rec tail l bs tx msg fence first D Site Fetch Men Nest Xen Cen Call)). }
destruct Post as(Xu&Own).
destruct Prefix as(Pw&Rt&Pfx&Pk).
pose proof Rt as(hp&_&_&_&H&A&Max&BT&TF&FM&MF&FH&_).
assert(Top:Yo u hp)by(unfold Yo;rewrite Keys by(clear;cbn;tauto);exact H).
pose proof(proj1(proj1(proj1 Xen)))as E.
pose proof(proj1(proj1(proj1 Xu)))as Et.
pose proof(proj1(proj1(proj2 Xen)))as Full.
assert(Id:forall e,YF u e ->e=ev).
{ intros e Ae;unfold YF in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(YgWn en u ev rec Full Own)as Back.
destruct Hen as((Res&Pack) &Clear&Capacity).
split;[split|split].
4:{ intros e Ae l0 data Slot Data Tiny;rewrite(Id e Ae)in Slot.
destruct Full as(tab&keys&nodes&ord&max&size&stride&Name&_).
unfold Yj in Slot,Data,Tiny.
rewrite Own in Slot by(left;exists tab;split;[exact Name|now left]).
rewrite Own in Data by(right;exists l0;split;[exact Slot|exists 0;cbn;auto]).
rewrite Own in Tiny by(right;exists l0;split;[exact Slot|exists 16;cbn;auto]).
exact(Capacity ev E l0 data Slot Data Tiny). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
destruct Full as(tab&keys&nodes&ord&max&size&stride&Name&_).
unfold Yj in Slot,Data,Size.
rewrite Own in Slot by(left;exists tab;split;[exact Name|now left]).
rewrite Own in Data by(right;exists header;split;[exact Slot|exists 0;cbn;auto]).
rewrite Own in Size by(right;exists header;split;[exact Slot|exists 16;cbn;auto]).
destruct(Res ev E header data cap Slot Data Size Small Heap)as(High&owns&R&O).
split;[exact High|exists owns;split;[|exact O]].
apply(YfUY en u bs tx msg fence first owns Pw R Rt Pfx Pk Order);
[apply Keys;clear;cbn;tauto|apply Keys;clear;cbn;tauto|apply Keys;clear;cbn;tauto|exact Dom|exact Be|exact Fields|exact Keep].
- intros e Ae;rewrite(Id e Ae).
apply(YgCG en u ev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo hp hp(Pack ev E)H Top A(conj(N.le_refl _)Max)Before After Dom Be).
+intros key Ik;destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[apply J;clear;cbn;tauto|apply Keys;clear;cbn;tauto].
+exact Fields.
+intros a Cell;apply(Keep hp H);unfold YB in Cell;lia.
+intros base len a Low Hi Cell Apart.
assert(Reg:YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first(YE bs)64)by(left;left;right;right;right;left;left;left;split;reflexivity).
specialize(Apart _ _ Reg);apply(Keep hp H);unfold YB,YV in*;lia.
+intros base len Alloc;left;exact(Back base len Alloc).
- intros e Ae(w&q&base&len&c&z&OtherCache&Alloc&Seg&Rest);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique u ws item w q Late OtherCache)as(Ew&Eq);subst w q.
apply(Clear ev E);exists ws,item,base,len,c,z;exact(conj Cache(conj(Back base len Alloc)(conj Seg Rest))).
Qed.
End LogCases.
End Qbhq.
Module Qbhr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb4M QoU Qbhn Qbhq QbaN QbRj QbRk Qyq Qav Qfa Qb0 QaJ FrameIterationWork Qba Qap QbZ QaF QbK Qaj QcM QaD QQ QaK Qnu QbO Qbk Qi2 QiC Qai Qcw QJ Qaa QN QG Qau.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Section LogCases.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Layout:=(fun start kb(x:S)=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Definition YgqO(en u:S)ev rec(op:word 64):Prop:=YR5 op=true/\YF u ev/\
(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k) /\
(forall a,w2n a+8<=scratchStart ->memory u a=memory en a) /\YgX1 en u ev rec.
Lemma YgqP input ctxt s0 k head lower bound cut kb(R NextR:S->word 8->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->lower<=bound ->bound<cut ->YBe start head bs pl rows n bo arr tx log buf address msg fence first lo bound ->
(forall x pc u ev rec(b:word 8),let en:=Ybk(Ya0(dec_clock x))pc in reached QG.entry_call start YA en ->eval en Yaq=Some(ValWord(w2w b)) ->mapped en ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yaz en ev rec ->Yad en ev ->Y8 en ->evaluate(YA,en)=(None,u) ->R(dec_clock x)b ->~NextR(dec_clock x)b ->YgqO en u ev rec(w2w b)) ->YgqE bs pl rows n bo arr tx log buf address msg fence first lo head cut(Layout start kb)R ->YgqE bs pl rows n bo arr tx log buf address msg fence first lo head cut(Layout start kb)NextR.
Proof.
intros D start U P At Before After BoundLe Lt Past Acts Loss.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
refine(YgqG bs pl rows n bo arr tx log buf address msg fence first lo start head bound cut kb
R NextR M At Before After Lt(fun x Pr On L=>proj1(Past x Pr On L))_ Loss).
intros x y j pc b u root stack ev rec tail l en Pr On Step Next Bound W NC Pc Other Site Men Fetch Call Nest Xen Cen Prefix LayoutEn Hen Bad.
apply NNPP;intro Fail;apply Bad.
pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
pose proof(Yn _ _ _ _ _ _ At(Yck head x Pr))as Visit.
pose proof(Ymp start x Yb7 lower M(Yae guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Past x Pr On ltac:(lia))as(_& (e&r&tl&rt&st&L&_&_&_&_&Buf&_) &_).
pose proof(proj1(proj1(proj1 Xen)))as Act;change(YF x ev)in Act.
pose proof(proj1(proj1 L))as E;unfold YF in E,Act;rewrite E in Act;injection Act as ->.
destruct(Acts x pc u ev rec b Site Fetch Men Fr(YcE en ev rec(proj1 Xen))Gap(proj1 Xen)Buf Arena Call Other Fail)as(Check&Active&Keys&Low&Cells).
exact(YgX3 start en u root stack ev rec tail l _ bs pl rows n bo arr tx log buf address msg fence first lo kb
Before After Men Nest Xen Fetch Call LayoutEn Hen Check Active Keys Low Cells).
Qed.
End LogCases.
Definition YgqQ(a:state 64 HostMemory.HostMemory)(b:word 8):Prop:=YgqM a b/\~(w2n b=81 \/exists rev,w2n b=YK7 rev).
Lemma YgqR input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
forall x pc u ev rec(b:word 8),let en:=Ybk(Ya0(dec_clock x))pc in
reached QG.entry_call start YA en ->eval en Yaq=Some(ValWord(w2w b)) ->mapped en ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yaz en ev rec ->Yad en ev ->Y8 en ->evaluate(YA,en)=(None,u) ->YgqM(dec_clock x)b ->~YgqQ(dec_clock x)b ->YgqO en u ev rec(w2w b).
Proof.
intros D start x pc u ev rec b en Site Fetch M Fr Low Gap Sx Buf Arena Call R Fail.
assert(Kind:w2n b=81 \/exists rev,w2n b=YK7 rev)by(apply NNPP;intro N;exact(Fail(conj R N))).
unfold YgqO;unfold w2w in Fetch|-*.
destruct Kind as[Eq|(rev&Eq)];rewrite Eq in Fetch|-*.
- destruct(YfNw en u ev rec Fetch M Fr Low Gap(proj1 Sx)Buf Arena Call)as(St&Keys&W).
refine(conj YgCV(conj(proj1 St)(conj Keys(conj W _)))).
intros a Cls Hd Ra N32 N40 _ Cell.
exact(YfNu en u ev rec a Fetch M Fr Gap Cls Hd Ra N32 N40 Buf Arena Cell Call).
- destruct(YfPR input ctxt s0 k en u rev ev rec D Site Fetch M Fr Low Gap Sx Buf Arena Call)as(St&Keys&W).
refine(conj(YgCb rev)(conj(proj1 St)(conj Keys(conj W _)))).
intros a Cls Hd Ra N32 N40 Out Cell.
exact(YfPP input ctxt s0 k en u rev ev rec a D Site Fetch M Fr Gap Cls Hd Ra N32 N40 Out Buf Arena Cell Call).
Qed.
End Qbhr.
Module Qbhs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qij Qb4M QoU Qbhn Qbhm QbaN Qbhr QbaO QiM QgR QfP QfL QiE Qyq Qag Qav Qfa Qan QaJ Qba QfQ QaF Qaj QcM QaD Qoo QQ QaK QbO Qbk Qai Qcw QJ QP3 Qkk Qaa QN Qaq QG Qae.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yh dispatcher guestAst.
Import ListNotations.
Definition YgqS(s:state 64 HostMemory.HostMemory)(op:word 8):Prop:=YgqQ s op/\List.In(w2n op)Yfr.
Lemma YgqT s op:YgqQ s op ->YHL(w2n op).
Proof.
intros((((B&_&_&F&J&I) &NA) &NL) &_).
assert(In:List.In(w2n op)YgCw).
{ refine(YgCz(fun n=>negb(existsb(N.eqb n)YgCv)) (w2n op)YfUq B _).
apply Bool.negb_true_iff;destruct(existsb _ _)eqn:E;[|reflexivity].
apply existsb_exists in E as(v&Iv&Eq);apply N.eqb_eq in Eq;subst v;exfalso.
unfold YgCv in Iv;apply in_app_iff in Iv as[Bytes|Ar].
- destruct Bytes as[H|[H|[H|[H|[H|[]]]]]];[exact(F(eq_sym H))|apply NL;left;exact(eq_sym H)|exact(J(eq_sym H))|exact(I(eq_sym H))|apply NL;right;exact(eq_sym H)].
- apply NA;now apply in_app_iff in Ar. }
destruct(YgCy _ In)as[H|H];[right;right;now left|].
destruct(YgCq _ H)as[A|[A|A]];[now left|right;now left|right;right;now right].
Qed.
Section LogCases.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Layout:=(fun start kb(x:S)=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma YgqU input ctxt s0 k head lower bound cut kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start driver head ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->lower<=bound ->bound<cut ->YBe start head bs pl rows n bo arr tx log buf address msg fence first lo bound ->Yra head bound ->YgqE bs pl rows n bo arr tx log buf address msg fence first lo head cut(Layout start kb)YgqQ ->YgqE bs pl rows n bo arr tx log buf address msg fence first lo head cut(Layout start kb)YgqS.
Proof.
intros D start U P At Sponge PL Before After BoundLe Lt Past Credit Loss.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
refine(YgqG bs pl rows n bo arr tx log buf address msg fence first lo start head bound cut kb
YgqQ YgqS M At Before After Lt(fun x Pr On L=>proj1(Past x Pr On L))_ Loss).
intros x y j pc b u root stack ev rec tail l en Pr On Step Next Bound W NC Pc Other Site Men Fetch Call Nest Xen Cen Prefix LayoutEn Hen Bad.
split;[exact Other|].
destruct(classic(Ymy en(w2n b)))as[Kind|No].
2:{ destruct(YgFp en(w2n b)No(YgqT _ _ Other))as[In|(_&Fail)];[exact In|].
pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
exfalso;exact(proj2(proj2(YqM x en(Credit x Pr On ltac:(lia))eq_refl))_ Fail). }
exfalso;apply Bad.
pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
pose proof(Yn _ _ _ _ _ _ At(Yck head x Pr))as Visit.
pose proof(Ymp start x Yb7 lower M(Yae guestAst _ s0 D)U P eq_refl Visit ltac:(lia))as Arena.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Past x Pr On ltac:(lia))as(_& (e&r&tl&rt&st&L&_&_&_&_&Buf&_) &_).
pose proof(proj1(proj1(proj1 Xen)))as Act;change(YF x ev)in Act.
pose proof(proj1(proj1 L))as E;unfold YF in E,Act;rewrite E in Act;injection Act as ->.
pose proof(YSl start en M(Yae guestAst _ s0 D)Site)as KR.
pose proof(YcE en ev rec(proj1 Xen))as Low.
pose proof Prefix as(Pw& (hp&old&fresh&warm&Ptr&Al&Max&BT&TF&FM&_) &_).
destruct(YgFm input ctxt s0 k en u(w2n b)ev rec hp D Site Kind KR Men Arena(proj1 Xen)Buf Fetch Fr Low Gap Ptr Max Call)as(St&Keys&Mem).
destruct(YgX4 input ctxt s0 k en u(w2n b)ev rec D Site Kind(proj2 Other)KR Men Arena(proj1 Xen)Buf Fetch Fr Low Gap Call)as(Check&Cells).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
pose proof(proj1(proj1(proj2 Xen)))as Full.
refine(YgqD start en u ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb Hen LayoutEn Prefix(proj1(proj1(proj1 Xen))) (proj1 St)Full _ Keys(YR9 en u _ Men Fetch Check Call)
(Yar _ _(proj1 ws_pointer_after_init) (YA,en) (proj1 Men)eq_refl _ _ Call)Dom Be _ PL Before After).
- apply(YgX2 en u root stack ev rec tail l hp Nest Xen Ptr Cells).
intros a A Fit.
destruct(YJH en ev rec hp a(YeM en ev rec Full)Fr Ptr A Fit)as(base&len&R&Cw).
destruct Cen as(owns&_&Res).
pose proof(proj2(Res ev rec(or_introl eq_refl)base len R)).
unfold YB in Cw;apply Mem;lia.
- intros h H a Lw Hi;unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-;apply Mem;lia.
Qed.
End LogCases.
End Qbhs.
Module Qbht.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbhn QbRF Qoc Qbd2 Qbb5 Qbd1 QbbA QbbF Qdb QJ9 QY Qj2 Qfa QaJ QZ FrameIterationWork QbZ QSD QtV QQ QbO Qbk QaE Qcr QzT QJ Qaa QN QG Qat Qau.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Lemma saved_load_dispatch input ctxt s0 k(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped s ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->reached QG.entry_call start YA s ->
(w2n op=53 \/exists c,w2n op=YFy c) ->eval s Yaq=Some(ValWord(w2w op)) ->evaluate(YA,s)=(None,t) ->YoW bs tx msg fence first s ->YoW bs tx msg fence first t.
Proof.
intros D start M(((B&X) &_) & (P&Rt&Prefix&_) &_)Site Test Fetch Run Saved.
destruct B as(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcE s ev rec Live)as Low.
assert(Price:YeK s op)by(left;right;right;right;destruct Test as[Hit|Hit];[now left|right;now left]).
assert(Bank:YdA s t ev rec).
{ change(eval s Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Test as[Data|(c&Jump)].
- rewrite Data in Fetch;exact(YfMh input ctxt s0 k s t ev rec D Site Fetch M Fr Gap Live Run).
- rewrite Jump in Fetch;exact(YfLi c s t ev rec Fetch M Fr Gap Live Run). }
refine(YgYd s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest Full(proj1(proj1 Bank)) (proj2 Bank)_ _ _ Saved).
- intros owns R;exact(proj1(YfMj s t ev rec op bs tx msg fence first owns Price Fetch M Fr Low Gap(proj1 Live)Run R)).
- destruct Rt as(h&_&_&_&Hp&_&Max&_&_&_&Msg&Bound&_).
intros i I;unfold Yj;apply(proj2(proj2(YFI s t ev rec h op Price Fetch M Fr Low Gap(proj1 Live)Hp Max Run))).
assert(i<=160)by(cbn in I;lia);rewrite Yq by(pose proof(w2n_lt h);lia);lia.
- intros i I;destruct(YAe ev rec i Fr Gap I)as(A&Hand).
set(a:=(rec+n2w i)%w).
assert(Off:w2n a=w2n rec+i)by(apply Yq;pose proof(w2n_lt ev);lia).
assert(Watch:saved_observation ev rec a)by(left;exists i;split;[lia|reflexivity]).
change(eval s Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Test as[Data|(c&Jump)].
+rewrite Data in Fetch;destruct calldata_nullary_route as(R&Fn).
exact(Ygdz input ctxt s0 k s t ev rec _ _ _ a D R Fn(Ygdy input ctxt s0 k ev rec a(memory s a)D Fr Gap Watch ltac:(lia))Site Fetch M Fr Gap Hand(conj Live eq_refl)Run).
+rewrite Jump in Fetch.
refine(Ygdw c s t ev rec a Fetch M Fr Gap Watch _ Hand(conj Live eq_refl)Run).
intro Eq;apply(f_equal w2n)in Eq;rewrite Off,Yq in Eq by(pose proof(w2n_lt ev);lia);lia.
Qed.
Theorem YgqV input ctxt s0 k(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped s ->reached QG.entry_call start YU s ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbS start s ->Y8 s ->evaluate(YU,s)=(None,t) ->source_work YI YU s=Some j ->YoW bs tx msg fence first s ->
~YoW bs tx msg fence first(dec_clock t) ->Yrc s t j YgqF.
Proof.
intros D start M At Sep Bank Arena Run Work Saved Bad.
destruct(YgYg start s t bs pl rows n bo arr tx log buf address msg fence first lo j
M Sep Bank Arena Run Work Saved Bad)as[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other&Early&Short)];[now left|right].
set(en:=Ybk(Ya0 s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other(conj Early(conj Short _)))))))).
assert(No:~(w2n op=53 \/exists c,w2n op=YFy c)).
{ intro Test;apply Bad;apply(YI4 bs tx msg fence first t(dec_clock t)eq_refl).
apply(YI4 bs tx msg fence first u t End).
exact(saved_load_dispatch input ctxt s0 k en u bs pl rows n bo arr tx log buf address msg fence first lo op D M(YzU start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Yt6 start s en eq_refl(N.le_refl _)Bank)Sep)
(Yn _ _ _ _ _ _ At Site)Test Fetch Call(YI4 bs tx msg fence first s en eq_refl Saved)). }
exact(conj(fun E=>No(or_introl E))(conj(fun E=>No(or_intror(ex_intro _ false E)))(fun E=>No(or_intror(ex_intro _ true E))))).
Qed.
End Qbht.
Module Qbhu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbEx QbDa Qwk QbaK Qbhn QbRF Qoc QiE QbgC Qbb5 Qbht QbbA QbbF Qdb QY Qfa QaJ QZ FrameIterationWork QbZ Qmp QQ QbO Qbk QaE QJ Qaa QN QG Qat Qae Qau Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Lemma YgqW input ctxt s0 k(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped s ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->reached QG.entry_call start YA s ->Ykn op ->eval s Yaq=Some(ValWord(w2w op)) ->evaluate(YA,s)=(None,t) ->YoW bs tx msg fence first s ->YoW bs tx msg fence first t.
Proof.
intros D start M(((B&X) &_) & (P&Rt&Prefix&_) &_)Site Test Fetch Run Saved.
destruct B as(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcE s ev rec Live)as Low.
destruct(YgWu op Test)as(Check&Priced).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Max&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yz)with scratchStart in Max.
destruct(Y5H input ctxt s0 k s D Site)as(bsg&ws&Bsg&W&Fit).
rewrite Bs in Bsg;injection Bsg as<-.
destruct(YfbH input ctxt s0 k s t ev rec _ ws D Site Check Fetch Fr Low Gap(proj1 Live)W Run)as(_&Keys&Keep).
pose proof(YTi input ctxt s0 k s t ev rec(w2w op)D Site Priced Fetch M Fr Gap Live Run)as Bank.
refine(YgYd s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest Full(proj1(proj1 Bank)) (proj2 Bank)_ _ _ Saved).
- intros owns R;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
apply(YfUH s t bs tx msg fence first owns P(w2n bs)R Rt Prefix(N.le_refl _));
[apply Keys;cbn;tauto|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Be|].
intros h H a L A;unfold Yo in H,Hp;rewrite Hp in H;injection H as<-;apply Keep;lia.
- intros i I;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
- intros i I;destruct(YAe ev rec i Fr Gap I)as(A&Hand).
set(a:=(rec+n2w i)%w).
assert(Off:w2n a=w2n rec+i)by(apply Yq;pose proof(w2n_lt ev);lia).
assert(Watch:saved_observation ev rec a)by(left;exists i;split;[lia|reflexivity]).
exact(Ygmm input ctxt s0 k s t ev rec a _ D Site Check Fetch Fr Gap Watch Hand ltac:(lia) (conj Live eq_refl)Run).
Qed.
Theorem YgqX input ctxt s0 k(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped s ->reached QG.entry_call start YU s ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbS start s ->Y8 s ->evaluate(YU,s)=(None,t) ->source_work YI YU s=Some j ->YoW bs tx msg fence first s ->
~YoW bs tx msg fence first(dec_clock t) ->Yrc s t j YgqH.
Proof.
intros D start M At Sep Bank Arena Run Work Saved Bad.
destruct(YgqV input ctxt s0 k s t bs pl rows n bo arr tx log buf address msg fence first lo j
D M At Sep Bank Arena Run Work Saved Bad)as[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybk(Ya0 s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Test;apply Bad;apply(YI4 bs tx msg fence first t(dec_clock t)eq_refl).
apply(YI4 bs tx msg fence first u t End).
exact(YgqW input ctxt s0 k en u bs pl rows n bo arr tx log buf address msg fence first lo op D M(YzU start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Yt6 start s en eq_refl(N.le_refl _)Bank)Sep)
(Yn _ _ _ _ _ _ At Site)Test Fetch Call(YI4 bs tx msg fence first s en eq_refl Saved)).
Qed.
End Qbhu.
Module Qbhv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QTY Qwk Qbhq QbRd QbRF Qoc Qbhu Qbb5 QbgE QbbA QbbF Qdb QY Qj2 Qfa QaJ QZ FrameIterationWork QbZ Qaj QQ QbO Qbk QaE QJ Qaa QN QG Qat QSg QbDb Qau Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Lemma YgqY input ctxt s0 k(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped s ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->reached QG.entry_call start YA s ->
(w2n op=64 \/w2n op=92) ->eval s Yaq=Some(ValWord(w2w op)) ->evaluate(YA,s)=(None,t) ->YoW bs tx msg fence first s ->YoW bs tx msg fence first t.
Proof.
intros D start M(((B&X) &_) &Pre&_)Site Test Fetch Run Saved.
destruct B as(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcE s ev rec Live)as Low.
change(eval s Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
destruct(lookup_effects input ctxt s0 k s t ev rec _ bs tx msg fence first D Site Test Fetch M Fr Gap Live Pre Run)as(Order&Keys&Fields&Keep).
destruct Pre as(P&Rt&Prefix&Key).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Max&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yz)with scratchStart in Max.
assert(Bank:YdA s t ev rec).
{ destruct Test as[E|E];rewrite E in Fetch.
- exact(YTi input ctxt s0 k s t ev rec(n2w 64)D Site ltac:(vm_compute;reflexivity)Fetch M Fr Gap Live Run).
- exact(YfUJ input ctxt s0 k s t ev rec D Site Fetch M Fr Gap Live Run). }
refine(YgYd s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest Full(proj1(proj1 Bank)) (proj2 Bank)_ _ _ Saved).
- intros owns R;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
refine(YfUY s t bs tx msg fence first owns P R Rt Prefix Key Order _ _ _ Dom Be Fields Keep);apply Keys;cbn;tauto.
- intros i I;destruct Order as(Lo&Hi);unfold Yj;apply(Keep hp Hp);rewrite Yq by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;try right;lia.
- intros i I;destruct(YAe ev rec i Fr Gap I)as(A&Hand).
set(a:=(rec+n2w i)%w).
assert(Off:w2n a=w2n rec+i)by(apply Yq;pose proof(w2n_lt ev);lia).
assert(Watch:saved_observation ev rec a)by(left;exists i;split;[lia|reflexivity]).
destruct Test as[E|E];rewrite E in Fetch.
+exact(Ygmq start s t ev rec a bs _ M0 Site ancestor_byte_checked Fetch Fr Gap Watch Hand Bs ltac:(lia)ltac:(right;lia) (conj Live eq_refl)Run).
+exact(Ygms input ctxt s0 k s t ev rec a D Site Fetch M Fr Gap Watch Hand ltac:(lia) (conj Live eq_refl)Run).
Qed.
Theorem YgqZ input ctxt s0 k(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped s ->reached QG.entry_call start YU s ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbS start s ->Y8 s ->evaluate(YU,s)=(None,t) ->source_work YI YU s=Some j ->YoW bs tx msg fence first s ->
~YoW bs tx msg fence first(dec_clock t) ->Yrc s t j YgqM.
Proof.
intros D start M At Sep Bank Arena Run Work Saved Bad.
destruct(YgqX input ctxt s0 k s t bs pl rows n bo arr tx log buf address msg fence first lo j
D M At Sep Bank Arena Run Work Saved Bad)as[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybk(Ya0 s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Test;apply Bad;apply(YI4 bs tx msg fence first t(dec_clock t)eq_refl).
apply(YI4 bs tx msg fence first u t End).
exact(YgqY input ctxt s0 k en u bs pl rows n bo arr tx log buf address msg fence first lo op D M(YzU start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Yt6 start s en eq_refl(N.le_refl _)Bank)Sep)
(Yn _ _ _ _ _ _ At Site)Test Fetch Call(YI4 bs tx msg fence first s en eq_refl Saved)).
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
Import QbDa Qbhr QbRF Qoc Qbb5 Qbhv Qbd3 QbbA Qdb QY Qj2 Qfa QaJ QZ FrameIterationWork QbZ QaF QQ QTR Qnu QbO Qbk Qi2 QiC QaE QJ Qaa QN QG Qat Qae Qau Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Lemma Ygqa input ctxt s0 k(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped s ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->reached QG.entry_call start YA s ->YbS start s ->Y8 s ->(w2n op=81 \/exists rev,w2n op=YK7 rev) ->eval s Yaq=Some(ValWord(w2w op)) ->evaluate(YA,s)=(None,t) ->YoW bs tx msg fence first s ->YoW bs tx msg fence first t.
Proof.
intros D start M(((B&X) &_) & (P&Rt&Prefix&_) &_)Site BufHead Arena Test Fetch Run Saved.
destruct B as(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcE s ev rec Live)as Low.
destruct BufHead as(e&r&tl&rt&st&L&_&_&_&_&Buf&_).
pose proof(proj1(proj1 L))as E;unfold YF in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
change(eval s Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Max&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yz)with scratchStart in Max.
assert(Facts:YdA s t ev rec/\
(forall key,List.In key[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a).
{ destruct Test as[Hit|(rev&Hit)];rewrite Hit in Fetch.
- exact(conj(YfNW s t ev rec Fetch M Fr Gap Live Buf Arena Run)
(proj2(YfNw s t ev rec Fetch M Fr Low Gap(proj1 Live)Buf Arena Run))).
- exact(conj(YfPT input ctxt s0 k s t rev ev rec D Site Fetch M Fr Gap Live Buf Arena Run)
(proj2(YfPR input ctxt s0 k s t rev ev rec D Site Fetch M Fr Low Gap Live Buf Arena Run))). }
destruct Facts as(Bank&Keys&Keep).
refine(YgYd s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest Full(proj1(proj1 Bank)) (proj2 Bank)_ _ _ Saved).
- intros owns R;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
apply(YfUH s t bs tx msg fence first owns P(w2n bs)R Rt Prefix(N.le_refl _));
[apply Keys;cbn;tauto|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Be|].
intros h H a _ A;unfold Yo in H,Hp;rewrite Hp in H;injection H as<-;apply Keep;lia.
- intros i I;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
- intros i I;destruct(YAe ev rec i Fr Gap I)as(A&Hand).
set(a:=(rec+n2w i)%w).
assert(Off:w2n a=w2n rec+i)by(apply Yq;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
pose proof(YJR s ev rec a(memory s a)Slot(conj Live eq_refl))as Cell.
assert(Ne:forall j,j<=40 ->a<>(ev+n2w j)%w).
{ intros j J Eq;apply(f_equal w2n)in Eq;pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Test as[Hit|(rev&Hit)];rewrite Hit in Fetch.
+exact(Yge3 s t ev rec a Fetch M Fr Gap Slot Hand ltac:(lia) (Ne 32 ltac:(lia)) (Ne 40 ltac:(lia))Buf Arena Cell Run).
+refine(Yge5 input ctxt s0 k s t rev ev rec a D Site Fetch M Fr Gap Slot Hand ltac:(lia)
(Ne 32 ltac:(lia)) (Ne 40 ltac:(lia))_ Buf Arena Cell Run).
intros j _;left;lia.
Qed.
Theorem Ygqb input ctxt s0 k(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped s ->reached QG.entry_call start YU s ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbS start s ->Y8 s ->evaluate(YU,s)=(None,t) ->source_work YI YU s=Some j ->YoW bs tx msg fence first s ->
~YoW bs tx msg fence first(dec_clock t) ->Yrc s t j YgqQ.
Proof.
intros D start M At Sep Bank Arena Run Work Saved Bad.
destruct(YgqZ input ctxt s0 k s t bs pl rows n bo arr tx log buf address msg fence first lo j
D M At Sep Bank Arena Run Work Saved Bad)as[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybk(Ya0 s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Test;apply Bad;apply(YI4 bs tx msg fence first t(dec_clock t)eq_refl).
apply(YI4 bs tx msg fence first u t End).
exact(Ygqa input ctxt s0 k en u bs pl rows n bo arr tx log buf address msg fence first lo op D M(YzU start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Yt6 start s en eq_refl(N.le_refl _)Bank)Sep)
(Yn _ _ _ _ _ _ At Site) (Yt6 start s en eq_refl(N.le_refl _)Bank)Arena Test Fetch Call(YI4 bs tx msg fence first s en eq_refl Saved)).
Qed.
End Qbhw.
Module Qbhx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbDa Qbhr Qbhs QiM QbRF Qoc QfL Qbb5 Qbhw Qbd3 QbgA QbbA Qdb QY Qav Qfa Qan QaJ QZ FrameIterationWork QbZ QaF Qaj Qoo QQ QbO Qbk QaE QJ Qac Qaa QN QG Qat Qae Qau.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Lemma Ygqc input ctxt s0 k(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped s ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->reached QG.entry_call start YA s ->YbS start s ->Y8 s ->w2n YG<=w2n bs ->Ymy s(w2n op) ->YgqQ s op ->eval s Yaq=Some(ValWord(w2w op)) ->evaluate(YA,s)=(None,t) ->YoW bs tx msg fence first s ->YoW bs tx msg fence first t.
Proof.
intros D start M(((B&X) &_) & (P&Rt&Prefix&_) &_)Site BufHead Arena Sponge Test Filter Fetch Run Saved.
destruct B as(ev&rec&tail&root&stack&Live&Nest&Spill&Launch&Banks).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
pose proof(proj1(proj2(proj1(proj2 Xs))))as Full.
destruct(YaN _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcE s ev rec Live)as Low.
destruct BufHead as(e&r&tl&rt&st&L&_&_&_&_&Buf&_).
pose proof(proj1(proj1 L))as E;unfold YF in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
change(eval s Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Max&BT&TF&FM&MF&FH&Bs&_).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YSl start s M0(Yae guestAst _ s0 D)Site)as KR.
destruct(YgFm input ctxt s0 k s t(w2n op)ev rec hp D Site Test KR M Arena Live Buf Fetch Fr Low Gap Hp Max Run)as(_&Keys&Keep).
destruct(Ygmj input ctxt s0 k s t(w2n op)ev rec D Site Test(proj2 Filter)KR M Arena Live Buf Fetch Fr Low Gap Run)as(Bank&Cells).
refine(YgYd s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest Full(proj1(proj1 Bank)) (proj2 Bank)_ _ _ Saved).
- intros owns R;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
apply(YfUH s t bs tx msg fence first owns P(w2n bs)R Rt Prefix(N.le_refl _));
[apply Keys;cbn;tauto|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Be|].
intros h H a Bound A;unfold Yo in H,Hp;rewrite Hp in H;injection H as<-;apply Keep;lia.
- intros i I;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
- intros i I;destruct(YAe ev rec i Fr Gap I)as(A&Hand).
set(a:=(rec+n2w i)%w).
assert(Off:w2n a=w2n rec+i)by(apply Yq;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
pose proof(YJR s ev rec a(memory s a)Slot(conj Live eq_refl))as Cell.
assert(Ne:forall j,j<=40 ->a<>(ev+n2w j)%w).
{ intros j J Eq;apply(f_equal w2n)in Eq;pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(Cells a Slot Hand ltac:(lia) (Ne 32 ltac:(lia)) (Ne 40 ltac:(lia))Cell).
Qed.
Theorem Ygqd input ctxt s0 k(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
mapped s ->reached QG.entry_call start YU s ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbS start s ->Y8 s ->evaluate(YU,s)=(None,t) ->source_work YI YU s=Some j ->YoW bs tx msg fence first s ->
~YoW bs tx msg fence first(dec_clock t) ->w2n YG<=w2n bs ->(forall en:S,Yl en=Yl s ->forall op,~YgCr en op) ->Yrc s t j YgqS.
Proof.
intros D start M At Sep Bank Arena Run Work Saved Bad Sponge Safe.
destruct(Ygqb input ctxt s0 k s t bs pl rows n bo arr tx log buf address msg fence first lo j
D M At Sep Bank Arena Run Work Saved Bad)as[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybk(Ya0 s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
destruct(classic(Ymy en(w2n op)))as[Test|No].
2:{ destruct(YgFp en(w2n op)No(YgqT _ _ Other))as[In|(_&Fail)];[exact In|].
exfalso;exact(Safe en eq_refl _ Fail). }
exfalso;apply Bad;apply(YI4 bs tx msg fence first t(dec_clock t)eq_refl).
apply(YI4 bs tx msg fence first u t End).
exact(Ygqc input ctxt s0 k en u bs pl rows n bo arr tx log buf address msg fence first lo op D M(YzU start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Yt6 start s en eq_refl(N.le_refl _)Bank)Sep)
(Yn _ _ _ _ _ _ At Site) (Yt6 start s en eq_refl(N.le_refl _)Bank)Arena Sponge Test Other Fetch Call(YI4 bs tx msg fence first s en eq_refl Saved)).
Qed.
End Qbhx.
Module Qbhy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbhs QbRF Qoc Q8O Qbb5 QbbA Qyq QbVo Qdb Qar QT Qan QaJ FrameIterationWork QbZ QaD QoT Qbk Qai QJ Qac Qaa QN QG Qaz.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Definition Ygqe(s:S)(op:word 8):=YgqS s op/\~(w2n op=49 \/w2n op=63 \/w2n op=59).
Lemma Ygqf(s t:S)j bs tx msg fence first(R:S->word 8->Prop)(test:N->Prop):YoW bs tx msg fence first s ->~YoW bs tx msg fence first(dec_clock t) ->Yrc s t j R ->
(forall en u op,Yl en=Yl s ->clock en<=clock s ->reached YU s YA en ->R en op ->test(w2n op) ->eval en Yaq=Some(ValWord(w2w op)) ->evaluate(YA,en)=(None,u) ->YoW bs tx msg fence first en ->YoW bs tx msg fence first u) ->Yrc s t j(fun en op=>R en op/\~test(w2n op)).
Proof.
intros Saved Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)]Step;[now left|right].
set(en:=Ybk(Ya0 s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Test;apply Bad;apply(YI4 bs tx msg fence first t(dec_clock t)eq_refl).
apply(YI4 bs tx msg fence first u t End).
exact(Step en u op eq_refl(N.le_refl _)Site Other Test Fetch Call(YI4 bs tx msg fence first s en eq_refl Saved)).
Qed.
Theorem Ygqg input ctxt s0 k sys lower(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n(YE bs)+64<=w2n log ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbS start s ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YoW bs tx msg fence first s ->~YoW bs tx msg fence first(dec_clock t) ->Yrc s t j YgqS ->Yrc s t j Ygqe.
Proof.
intros D start main Sys At U P Time Floor Before After Key Sep Bank Live Layout Saved Bad Pending.
refine(Ygqf s t j bs tx msg fence first YgqS(fun v=>v=49 \/v=63 \/v=59)Saved Bad Pending _).
intros en u op Eq Clock Site _ Kind Fetch Call S0.
exact(Yge9 input ctxt s0 k sys en u(w2n op)lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D Kind Sys(Yn _ _ _ _ _ _ At Site)U P Time Floor Before After Key(YzU start start s en bs pl rows n bo arr tx log buf address msg fence first lo Eq(Yt6 start s en Eq Clock Bank)Sep)
(Ypv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)
(Yjj start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout)Fetch Call S0).
Qed.
End Qbhy.
Module Qbhz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QkL Q1Z Qba0 QbaD Qoc Q8O Qbb5 Qbfq Qbd3 QbbA Qar QY QT Qan QaJ QZ QaF Qwo QaD QoT Qqv Qbk Qai QJ Qaa QN QG Qaz.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem Ygqh input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
Yd9 s ->reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n(YE bs)+64<=w2n log ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 60)) ->evaluate(YA,s)=(None,t) ->YoW bs tx msg fence first s ->YoW bs tx msg fence first t.
Proof.
intros D start main builder Copy Root Site U P Time Floor Before After KeyGap(((B&Xs) &Chain) &_)
(Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved.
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
pose proof(Yfw input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
destruct(YgFl input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call)as(((Xt&_&Obs) &_) &_&et&rt&atab&ktab&_&_&_&Stt&_&_&Links).
pose proof(proj1(proj1 Xt))as(Et&_);pose proof(proj1 Stt)as Epost.
unfold YF in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros;apply Yq;pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
change(dimword 64)with 18446744073709551616;lia. }
assert(Watch:forall j,j=168 \/j=176 ->YeT s t bs tx msg fence first/\Yj t ev j=Yj s ev j).
{ intros j Choice;destruct(Yge8 s ev rec j Fr Gap Live Choice)as(Cls&Hand&Unt&Rx&Cell).
refine(YgWP input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak _
D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After(conj Cls(conj Unt(conj Rx _)))Hand Cell).
split;intro Q;apply(f_equal w2n)in Q;rewrite !Off in Q by lia;lia. }
refine(YgYd s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))N(proj1(proj2(proj1(proj2 X)))) (proj1(proj1 Xt))Obs _ _ _ Saved).
- apply Y2e;exact(proj1(Watch 168(or_introl eq_refl))).
- intros i I;destruct I as[<-|I].
+exact(proj1(proj2(YgWk input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call))).
+exact(YVI s t ev msg(proj2(proj2 L))Links(fun j H=>proj2(Watch j H))i ltac:(cbn in I;lia)).
- intros i Choice;destruct(YAe ev rec i Fr Gap Choice)as(Unt&Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply Yq;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
assert(Clear:YSU ev rec a).
{ refine(conj Slot(conj Unt(conj(proj1 Slot)_))).
split;intro Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;lia. }
exact(proj2(YglF input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak a
D Copy Buf Root Site U P Time Floor Order N Lo J Ix L Fetch Call Before KeyGap After Clear Hand(YJR s ev rec a _ Slot(conj Live eq_refl)))).
Qed.
End Qbhz.
Module Qbi0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QbRF Qoc Qbhy Qbb5 Qbhz QbbA Qdb Qar QT Qan FrameIterationWork QaD QoT Qbk Qai QJ Qac Qaa QN QG Qaz.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Definition Ygqi(s:S)(op:word 8):=Ygqe s op/\w2n op<>60.
Theorem Ygqj input ctxt s0 k sys lower(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n(YE bs)+64<=w2n log ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbS start s ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
(forall en:S,Yl en=Yl s ->Yd9 en) ->YoW bs tx msg fence first s ->~YoW bs tx msg fence first(dec_clock t) ->Yrc s t j Ygqe ->Yrc s t j Ygqi.
Proof.
intros D start main Sys At U P Time Floor Before After Key Sep Bank Live Copy Saved Bad Pending.
refine(Ygqf s t j bs tx msg fence first Ygqe(fun v=>v=60)Saved Bad Pending _).
intros en u op Eq Clock Site _ Kind Fetch Call S0.
unfold w2w in Fetch;rewrite Kind in Fetch.
exact(Ygqh input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo
D(Copy en Eq)Sys(Yn _ _ _ _ _ _ At Site)U P Time Floor Before After Key(YzU start start s en bs pl rows n bo arr tx log buf address msg fence first lo Eq(Yt6 start s en Eq Clock Bank)Sep)
(Ypv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)Fetch Call S0).
Qed.
End Qbi0.
Module Qbi1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QkL QB3 Qoc Q8O Qbb5 Qbfq Qbd3 QbbA QbgM Qyq Qbah Qar QY QT Qav QUe Qj2 Qcx QaJ QZ QaF Qaj QaD QoT QQ Qbk Qai QJ QN QG Qea.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem Ygqk input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
Yd9 s ->reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock sys ->w2n log+YJ<=w2n tx ->Yb1 s tx ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YeQ bs pl rows n bo arr tx log builder msg fence first t ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(YA,s)=(None,t) ->YoW bs tx msg fence first s ->YoW bs tx msg fence first t.
Proof.
intros D start main builder Copy Root Site U P Cut After Fields Key Kpl PL Layout Post(((B&Xs) &Chain) &_)
(Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Qav.Yae guestAst _ s0 D)as Base.
assert(Align:YhG s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold Yyk in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybp s ev 32)A). }
assert(Watch:forall i,i=72 \/i=80 ->YdA s t ev rec/\YeT s t bs tx msg fence first/\Yj t rec i=Yj s rec i).
{ intros i Choice;destruct(YAe ev rec i Fr Gap Choice)as(Unt&Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply Yq;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
assert(Clear:YSU ev rec a).
{ refine(conj Slot(conj Unt(conj(proj1 Slot)_))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite Yq in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(Ygn8 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb a
D M Base Root Site Cut U P After Fr Gap Lo Align Fields Key Kpl PL Layout Fetch Call Clear Hand(YJR s ev rec a _ Slot(conj Live eq_refl))). }
destruct(Watch 72(or_introl eq_refl))as((Xt&Obs) &Reg&_).
destruct Post as(_& (et&rt&atab&ktab&_&_&_&Stt&_&_&Links) &_).
pose proof(proj1 Xt)as(Et&_);pose proof(proj1 Stt)as Epost.
unfold YF in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
refine(YgYd s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))N(proj1(proj2(proj1(proj2 X)))) (proj1 Xt)Obs(Y2e _ _ _ _ _ _ _ Reg)_(fun i Ch=>proj2(proj2(Watch i Ch)))Saved).
destruct Layout as(ws&item&items&_&_&_&_&_&_&Rows).
intros i I;destruct I as[<-|I].
- destruct(YgXV input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items
D M Base Root Site Cut U P After Fr Gap Lo Live Fields Rows Fetch Call _(or_introl eq_refl))as((_&Rec) &_).
exact(proj1 Rec).
- refine(YVI s t ev msg(proj2(proj2 L))Links _ i ltac:(cbn in I;lia)).
intros j H;destruct(Yge8 s ev rec j Fr Gap Live H)as(Cls&Hand&Unt&Rx&Cell).
exact(proj2(proj2(YgXU input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo items _
D M Base Root Site Cut U P After Fr Gap Lo St Fields Rows Fetch Call(conj Cls Rx)Hand Cell))).
Qed.
End Qbi1.
Module Qbi2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QbRF Qoc Qbb5 Qbi0 QbbA Qbi1 Qyq QbVo Qdb Qar QT QUe FrameIterationWork QbZ QaD QoT Qbk Qai QJ Qac Qaa QN QG Qea.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Definition Ygql(s:S)(op:word 8):=Ygqi s op/\w2n op<>93.
Theorem Ygqm input ctxt s0 k sys lower(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yb1 s tx ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t) ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbS start s ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
(forall en:S,Yl en=Yl s ->Yd9 en) ->YoW bs tx msg fence first s ->~YoW bs tx msg fence first(dec_clock t) ->Yrc s t j Ygqi ->Yrc s t j Ygql.
Proof.
intros D start main Sys At U P Time Before After Fields Key Kpl PL Layout Post Sep Bank Live Copy Saved Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybk(Ya0 s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Hit;apply Bad;apply(YI4 bs tx msg fence first t(dec_clock t)eq_refl).
apply(YI4 bs tx msg fence first u t End).
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
exact(Ygqk input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D(Copy en eq_refl)Sys(Yn _ _ _ _ _ _ At Site)U P Cut After Fields Key Kpl PL(Yjj start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)
(Ypv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t)u(eq_sym End)Post)
(YzU start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Yt6 start s en eq_refl(N.le_refl _)Bank)Sep)
(Ypv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en eq_refl Live)Fetch Call(YI4 bs tx msg fence first s en eq_refl Saved)).
Qed.
End Qbi2.
Module Qbi3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QkL QCV Qoc Q8O Qbb5 Qbfq Qbd3 QbgO QbbA Qbaa QbXP Qar QY QT Qj2 Qan QaJ QZ QaF Qwo QoT Qqv Qbk Qai QJ Qaa QN QG.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem Ygqn input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->YvC s msg bs ->YeQ bs pl rows n bo arr tx log builder msg fence first t ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 71)) ->evaluate(YA,s)=(None,t) ->YoW bs tx msg fence first s ->YoW bs tx msg fence first t.
Proof.
intros D start main builder Root Site U P Time Floor Loc Post(((B&Xs) &Chain) &_)
(Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved.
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
pose proof(Yfw input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(Loc ev Ev)as PlaceEv.
destruct PlaceEv as(cm&target&Ptr&Tgt&TK&Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
pose proof(YgnB input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak)as W.
assert(Watch:forall i,i=72 \/i=80 ->YdA s t ev rec/\YeT s t bs tx msg fence first/\Yj t rec i=Yj s rec i).
{ intros i Choice;destruct(YAe ev rec i Fr Gap Choice)as(Unt&Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply Yq;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
assert(Clear:YSU ev rec a).
{ refine(conj Slot(conj Unt(conj(proj1 Slot)_))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite Yq in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(W a D Root Site U P Time Floor Order N Lim Ptr Tgt TK Lo J Ix L Fetch Call(or_introl Clear)Hand(YJR s ev rec a _ Slot(conj Live eq_refl))). }
destruct(Watch 72(or_introl eq_refl))as((Xt&Obs) &Reg&_).
destruct Post as(_& (et&rt&atab&ktab&_&_&_&Stt&_&_&Links) &_).
pose proof(proj1 Xt)as(Et&_);pose proof(proj1 Stt)as Epost.
unfold YF in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
refine(YgYd s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))N(proj1(proj2(proj1(proj2 X)))) (proj1 Xt)Obs(Y2e _ _ _ _ _ _ _ Reg)_(fun i Ch=>proj2(proj2(Watch i Ch)))Saved).
intros i I;destruct I as[<-|I].
- exact(proj1(proj2(proj1(YgXL input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak
D Root Site U P Time Floor Order N(Loc ev Ev)Lo J Ix L Fetch Call _(or_introl eq_refl))))).
- refine(YVI s t ev msg(proj2(proj2 L))Links _ i ltac:(cbn in I;lia)).
intros j H;destruct(Yge8 s ev rec j Fr Gap Live H)as(Cls&Hand&Unt&Rx&Cell).
assert(Clear:Yex ev rec(ev+n2w j)%w).
{ refine(conj Cls(conj Unt(conj Rx _))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite !Yq in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(proj2(proj2(W _ D Root Site U P Time Floor Order N Lim Ptr Tgt TK Lo J Ix L Fetch Call(or_intror Clear)Hand Cell))).
Qed.
End Qbi3.
Module Qbi4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbRF Qoc Qbb5 Qbi3 QbbA Qbi2 QbXP Qdb Qar QT Qan FrameIterationWork QbZ QoT Qbk Qai QJ Qaa QN QG.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Definition saved_self_left(s:S)(op:word 8):=Ygql s op/\w2n op<>71.
Theorem Ygqo input ctxt s0 k sys lower(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->YvC s msg bs ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t) ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbS start s ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->YoW bs tx msg fence first s ->~YoW bs tx msg fence first(dec_clock t) ->Yrc s t j Ygql ->Yrc s t j saved_self_left.
Proof.
intros D start main Sys At U P Time Floor Loc Post Sep Bank Live Saved Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybk(Ya0 s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Hit;apply Bad;apply(YI4 bs tx msg fence first t(dec_clock t)eq_refl).
apply(YI4 bs tx msg fence first u t End).
unfold w2w in Fetch;rewrite Hit in Fetch.
exact(Ygqn input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo
D Sys(Yn _ _ _ _ _ _ At Site)U P Time Floor Loc(Ypv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t)u(eq_sym End)Post)
(YzU start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Yt6 start s en eq_refl(N.le_refl _)Bank)Sep)
(Ypv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en eq_refl Live)Fetch Call(YI4 bs tx msg fence first s en eq_refl Saved)).
Qed.
End Qbi4.
Module Qbi5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qjh BBCopy QbZ8 QB3 Qoc Q8O Qbb5 Qbd3 QbbA QbgU Qbai Qq8 QbZo Qbge QbZp QbZt Qyq QbXP Qty Qar QT Qav QUe Qan Qcx QaJ QZ QaF Qaj QaD QoT QQ QmA Qbk Qai QJ QN QG Qaz Qea QdX.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem Ygqp input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
Yd9 s ->reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybc start pl ->w2n(YE bs)+64<=w2n log ->YvC s msg bs ->Yf9 s tx ->Yby s msg ->YgXW s bs pl rows n bo arr tx log buf address msg fence first ->w2n log+YJ<=w2n tx ->Yb1 s tx ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YeQ bs pl rows n bo arr tx log builder msg fence first t ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(YA,s)=(None,t) ->YoW bs tx msg fence first s ->YoW bs tx msg fence first t.
Proof.
intros D start main builder Copy Root Site U P Time Sponge Nib KeyGap Loc Marks Warm(head&cell&dir&floor&packet&stop&G&O&BA&Low&_)After Fields Key Kpl PL Layout Post(((B&Xs) &Chain) &_)
(Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Qav.Yae guestAst _ s0 D)as Base.
assert(Align:YhG s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold Yyk in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybp s ev 32)A). }
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout)as Head.
destruct(YgFy input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first aa ak lower
D M Base Root Site Fr Gap Align L Time U P Head Fetch Call)as((Xt&Obs) &_).
destruct Post as(_& (et&rt&atab&ktab&_&_&_&Stt&_&_&Links) &_).
pose proof(proj1 Xt)as(Et&_);pose proof(proj1 Stt)as Epost.
unfold YF in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
refine(YgYd s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))N(proj1(proj2(proj1(proj2 X)))) (proj1 Xt)Obs
_ _ _ Saved).
- destruct Layout as(ws&cache&items&Work&_&_&CacheLoc&Prefix&Sep&Rows).
destruct(YgVD s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (Loc ev Ev))as(cm&target&Ptr&Cell&Slot&Lookup).
pose proof(proj2(Yf5 s bs tx target(proj2(proj2(proj1 Ix)))Lookup))as Account.
exact(YgnT input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec aa ak ws kb cache items cm target D M Base Root Site Time U P Sponge Nib(or_intror Kpl)PL KeyGap After O BA Low
Fr Gap Align L Key(or_introl Slot)Ptr Cell Account Work Prefix Sep CacheLoc Rows G Fetch Call).
- intros i I;destruct I as[<-|I].
+exact(proj1(YgWD input ctxt s0 k lower sys s t bs pl rows n bo arr tx log buf address msg fence first lo ev rec aa ak kb
D M Base Root Site Time U P Sponge Nib Kpl PL Fr Gap Align L(proj1 Ix) (Loc ev Ev)Fields Warm Marks Key Layout Fetch Call)).
+refine(YVI s t ev msg(proj2(proj2 L))Links _ i ltac:(cbn in I;lia)).
intros j H;destruct(Yge8 s ev rec j Fr Gap Live H)as(Cls&Hand&Unt&Rx&Cell).
exact(YgW9 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first aa ak lower _
D M Base Root Site Fr Gap Align L Time U P Head Fetch Call Cls Rx Hand Cell).
- intros i Choice;destruct(YAe ev rec i Fr Gap Choice)as(Unt&Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply Yq;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
exact(YgnI input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first aa ak lower a
D M Base Root Site Fr Gap Align L Time U P Head Fetch Call Slot(proj1 Slot)Hand(YJR s ev rec a _ Slot(conj Live eq_refl))).
Qed.
End Qbi5.
Module Qbi6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QbRF Qoc Qbb5 Qbi0 QbbA QbWW Qbi5 Qbi4 QbXP Qbai Qty QmA QdX Qan Qaz Qqz Qyq QbVo Qdb Qar QT QUe FrameIterationWork QbZ QaD QoT Qbk Qai QJ Qac Qaa QN QG Qea.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Definition Ygqq(s:S)(op:word 8):=saved_self_left s op/\w2n op<>84.
Theorem Ygqr input ctxt s0 k sys lower(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybc start pl ->w2n(YE bs)+64<=w2n log ->YvC s msg bs ->Yf9 s tx ->Yby s msg ->YgXW s bs pl rows n bo arr tx log buf address msg fence first ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yb1 s tx ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t) ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbS start s ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
(forall en:S,Yl en=Yl s ->Yd9 en) ->YoW bs tx msg fence first s ->~YoW bs tx msg fence first(dec_clock t) ->Yrc s t j saved_self_left ->Yrc s t j Ygqq.
Proof.
intros D start main Sys At U P Time Sponge Nib KeyGap Loc Marks Warm G Before After Fields Key Kpl PL Layout Post Sep Bank Live Copy Saved Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybk(Ya0 s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Hit;apply Bad;apply(YI4 bs tx msg fence first t(dec_clock t)eq_refl).
apply(YI4 bs tx msg fence first u t End).
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Ge:YgXW en bs pl rows n bo arr tx log buf address msg fence first).
{ destruct G as(head&cell&dir&floor&packet&stop&State&Bounds).
exists head,cell,dir,floor,packet,stop;exact(conj(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl State)Bounds). }
exact(Ygqp input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D(Copy en eq_refl)Sys(Yn _ _ _ _ _ _ At Site)U P Time Sponge Nib KeyGap Loc(Y5T s en tx eq_refl eq_refl eq_refl Marks)Warm Ge After Fields Key Kpl PL(Yjj start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)
(Ypv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t)u(eq_sym End)Post)
(YzU start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Yt6 start s en eq_refl(N.le_refl _)Bank)Sep)
(Ypv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en eq_refl Live)Fetch Call(YI4 bs tx msg fence first s en eq_refl Saved)).
Qed.
End Qbi6.
Module Qbi7.
Import QlU Qwc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QbZk QbZ8 QB3 Qoc Q8O Qbb5 QbbA QbhG Qbai QbZm Qyq QbXP Qty Qar QY QT Qav QUe Qan Qcx QaJ QZ QaF Qaj QaD QoT QQ Qbk Qai QJ QN QG Qaz QdX.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem Ygqs input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
Yd9 s ->reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybc start pl ->w2n(YE bs)+64<=w2n log ->YvC s msg bs ->Yf9 s tx ->YgXW s bs pl rows n bo arr tx log buf address msg fence first ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YeQ bs pl rows n bo arr tx log builder msg fence first t ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(YA,s)=(None,t) ->YoW bs tx msg fence first s ->YoW bs tx msg fence first t.
Proof.
intros D start main builder Copy Root Site U P Time Sponge Nib KeyGap Loc Marks(head&cell&dir&floor&packet&stop&G&O&BA&Low&Older)After Key Kpl PL Layout Post(((B&Xs) &Chain) &_)
(Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Qav.Yae guestAst _ s0 D)as Base.
assert(Align:YhG s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold Yyk in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybp s ev 32)A). }
pose proof(Ykk input ctxt s0 k sys _ s D Root Site)as HandlerOrigin.
assert(LocalG:Ybr s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s).
{ exact(conj(proj1 G)(conj(proj1(proj2 G))(fun _ _=>eq_refl))). }
destruct(YgpA input ctxt s0 k lower sys s s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec aa ak kb
D M Base Root Site Time U P Sponge Nib HandlerOrigin Kpl PL Fr Gap Align L(proj1 Ix) (Loc ev Ev)LocalG KeyGap After O BA Low Older Marks Key Layout Fetch Call)as(Pres&Et&Ct).
pose proof(proj1(YgW7 input ctxt s0 k lower sys s s t bs pl rows n bo arr tx log buf cell dir floor packet stop address msg fence first lo ev rec aa ak kb
D M Base Root Site Time U P Sponge Nib HandlerOrigin Kpl PL Fr Gap Align L(proj1 Ix) (Loc ev Ev)LocalG KeyGap After O BA Low Older Marks Key Layout Fetch Call))as Msg.
destruct Post as(_& (et&rt&atab&ktab&_&_&_&Stt&Tables&_&Links) &_).
pose proof Stt as(Epost&Cpost&_).
unfold YF in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
rewrite Ct in Cpost;injection Cpost as Eq;subst rt.
destruct Layout as(ws&cache&items&Work&PW&Placed&Location&Prefix&Sep&Rows).
destruct(YgVD s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (Loc ev Ev))as(cm&target&Ptr&Cell&Slot&Lookup).
destruct(Loc ev Ev)as(pm&addr&Ep&Ec&Position&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall a,w2n rec<=w2n a ->a<>(rec+n2w 32)%w ->
(forall i,i<=192 ->i<>168 ->i<>176 ->a<>(ev+n2w i)%w) ->memory t a=memory s a).
{ intros a H Diff Ne.
refine(proj2(YgW5 input ctxt s0 k lower sys s s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
address lo ev rec aa ak kb cm target items ws cache a D M Base Root Site Time U P Sponge Nib HandlerOrigin Kpl PL KeyGap After O BA Low
Marks(proj2(proj2(proj1 Ix)))Fr Gap Align L Key Slot Ptr Cell Position Work PW Placed Location Prefix Sep Rows LocalG Fetch Call
_ ltac:(lia)H(conj _ Diff)));intros i I;apply Ne;cbn in I;lia. }
refine(YgYd s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))N(proj1(proj2(proj1(proj2 X))))Stt _(Pres Tables)_ _ Saved).
- intros a(Obs&Diff).
assert(Bound:w2n rec<=w2n a/\(w2n a<w2n ev \/w2n ev+280<=w2n a)).
{ destruct Obs as[(i&I& ->)|Hi];[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia. }
apply Keep;[lia|exact Diff|].
intros i I _ _ Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;lia.
- intros i I;destruct I as[<-|I];[exact Msg|].
refine(YVI s t ev msg(proj2(proj2 L))Links _ i ltac:(cbn in I;lia)).
intros j H;unfold Yj;apply Keep.
+rewrite Off by lia;lia.
+intro Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;rewrite Yq in Q by(pose proof(w2n_lt ev);lia);lia.
+intros m Im A Bm Q;apply(f_equal w2n)in Q;rewrite !Off in Q by lia;lia.
- intros i Choice;unfold Yj;apply Keep.
+rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
+intro Q;apply(f_equal w2n)in Q;rewrite !Yq in Q by(pose proof(w2n_lt ev);lia);lia.
+intros m Im _ _ Q;apply(f_equal w2n)in Q;rewrite Off in Q by lia;rewrite Yq in Q by(pose proof(w2n_lt ev);lia);lia.
Qed.
End Qbi7.
Module Qbi8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QbWW QbRF Qoc Qqz Qbb5 QbbA Qbi6 Qbi7 Qbai Qyq QbVo QbXP Qty Qdb Qar QT QUe Qan FrameIterationWork QbZ QaD QoT Qbk Qai QJ Qac Qaa QN QG Qaz QdX.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Definition Ygqt(s:S)(op:word 8):=Ygqq s op/\w2n op<>85.
Theorem Ygqu input ctxt s0 k sys lower(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n pl ->Ybc start pl ->w2n(YE bs)+64<=w2n log ->YvC s msg bs ->Yf9 s tx ->YgXW s bs pl rows n bo arr tx log buf address msg fence first ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->FLOOKUP(globals s)Yef=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t) ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbS start s ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->
(forall en:S,Yl en=Yl s ->Yd9 en) ->YoW bs tx msg fence first s ->~YoW bs tx msg fence first(dec_clock t) ->Yrc s t j Ygqq ->Yrc s t j Ygqt.
Proof.
intros D start main Sys At U P Time Sponge Nib KeyGap Loc Marks G Before After Key Kpl PL Layout Post Sep Bank Live Copy Saved Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybk(Ya0 s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Hit;apply Bad;apply(YI4 bs tx msg fence first t(dec_clock t)eq_refl).
apply(YI4 bs tx msg fence first u t End).
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Ge:YgXW en bs pl rows n bo arr tx log buf address msg fence first).
{ destruct G as(head&cell&dir&floor&packet&stop&State&Bounds).
exists head,cell,dir,floor,packet,stop;exact(conj(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en eq_refl State)Bounds). }
exact(Ygqs input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D(Copy en eq_refl)Sys(Yn _ _ _ _ _ _ At Site)U P Time Sponge Nib KeyGap Loc(Y5T s en tx eq_refl eq_refl eq_refl Marks)Ge After Key Kpl PL(Yjj start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)
(Ypv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t)u(eq_sym End)Post)
(YzU start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Yt6 start s en eq_refl(N.le_refl _)Bank)Sep)
(Ypv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en eq_refl Live)Fetch Call(YI4 bs tx msg fence first s en eq_refl Saved)).
Qed.
End Qbi8.
Module Qbi9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbRF Qoc Qbb5 Qbi3 QbbA Qbi2 QbXP Qdb Qar QT Qan FrameIterationWork QbZ QoT Qbk Qai QJ Qaa QN QG.
Import Qbi8 Qbfs Qbd3 Qtv Qr3 QbSF QbS8 QbSB BBCopy QY Qcx QaJ QZ QaF QbK QQ QbO Qau Qes QwS QfQ QWw Qac Qah Q54 QjN Qd6 Qae QeN Qb6 QHf.
Import Qaq Qab Qe7 Qbu Qb0.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Definition saved_log_left(s:S)(op:word 8):=Ygqt s op/\~160<=w2n op<=164.
Theorem Ygqv(start s t:S)bs pl rows n bo arr tx log buf address msg fence first lo j:mapped start ->reached QG.entry_call start YU s ->Y8 s ->log_ready s bs tx msg fence first ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbS start s ->
(forall en:S,Yl en=Yl s ->Yd9 en) ->YoW bs tx msg fence first s ->~YoW bs tx msg fence first(dec_clock t) ->Yrc s t j Ygqt ->Yrc s t j saved_log_left.
Proof.
intros M At Arena Res Sep Bank Copy Saved Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybk(Ya0 s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Hit;apply Bad;apply(YI4 bs tx msg fence first t(dec_clock t)eq_refl).
apply(YI4 bs tx msg fence first u t End).
pose proof(Yn _ _ _ _ _ _ At Site)as R.
pose proof(path_mapped _ _ _ _ M R)as Men.
pose proof(Yt6 start s en eq_refl(N.le_refl _)Bank)as Bn.
destruct(YzU start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl Bn Sep)as(((B&Xs) &_) & (P&Rt&_) &_).
destruct B as(ev&rec&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
destruct(YaN _ _ _ N)as((Fe&Gap&_) &_).
assert(Buf:Yad en ev).
{ destruct Bn as(e&r&tl&rt&st&L' &_&_&_&_&Buf&_).
pose proof(proj1(proj1 L'))as E;unfold YF in E,Ev.
rewrite Ev in E;injection E as<-;exact Buf. }
destruct(YuL en ev Buf Arena(Copy en eq_refl ev Ev))as(H32&H64&Gas&Align&_).
pose proof(Ybp en ev 16)as H16.
pose proof(ex_intro _ _(conj H32 Align):Ydw en ev)as Al.
destruct(YgEd start en u root stack ev rec tail l(w2n op)_ _
M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as((St&Obs) &_).
refine(YgYd en u ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))N(proj1(proj2(proj1(proj2 X)))) (proj1 St)Obs
_ _ _(YI4 bs tx msg fence first s en eq_refl Saved)).
3:{ intros i Choice;refine(YglP start en u root stack ev rec tail l(w2n op)_ _ _
M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al _(proj2(YAe ev rec i Fe Gap Choice))Call).
unfold saved_slot;rewrite Yq by(pose proof(w2n_lt ev);lia).
split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]. }
 
all:assert(Pen:Yuh en ev rec[])by(split;[exact(proj1(proj1(proj2 X)))|split;[intros p r[]|intros tab stride _ _ _ p r b len[]]]).
all:assert(Tail:YTR en ev[])by(intros l' d c _ _ _ _ _ p r b len[]).
all:pose proof(YsI s en bs tx msg fence first ev eq_refl(Res ev Ev))as ResE.
- intros owns O.
pose proof O as(hp&_&_&_&Ptr&_&Hi&_).
pose proof(YgEu en ev rec[]l bs tx msg fence first hp owns Pen(proj2(proj2(proj2 X)))ResE Tail O Ptr Hi)as Storage.
destruct(Y5R start en u root stack ev rec tail l(w2n op)_ _ hp _ Storage
M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as(_&Bs&Ts&Keep&_&stop&Top&Alg&Span).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
apply(Yeyd en u bs tx msg fence first hp stop owns O Ptr Top Alg Span Bs Ts Dom Be).
intros old fresh warm Bl Tr W G a A;apply Keep;left;exists old,fresh,warm;auto.
- pose proof Rt as(hp&old&fresh&warm&Ptr&_&Hi&_&_&_&Top&First&_&_&Bl&Tr&W&Gr&_).
pose proof(YgEu en ev rec[]l bs tx msg fence first hp P Pen(proj2(proj2(proj2 X)))ResE Tail Rt Ptr Hi)as Storage.
destruct(Y5R start en u root stack ev rec tail l(w2n op)_ _ hp _ Storage
M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as(_&_&_&Keep&_).
intros i I;apply Keep;left;exists old,fresh,warm;refine(conj Bl(conj Tr(conj W(conj Gr _)))).
right;right;left;unfold YB;cbn in I;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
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
Import Qjh Qjt QDc QbYm QbXn QbYL QHV QbW5 QbYf QbYw QCu QbYx Qb6 Qbgy Qbh0 QiA QT QU Qfa Qan QaJ QZ QaF Qm5 QgB QaU QQ Qa6 QbO Qab Qai Qao QJ QaV Qac Qaa Qm3 QN QdC SiteTracker QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem Ygqw input ctxt initial k main start(o t:S)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped start ->reached main start YA o ->eval o Yaq=Some(ValWord(n2w 255)) ->Ycd o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b o ->Yyi o ev msg bs ->w2n YG<=w2n bs ->Yak bs tx ->lower<=clock(snd(evaluate(main,start))) ->Ybv o bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals o)(strlit "journal")=Some(ValWord log) ->
(forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl o ->List.In f(List.map strlit["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->Yb8 o x bs tx msg fence first ->Yb8 o z bs tx msg fence first) ->evaluate(YA,o)=(None,t) ->Qbgy.YZ7 o t bs pl rows n bo arr tx log builder msg fence first/\YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec).
Proof.
intros D boot Sys U P Map Site Fetch Bo Loc Floor Order Time Io Journal Last Run.
destruct(YaN _ _ _(proj1 Bo))as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj2 Bo)))as X.
pose proof(proj1(proj1 X))as Stack.
assert(Body:forall h y r,reached main start opcode h ->Yl h=Yl o ->evaluate(opcode,h)=(r,y) ->Yaf r ->Yb8 o y bs tx msg fence first).
{ intros h out r Hit Eq Eval Good.
pose proof(N.le_trans _ _ _ Time(YaO _ _ _ _ Hit))as End;rewrite Eval in End.
assert(Ev:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals o);exact(proj1 Stack)).
refine(YgRZ h out ev(fun u=>Yb8 o u bs tx msg fence first)r lower(path_mapped _ _ _ _ Map Hit)Ev Fr _ _(Ya4 o h _ _ _ _ _ Eq)Eval Good End).
- intros x z Mx(G&Dm&Byte&W)Pre owns Rt.
exact(Yi0 x z bs tx msg fence first owns(Pre owns Rt)Dm Byte(fun key _=>f_equal(fun gs=>FLOOKUP gs key)G)W).
- intros site f args x body ls rt v z Name At Here Prev En Call Bound.
pose proof(path_mapped _ _ _ _ Map Hit)as M.
pose proof(Ygc o o h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq Bo)as B.
pose proof(Yn _ _ _ _ _ _ Sys Hit)as Visit.
pose proof(Yac _ _ _ _ At)as Atx.
pose proof(path_mapped _ _ _ _ M Atx)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Atx Here En)as Into.
destruct Name as[<-|[<-|[<-|[<-|Other]]]].
5:{ exact(Last h site f args x body ls rt v z Hit Eq Other At Here En Call Bound Prev). }
all:enough(Rel:YrT x z bs tx msg fence first)by(intros owns Rt;exact(proj1(Rel owns(Prev owns Rt)))).
+destruct(destruct_warm_site h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B At Here)as(Bx&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "warm_address")=Some([(strlit "addr",One)],(Yi guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
refine(Yqg x y z _ _ _ _ _(YvM x y _ _ _ _ _ eq_refl)_).
exact(YgUv y z o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b v
Mx(Ygc o x y root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b eq_refl Bx)eq_refl Call).
+destruct(YTw h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args M B Floor At Here)as(Ix&Addr& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yi guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
pose proof(Yis x y bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Ty.
assert(Sep:YcL bs(ev+n2w 240)%w).
{ destruct Fr as(Pf&Rf&_).
change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yz<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yz)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
exact(or_intror(conj Hi Fit)). }
assert(Mode:Yd6 y bs tx(ev+n2w 240)%w).
{ destruct Sep as[Low|Hi];[exact(YoS y bs pl rows n bo arr tx log builder msg fence first _ Ty Low)|now left]. }
destruct(Yf5 y bs tx _(proj2(proj2 Ty))Mode)as(Tx&Bl).
refine(Yqg x y z _ _ _ _ _(YvM x y _ _ _ _ _ eq_refl)_).
exact(YgUu input ctxt initial k y z v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Tx Bl eq_refl(proj1 Ty)).
+destruct(YgTo input ctxt initial k h x o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b site args lower body ls rt v z
D Visit U P M Eq B Loc Floor Order At Here En Call Bound)as(key&Key&Ix&Ax& ->).
destruct En as(vs&Read&L&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Ax;rewrite Ax in Read;injection Read as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(c:=st)in*end.
pose proof(Yis x c bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as Tc.
assert(Mode:Yd6 c bs tx key).
{ destruct Key as[Low|Hi];[exact(YoS c bs pl rows n bo arr tx log builder msg fence first _ Tc Low)|now left]. }
destruct(Yf5 c bs tx _(proj2(proj2 Tc))Mode)as(Tx&Bl).
refine(Yqg x c z _ _ _ _ _(YvM x c _ _ _ _ _ eq_refl)_).
exact(YgUX input ctxt initial k c z v lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Into)U P Call Bound Floor _ Tx Bl eq_refl(proj1 Tc)).
+destruct(destruct_move_site input ctxt initial k main start o h site args x body ls rt v z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower
D Sys U P Map Site Fetch Bo Loc Order Floor Time Io Journal Hit Eq At Here En Call Bound)as(_&T&Cov&_&Keep).
exact(proj2 Cov).
}
refine(Ygog 255(or_intror(or_introl eq_refl))main start o t ev rec bs pl rows n bo arr tx log builder msg fence first
Stack Site Fetch(path_mapped _ _ _ _ Map Site)Fr Gap(YcE o ev rec(proj1 X))_ Run).
intros h y r Hit Eq Eval Good _;exact(Body h y r Hit Eq Eval Good).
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
Import Qjt QDc QbYz QbYt QbYO QbXb QbXf Qb83 QbW5 QbYy Qb6 QHf Qbhe QbiA Qbhb Qbha Qbhd Qbfs Qbgy Qyq Qty QiA Qar QY QT Qag Qfa Qcc Qan QaJ QZ QfQ QaF Qaj QQ Qa6 QbO Qab Qai Qao QJ Qac Qaa QN SiteTracker QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yh.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yi guestFn_op_selfdestruct).
Theorem Ygqx input ctxt initial k main start s t base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in
reached QG.entry_call boot main start ->YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->mapped start ->reached main start YA s ->eval s Yaq=Some(ValWord(n2w 255)) ->Ycd s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b s ->Yyi s ev msg bs ->Yak bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->storage_layout base s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YrE msg tx s ->Yf9 s tx ->YjO s bs tx msg fence first ev ->evaluate(YA,s)=(None,t) ->YZ7 s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\
(forall p,Ygpm ev rec p ->memory t p=memory s p).
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log Run.
destruct(Y7y base s bs pl rows n bo arr tx log buf address msg fence first lo kb
Layout(proj1(proj2(proj2(proj2 B))))Orders Links)as(Init&Journal).
pose proof(YcE s ev rec(proj1(proj1(proj1(proj2 B)))))as Low.
assert(Last:forall h site f args x body ls rt v z,reached main start opcode h ->Yl h=Yl s ->List.In f(List.map strlit["emit_transfer_log";"htab_set"]) ->lreach opcode h site x ->YN site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->
(Yb8 s x bs tx msg fence first ->Yb8 s z bs tx msg fence first) /\
(forall p,Ygpm ev rec p ->memory z p=memory x p)).
{
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:Ycu s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaN _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(YgUq input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YCO h x site args At Here))as Prefix.
assert(Slot:Yj s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YFZ s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
assert(M0:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst initial D)(YR guestAst _ initial D)).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(Yac _ _ _ _ At)as Trail.
pose proof(path_mapped _ _ _ _ Mh Trail)as Mx.
pose proof(YeU _ _ _ _ _ _ _ _ _ Trail Here En)as Into.
pose proof(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ _ _ _(proj1 Mh)YvW Trail))Eh)as Ex.
destruct En as(vs&_&L&_).
assert(Fn:FLOOKUP Yh(strlit "emit_transfer_log")=Some([(strlit "sender",One);(strlit "recipient",One);(strlit "amount",Comb[One;One;One;One])],(Yi guestFn_emit_transfer_log,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(y:=st)in*end.
split.
+intro Pre;exact(Ygpu input ctxt initial k s y z ev rec bs tx msg fence first v D M0(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ex Packet Log Header(YeO s x y _ _ _ _ _ Pre(Ya4 x y _ _ _ _ _ eq_refl))Call).
+intros p Watch.
destruct(Ygpn ev rec p Fr Gap Watch)as(Above&Band&W&_).
destruct(proj1(proj1(Prefix _(or_introl(or_introl eq_refl)))))as(top&_&_&_&Ptr&_&Hi&_).
refine(YgRb input ctxt initial k y z ev top v p D M0(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Hit Into))Fr Ex Ptr Hi(or_intror(N.le_trans _ _ _ Low Above))_ Call).
destruct Header as(Pub&Head).
destruct(YglK s y ev rec l(YglJ s ev rec Fr Low Packet)Slot(eq_trans Pub Slot) (Head l Slot))as(q&d&n0&cap&A&V&F&G&Pos&Fit&End&Clear).
exists q,d,n0,cap;refine(conj A(conj V(conj F(conj G(conj Pos(conj Fit(conj End _))))))).
intros a0[->| ->];apply Clear;[exact W|right].
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(YgUx input ctxt initial k main start s base address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first a b lower
D Sys U P M Site Fetch B Loc Order Floor Time Layout Orders Links Log(fun h' mid H E Path=>YgUw input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Yac _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Ygpx s h x z ev rec tail bs tx msg fence first hp site args body ls rt v
Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(Keep&Words).
split;[exact Keep|intros p Watch].
destruct(Ygpn ev rec p Fr Gap Watch)as(Above&Band&_);apply Words;lia.
}
destruct(Ygqw input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower
D Sys U P M Site Fetch B Loc Floor Order Time Init Journal(fun h site f args x body ls rt v z H E N A C I R T=>proj1(Last h site f args x body ls rt v z H E N A C I R T))Run)as(Pres&Act&Cur).
refine(conj Pres(conj Act(conj Cur _))).
exact(Ygpr input ctxt initial k main start s t root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a b lower
D Sys U P M Site Fetch B Loc Floor Order Time Init Journal(fun h site f args x body ls rt v z H E N A C I R T=>proj2(Last h site f args x body ls rt v z H E N A C I R T))Run).
Qed.
End QbiB.
Module QbiC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbZ4 Qb83 Qtv Qr3 QbWW QbRF Qoc Q8O Qbb5 QbiB Qbi9 QbbA Qyq QbVo QbXP Qty Qdb Qar QT Qan QaJ QZ FrameIterationWork QbZ QaF Qaj Qwo QaD QoT Qqv QQ Qbk Qab Qai QJ Qaa QN QG.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem Ygqy input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start main sys ->reached main sys YA s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->YvC s msg bs ->Yf9 s tx ->YrE msg tx s ->log_ready s bs tx msg fence first ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YeQ bs pl rows n bo arr tx log builder msg fence first t ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YeQ bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(YA,s)=(None,t) ->YoW bs tx msg fence first s ->YoW bs tx msg fence first t.
Proof.
intros D start main builder Root Site U P Time Floor Loc Marks Orders Res Layout Post(((B&Xs) &Chain) &_)
(Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved.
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
pose proof(Yfw input ctxt s0 k s bs tx D(Yn _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(Ygqx input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P Ms Site Fetch(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev)Order Floor Time Layout Orders Marks(Res ev Ev)Call)as(Pres&Et&Ct&Keep).
destruct(YgV8 input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower
D Root U P Ms Site Fetch(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev)Order Floor Time Layout Orders Marks(Res ev Ev)Call)as((Msg&_) &_&_&High).
destruct Post as(_& (et&rt&atab&ktab&_&_&_&Stt&Tables&_&Links) &_).
pose proof Stt as(Epost&Cpost&_).
unfold YF in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
rewrite Ct in Cpost;injection Cpost as Eq;subst rt.
refine(YgYd s t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))N(proj1(proj2(proj1(proj2 X))))Stt _(Pres Tables)_ _ Saved).
- intros a([(i&I& ->)|HiA] &Diff);[|exact(High _ HiA)].
apply Keep;split;[left;exists i;split;[lia|reflexivity]|exact Diff].
- intros i I;destruct I as[<-|I];[exact Msg|].
refine(YVI s t ev msg(proj2(proj2 L))Links _ i ltac:(cbn in I;lia)).
intros j H;apply Keep;split.
+right;destruct H as[->| ->];auto.
+intro Q;apply(f_equal w2n)in Q;destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite !Yq in Q by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i Choice;apply Keep;split;[left;exists i;split;[lia|reflexivity]|exact(proj2(proj2(YAe ev rec i Fr Gap Choice)))].
Qed.
Definition Ygqz(s:S)(op:word 8):=saved_log_left s op/\w2n op<>255.
Theorem Ygr0 input ctxt s0 k sys lower(s t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys YU s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->YvC s msg bs ->Yf9 s tx ->YrE msg tx s ->log_ready s bs tx msg fence first ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t) ->YfE start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbS start s ->YeQ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->YoW bs tx msg fence first s ->~YoW bs tx msg fence first(dec_clock t) ->Yrc s t j saved_log_left ->Yrc s t j Ygqz.
Proof.
intros D start main Sys At U P Time Floor Loc Marks Orders Res Before After Layout Post Sep Bank Live Saved Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybk(Ya0 s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Hit;apply Bad;apply(YI4 bs tx msg fence first t(dec_clock t)eq_refl).
apply(YI4 bs tx msg fence first u t End).
unfold w2w in Fetch;rewrite Hit in Fetch.
exact(Ygqy input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb
D Sys(Yn _ _ _ _ _ _ At Site)U P Time Floor Loc(Y5T s en tx eq_refl eq_refl eq_refl Marks)
(Y76 msg tx s en eq_refl Orders)
(fun e A=>YsI s en bs tx msg fence first e eq_refl(Res e A))
(Yjj start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)
(Ypv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t)u(eq_sym End)Post)
(YzU start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Yt6 start s en eq_refl(N.le_refl _)Bank)Sep)
(Ypv bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en eq_refl Live)Fetch Call(YI4 bs tx msg fence first s en eq_refl Saved)).
Qed.
End QbiC.
Module QbiD.
Import Base Classical.
Import words.
Import panSem.
Import SourceSemantics.
Import QbiC QbbA QcW Qbaj QfL Qcr QtV QCx QeF Qei QP3 Qj2 Qtm Qzq.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma Ygr1(test:N->bool)bytes x:List.In x(List.map N.of_nat(List.filter(fun i=>negb(test(N.of_nat i)))bytes)) ->negb(test x)=true.
Proof.
intros M;apply List.in_map_iff in M as(i&E&Hit).
apply List.filter_In in Hit as(_&No);now rewrite E in No.
Qed.
Local Lemma Ygr2 x:List.In x YfUq ->negb(Yp9 x)=true.
Proof.
unfold YfUq.
exact(Ygr1 Yp9 Qbk.YzK x).
Qed.
Lemma Ygr3(op:word 8):w2n op=240 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=245 \/w2n op=250 ->YwC YcH 3(w2w op)=true ->False.
Proof.
intros Launch Test.
assert(InBank:List.In(w2n op)YfUq).
{ rewrite remaining_bank_bytes_checked.
destruct Launch as[H|[H|[H|[H|[H|H]]]]];rewrite H;repeat(first[left;reflexivity|right]). }
pose proof(Ygr2 _ InBank)as No.
unfold Yp9,YdDU,YdCk in No.
unfold w2w in Test;rewrite Test in No.
repeat rewrite Bool.orb_true_r in No;discriminate No.
Qed.
Lemma Ygr4(s t:S)j:Yrc s t j Ygqz ->YbP s t j \/YUc s t.
Proof.
intros[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
destruct Other as((((((((Filter&Accounts) &Ext) &Store) &Self) &LoadNo) &Sstore) &Logs) &Kill).
destruct Filter as(After&Bytes).
destruct After as((((B&Early&Short&_) &_) &_) &_).
assert(Launch:w2n op=240 \/w2n op=241 \/w2n op=242 \/w2n op=244 \/w2n op=245 \/w2n op=250).
{ clear - Bytes Accounts Ext Store Self LoadNo Sstore Logs Kill.
unfold Yfr in Bytes;cbn[List.In]in Bytes;lia. }
exists pc,op,u;refine(conj Pc(conj Fetch(conj _(conj Launch(conj Site(conj Call End)))))).
intros[Paid|[E|Sh]];[|exact(Early E)|exact(Short Sh)].
clear - Paid Launch.
destruct Paid as[Test|[A|[A|[A|[([] &J)|([] &Sw)]]]]];try(cbn[YFy YKO]in*;lia).
exact(Ygr3 op Launch Test).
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
Import SourceSemantics.
Import Qei Q8Z Qgk QY QT QZ Qap QaF QaU QaZ QQ QdH QdZ Qce QJ Qzh Qkz QN Qa8.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yzo(s t:S)ev rec:
(forall i,List.In i[8;16;232] ->Yj t ev i=Yj s ev i) ->Ylj s ev rec ->Ylj t ev rec.
Proof.
intros Keep(Fit&Side);split.
- unfold Yiw,Ybj;rewrite !Keep by(cbn;tauto);exact Fit.
- intros base cap;rewrite !Keep by(cbn;tauto);apply Side.
Qed.
Lemma Ygr5(s t:S)ev rec r:mapped s ->YH ev ->YF s ev ->Ygu s ev ->w2n rec+104<=w2n ev ->Ylj s ev rec ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yi guestFn_stack_push,s)=(r,t) ->Yaf r ->forall i,i<=80 ->Yj t rec i=Yj s rec i.
Proof.
intros M Fr Ev(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&Rest)Bound(Fit&Side)Width Run Flow i Small.
specialize(Side base cap B Cap);unfold Yiw,Ybj in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- unfold Yj;apply(YYG s t ev base cap sp rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)ltac:(pose proof(w2n_lt ev);lia)Width Run).
+unfold YlI;rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
+intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YPr s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq).
unfold Yj;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma Ygr6(s t:S)args ev rec r:mapped s ->YH ev ->Ya5 s ev rec ->w2n rec+104<=w2n ev ->Ylj s ev rec ->evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->forall i,i<=80 ->Yj t rec i=Yj s rec i.
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Bound Bank Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YDe s args p ls sh(proj1 M)Enter)as(-> &Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yi guestFn_stack_push,en))as[[res|]z]eqn:Body in Run;
[destruct res|];try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate|injection Run as<- <-].
exact(Ygr5 en z ev rec _ M Fr Ev Stack Bound Bank Width Body Logic.I).
- injection Run as<- <-;destruct Flow as[Bad|(exn&Eq)];[discriminate|injection Eq as -> ->].
exact(Ygr5 en z ev rec _ M Fr Ev Stack Bound Bank Width Body eq_refl).
Qed.
End QbiE.
Module QbiF.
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
Import Qb6 Qbay Qbfx Q8Z QbiE Qar QY QyS QTn Q7a QBr Qv3 QZ Qap QakK QnW QaZ Qbn QRV Qd6 QQ QTD QXc QxF Qhy Qrq QRG QoF QbDZ Qm3 QN QEL Qae QQ4 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Result.
Context(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Lemma Ygr7(s t:S)ev rec:mapped s ->YH ev ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yj s ev 216=Word(n2w 0) ->evaluate(YoJ,s)=(None,t) ->Yb8 s t bs tx msg fence first/\
(forall i,List.In i[32;152;160] ->Yj t msg i=Yj s msg i).
Proof.
intros M Fr Ix Zero Run.
destruct(YfTV s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix(or_introl Zero)Run)as(hp&top&Ptr&Hst&Al&Span&BG&TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(YAV s _ _ _ _ _ _ _ _ _ _ _ _(proj2 Ix))as(h&o&f&w&L).
pose proof(proj1 L)as Layout;pose proof Layout as(H&_&Max&_&_&_&MF&FH&_).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr).
subst h.
enough(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ split.
- refine(YZM s t bs pl rows n bo arr tx log builder msg fence first hp top o f w
Layout Hst Al Span BG TG D B _).
intros a Cell;apply Keep;exact(Ytc s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Cell).
- intros i J;unfold Yj;apply Keep;pose proof(w2n_lt hp);rewrite Yq by(cbn in J;lia);cbn in J;lia. }
intros a Bound.
destruct Ix as((Ev&Cur& (empty&Empty) &Pl) &Ix).
pose proof Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct(Ydgu s t M Run)as(len&Len&Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros j J;apply Yqj;[exact Fr|destruct J as[<-|[<-|[<-|[]]]];lia|change(w2n Yz)with scratchStart in Span;lia]. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(YcMu s t ev empty(proj1 M)Len Ev Empty Run)as(_&Keep);exact(Keep a Sep).
- pose proof(YSQ s ev 216(n2w 0)M Fr Ev ltac:(cbn;auto)Zero)as Cap.
assert(Grow:w2n(n2w 0:word 64)<w2n len).
{ change(0<w2n len);assert(w2n len<>0)by(intro E;apply NZ;rewrite<-(n2w_w2n len),E;reflexivity);lia. }
destruct(YdgB s t ev hp len(n2w 0) (proj1 M)Ev Ptr ltac:(lia)Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(_&_&_&_&_&Keep).
exact(Keep a(or_introl Bound)Sep).
Qed.
Theorem Ygr8(s t:S)p ev rec r:
(p=Yz4 \/p=Yue) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ylj s ev rec ->Yee s ev rec bs pl rows n bo arr tx log builder msg fence first ->Yj s ev 216=Word(n2w 0) ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->YIo s t ev rec bs tx msg fence first.
Proof.
intros Q M Fr Low Gap Bank Ix Zero Run Flow.
pose proof(YgY9 s t p ev rec r _ _ _ _ _ _ _ _ _ _ _ _ Q M Fr Ix Zero Run Flow)as High.
assert(Shape:p=Seq YoJ(Yzh p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(YpG YoJ(Yzh p)s t r ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&SetData&Push).
destruct(Ygr7 s u ev rec M Fr Ix Zero SetData)as(Pres&Slots).
pose proof(YfTU s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as Scratch.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Bu:Ylj u ev rec).
{ apply(Yzo s u ev rec);[|exact Bank].
intros i I;unfold Yj;apply Scratch.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;cbn in I,J;lia);cbn in I,J;lia. }
pose proof(YQ _ _ _ _ SetData M)as Mu.
destruct(Ydh5 s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix(or_introl Zero)SetData)as(Iu&Vu).
assert(Flow':YaX r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Ytj(Yzh p)u t ev rec 1 r(Ydgo p Q)Mu Fr(proj1 Iu)Push Flow')as((Et&Ct&_) &Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
assert(Prev:forall i,i<=80 ->Yj t rec i=Yj s rec i).
{ intros i Small;transitivity(Yj u rec i).
- destruct Q as[->| ->];[change(evaluate(discard "stack_push"[YYb 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[YYb 1],u)=(r,t))in Push];eapply(Ygr6 u t _ ev rec r Mu Fr(proj1 Iu)Gap Bu);eassumption.
- unfold Yj;apply Scratch.
+rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
+intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;cbn in J;lia);lia. }
refine(conj Et(conj Ct(conj _(conj _(conj _ _))))).
- intros a([(i&Small& ->)|Hi] &_);[apply Prev;lia|exact(High _(or_intror Hi))].
- intros owns Rt;refine(Yi0 u t _ _ _ _ _ _(Pres owns Rt)D B _ Keep).
intros k H;apply Keys;unfold YQw;apply List.in_or_app;now right.
- intros i J;rewrite<-(Slots i J);unfold Yj;apply Keep.
destruct(proj1(proj1(proj2 Iu)))as(h&o&f&w&_&_&Max&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Max;pose proof(w2n_lt h);rewrite Yq by(cbn in J;lia);cbn in J;lia.
- intros i H;apply Prev;lia.
Qed.
End Result.
Lemma Ygr9(s u t:S)p r bs tx msg fence first:YIo s u p r bs tx msg fence first ->YIo u t p r bs tx msg fence first ->YIo s t p r bs tx msg fence first.
Proof.
intros(_&_&Obs&Pres&Slots&Prev)(A&C&Obs' &Pres' &Slots' &Prev').
refine(conj A(conj C(conj _(conj(YeO s u t _ _ _ _ _ Pres Pres')(conj _ _))))).
- intros a H;exact(eq_trans(Obs' a H)(Obs a H)).
- intros i H;exact(eq_trans(Slots' i H)(Slots i H)).
- intros i H;exact(eq_trans(Prev' i H)(Prev i H)).
Qed.
End QbiF.
Module QbiG.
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
Import QaA Qb6 Qbfx Q8Z QbiF QbiE Qar QhF Qb5 QGi QY QT QyS QU4 Q2P QU Quw QBr QZ Qap QaF QbK QnW QoT QQ Qhy Qrq QbDE QaE QiI QaI Qm3 QaR QN Qaq Qat QLT QUG Qcp QQ4.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import asm.
Import alignment.
Lemma YgrA {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first child bound account storage:mapped s ->Ya s(strlit "child")child ->YH child ->YeV s bound child account storage ->Ybg s child msg ->evaluate(Yh0,s)=(None,t) ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Yb8 s t bs tx msg fence first/\
(forall i,List.In i[32;152;160] ->Yj t msg i=Yj s msg i).
Proof.
intros M Ch Fr Access Links Call L.
assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yi guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
assert(Arg:eval s(Var Local(strlit "child"))=Some(ValWord child))by exact Ch.
destruct(YVZ s t _ _ _ child _ Fn Arg Call)as(ret&last&Body& ->).
set(en:=unary_entry s(strlit "child")child)in Body.
assert(Name:Ya en(strlit "child")child)by(unfold Ya,en,unary_entry;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YaL YI(Yi guestFn_rollback_child_access)en)as(k&Debit).
set(R:=YS bs pl rows n bo arr tx log builder fence first).
assert(All:forall owns:word 64->N->Prop,Y7 s bs tx msg fence first owns ->Y7(set_locals(locals s)last)bs tx msg fence first owns/\
(forall i,List.In i[32;152;160] ->Yj last msg i=Yj s msg i)).
{ intros owns Rt.
pose proof(YqH s bs tx msg fence first owns R Rt L)as Rc.
destruct(YfSc en last bs tx msg fence first _ child bound account storage ret k M Name Fr(Yiv s en bound child account storage eq_refl Access)Links(Yi0 s en bs tx msg fence first _ Rc eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))ltac:(right;left;left;left;split;reflexivity)ltac:(right;left;right;split;reflexivity)ltac:(right;right;split;reflexivity)Body Debit)as(_&Post&Keep&_).
split.
- apply(YdY _ _ _ _ _ _(fun b len=>owns b len \/R b len)owns(fun _ _ O=>or_introl O)).
exact(Yi0 last(set_locals(locals s)last)bs tx msg fence first _ Post eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl)).
- intros i J;destruct Rt as(h&o&f&w&_&_&_&_&_&FM&MF&FH&_).
unfold Yj;apply(Keep fence(w2n first-w2n fence)_ ltac:(right;right;split;reflexivity)).
unfold YB;pose proof(w2n_lt h);rewrite Yq by(cbn in J;lia);cbn in J;lia. }
split;[intros owns Rt;exact(proj1(All owns Rt))|exact(proj2(All R L))].
Qed.
Theorem YgrB(s u t:state 64 HostMemory.HostMemory)child parent previous r bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in
YeQ bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybg s parent msg ->mapped u ->Ya u(strlit "child")child ->Yee u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->Ylj u parent previous ->Yj u parent 216=Word(n2w 0) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->evaluate(YjF,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->YIo u t parent previous bs tx msg fence first.
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Active Buf Bank Zero View Run Flow.
assert(Valid:Yyj u parent bs pl rows n bo arr tx log builder msg fence first)by(now left).
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(YpG Yh0 _ _ _ _ ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Roll&After).
destruct(YaL YI Yh0 u)as(k&W).
destruct(Yf8G s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Roll W)as(_&Ja&Ia&Va&High&_).
pose proof(YQ _ _ _ _ Roll M)as Ma.
destruct(YpG YUW _ _ _ _ ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(YpG YpL _ _ _ _ ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(YnM,a)=(None,c)).
{ unfold YnM;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(Ydgq a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(Yf7y a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account)as Vc.
pose proof(YQ _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.
assert(FC:Yj c parent 216=Word(n2w 0)).
{ pose proof Fr as(Pf&Roof&_).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->Yj c parent i=Yj u parent i).
{ intros i I;unfold Yj;rewrite(YLS a c parent None(proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
rewrite(Keep 216 ltac:(tauto));exact Zero. }
destruct Joint as(_& (ev&rec&x&y&Fc&_&_& (Ev&_) &_& (bound&Rows) &Links) &_).
unfold YF in Ev,Ch;rewrite Ch in Ev;injection Ev as<-.
assert(Ru:YeV u bound child x y).
{ destruct Rows as(A&B&Wa&Wb&Ra&Rb&Sep).
unfold YeV;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb(conj(YhF s u bound x Mem Dom Be Ra)(conj(YhF s u bound y Mem Dom Be Rb)Sep)))))). }
destruct(YgrA u a bs pl rows n bo arr tx log builder msg fence first child bound x y
M Name Fc Ru(Ynw s u child msg Mem Links)Roll(proj1(proj1(proj2 Active))))as(Ra&Sa).
destruct(evaluate_invariants _ _ _ _ Account)as(D&_&B&_).
assert(Word:forall q,scratchStart<=w2n q ->YAZ parent q ->memory c q=memory u q).
{ intros q H Away;rewrite(YLS a c parent None(proj1 Ma)Act Account q Away).
rewrite High by exact H;now rewrite Mem. }
assert(Heap:forall q,w2n q+8<=scratchStart ->memory c q=memory a q).
{ intros q H;apply(YLS a c parent None(proj1 Ma)Act Account).
intros i I;apply Yqj;[exact Fr|destruct I as[<-|[<-|[<-|[<-|[]]]]];lia|lia]. }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Prev:forall i,i<=80 ->Yj c previous i=Yj u previous i).
{ intros i Small;unfold Yj;apply Word.
- rewrite Yq by(pose proof(w2n_lt parent);lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Bc:Ylj c parent previous).
{ apply(Yzo u c parent previous);[|exact Bank].
intros i J;unfold Yj;apply Word.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in J;lia);lia.
- intros j H Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct J as[<-|[<-|[<-|[]]]];destruct H as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
refine(Ygr9 u c t parent previous bs tx msg fence first _(Ygr8 bs pl rows n bo arr tx log builder msg fence first c t Yz4 parent previous r(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC End Flow)).
refine(conj(proj1(proj1 Ic))(conj(proj1(proj2(proj1 Ic)))(conj _(conj _(conj _ _))))).
- intros q([(i&Small& ->)|Hi] &_);[apply Prev;lia|apply Word;[lia|]].
intros j H Eq;subst q;destruct H as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Hi by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros owns Rt;exact(Yi0 a c _ _ _ _ _ _(Ra owns Rt)D B(fun key _=>Y7r a c None key(proj1 Ma)Account)Heap).
- intros i J;rewrite<-(Sa i J);unfold Yj;apply Heap.
destruct(proj1(proj1(proj2 Ia)))as(h&o&f&w&_&_&Max&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Max;pose proof(w2n_lt h);rewrite Yq by(cbn in J;lia);cbn in J;lia.
- intros i H;apply Prev;lia.
Qed.
End QbiG.
Module QbiH.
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
Import Qbg6 Qbg4 QbQv Qbfy QbQE Qqz Qbfx QbiG Q8Z QbiF QbiE QU6 Qar QY QBx QZ QaF QbK QnW QoT QQ QJE QNY Qce Qac QaR QN Qd3 Qad QbXO QIx Qbaz Qbb1 Q7h Q5v.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YgrC(before s z head:S)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
child rec parent prev message result rest:mapped s ->Ylj s parent prev ->YCr bs pl rows n bo arr tx log buf msg fence first s ->YrH before s child rec parent prev(n2w 2)message rest ->
((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->YgmH head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->
~YPW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s z child rec parent prev message result ->YgmO s bs tx msg fence first parent prev z.
Proof.
intros M Bank(Joint&ev&r&p&pr&k&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&_)
(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink)Flow(en&mid&Path&Frame&K&Ch&Ms&Pre&Le&Ge&Failed)Fail.
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Pl);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
destruct(Failed Fail)as(Gm&Protection&Records&Flag&Pres&Replay&u&last&At&Cu&Ku&Mu&U&Dispatch&End&Mark&Buffer&Initial).
pose proof(YgmD s en mid child Frame Protection)as Safe.
pose proof Safe as(Keep&Keys).
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(Keep a H(YLh child a Fc(or_intror L)))).
assert(St:Ya5 mid child rec).
{ split;[unfold YF;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(YgmF s mid child child Safe Fc(or_introl eq_refl)Pl). }
set(builder:=BuilderKeyBuffer buf)in*.
destruct(YzP s en mid bs tx msg(YyV s en bs tx msg Frame)Replay(YQ3 s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads&Cells).
assert(Jm:YeQ bs pl rows n bo arr tx log builder msg fence first mid).
{ pose proof(Yqh mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
refine(Yg7e mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YF in E;rewrite A in E;injection E as<-.
exact(recovery_buffer s mid child child Safe Fc(or_introl eq_refl)B).
- destruct Joint as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YF in E;rewrite A in E;injection E as<-.
exact(Y8s s mid child child Safe Fc(or_introl eq_refl)msg Cells Links). }
pose proof(Y8s s mid child parent Safe Fr(or_intror Above)msg Cells Parent)as Pm.
assert(Mid:mapped mid)by(exact(YQ _ _ _ _ Pre ltac:(change(mapped(Yl en));rewrite Frame;exact M))).
assert(Um:mapped u)by(change(mapped(Yl u));rewrite U;exact Mid).
assert(Mem:memory u=memory mid)by exact(f_equal(@memory _ _)U).
assert(Slot:forall i,i<=232 ->Yj mid parent i=Yj s parent i).
{ intros i L;unfold Yj;apply Hi;destruct Fr as(H&EndP&_);rewrite Yq by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YUw mid parent).
{ apply(Ydgk s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YPZ mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first
St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 Joint)))as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite(f_equal(@globals _ _)U:globals u=globals(Yfn mid parent prev)).
unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE,Keys by(cbn;tauto);exact Empty. }
assert(Fu:Yj u child 160<>panSem.Word(n2w 0)).
{ unfold Yj;rewrite Mem;exact Flag. }
refine(YgmP s bs tx msg fence first parent prev last z(eq_sym End)_).
refine(proj1(YgmQ s bs tx msg fence first parent prev Low Gap Limit u last child ew result
Um Ku Cu Eu Fu Fr(proj1 Initial)_ Flow Dispatch)).
intros x y o Eq Name Arm Ok.
pose proof(eq_trans Eq U)as X.
assert(Mx:mapped x)by(change(mapped(Yl x));rewrite Eq;exact Um).
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yee x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YjZ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Bx:Yad x parent).
{ apply(YiV mid x parent);[rewrite(f_equal(@globals _ _)X:globals x=globals(Yfn mid parent prev));unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr(or_intror Above)Buf). }
assert(Rx:Ylj x parent prev).
{ apply(Yzo s x parent prev);[|exact Bank].
intros i I;unfold Yj;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Zero:Yj x parent 216=panSem.Word(n2w 0)).
{ unfold Yj;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal(@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal(@be _ _)X:be x=be mid);reflexivity. }
destruct(YgYI mid x y child parent prev o bs pl rows n bo arr tx log buf msg fence first
Jm(proj1 St)Fr Low Gap Pm Mx Name Ix Bx Zero View Arm Ok)as(Ky&Ry&Hy).
assert(Kx:Yfx mid x tx msg).
{ pose proof(YgYB bs pl rows n bo arr tx log builder msg fence first mid(proj1(proj1(proj1 Jm))))as Room.
refine(proj1(YgYA tx msg mid x Room(f_equal(@memaddrs _ _)X) (f_equal(@be _ _)X)_ _)).
- rewrite(f_equal(@globals _ _)X:globals x=globals(Yfn mid parent prev)).
unfold Yfn;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros;now rewrite MemX. }
split;[|exact Ry].
refine(conj _(conj(YgG s en y tx msg(Ygw s en tx msg Frame)
(YgG en mid y tx msg Records(YgG mid x y tx msg Kx Ky)))_)).
2:{ intros a W;rewrite(Hy a W),MemX;apply Hi;destruct Fr as(L&Roof&_);destruct W as[->|H];try rewrite Yq by(assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
exact(Ygr9 s x y _ _ _ _ _ _ _(Ygld s u x _ _ _ _ _ _ _ Eq Initial)
(YgrB mid x y child parent prev o bs pl rows n bo arr tx log buf msg fence first
Jm(proj1 St)Fr Low Gap Pm Mx Name Ix Bx Rx Zero View Arm Ok)).
Qed.
End QbiH.
Module QbiI.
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
Import Qwc QbNo Qar Qb5 QY QU QmG QZ Qap QaF Qpj QbK QaP QnW QoT QRV QQ Qb9h QxF Qrq QPR Qzg QaE QvL QJ Qby Q3g QN QQ3 Qat Qd3 Q8W Qxb QUG QbQw QQ4.
Open Scope N_scope.
Local Opaque Yh evaluate.
Theorem YgrD {F}(head s u v:state 64 F)child parent previous rec p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
YeQ bs pl rows n bo arr tx log builder msg fence first s ->YF s child ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->Ybg s parent msg ->mapped u ->Ya u(strlit "child")child ->Yee u parent previous bs pl rows n bo arr tx log builder msg fence first ->Yad u parent ->holds(suspended_output parent rec)(memory s) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G u ->w2n child+280<=w2n parent ->
(forall hp old fresh warm,YWC u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->let P:=Yg0o bs tx msg((old++fresh)++warm)parent fence in
YiY u parent P/\YuS u P) ->Ya u(strlit "out_start")(Yaa(memory s)rec 72) ->Ya u(strlit "out_size")(Yaa(memory s)rec 80) ->
(p=YjF \/p=Yld) ->evaluate(p,u)=(None,v) ->w2n child+280<=w2n previous ->Yad s parent ->Yw0 v scratchStart(w2n previous).
Proof.
intros builder G Joint Ch Fr Low Gap Parent M Name Active Buf SO View Pl Bo Gu Above Sites Hoff Hsize Which Arm Ahead Original.
pose proof View as View';injection View' as Mem Dom Be.
destruct SO as(Zero&_&Win).
assert(Valid:Yyj u parent bs pl rows n bo arr tx log builder msg fence first)by(left;unfold Yj;rewrite Mem;exact Zero).
assert(Prefix:forall f z,(f=Yh0 \/f=Ydb) ->evaluate(f,u)=(None,z) ->Yee z parent previous bs pl rows n bo arr tx log builder msg fence first/\
Yyj z parent bs pl rows n bo arr tx log builder msg fence first/\Yf8H u z parent).
{ intros f z Case Run.
assert(Post:Yee z parent previous bs pl rows n bo arr tx log builder msg fence first/\
Yyj z parent bs pl rows n bo arr tx log builder msg fence first/\
(forall i,YmO i ->Yj z parent i=Yj u parent i)).
{ destruct Case as[->| ->].
- destruct(YaL YI Yh0 u)as(k&W).
destruct(Yf8G s u z child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Run W)as(_&_&Iz&Vz&High&_).
split;[exact Iz|split;[exact Vz|]].
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
intros i Off;unfold Yj;rewrite Mem;apply High;destruct Off as[->|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(Yg0p head u z child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
M Fr Above Name Active Pl Bo Gu Sites Run)as(_&Iz&Fields).
split;[exact Iz|split].
+left;rewrite Fields by(unfold YAi;cbn;tauto);unfold Yj;rewrite Mem;exact Zero.
+intros i Off;apply Fields;destruct Off as[->|[->| ->]];unfold YAi;cbn;tauto. }
destruct Post as(Iz&Vz&B);split;[exact Iz|split;[exact Vz|split;[exact B|]]].
apply(YiV u z parent);[|exact B].
exact(pre_keys f u z None(proj1 M)ltac:(destruct Case as[->| ->];cbn;tauto)Run _(or_introl eq_refl)). }
destruct(Yf8K u v p parent previous None bs pl rows n bo arr tx log builder msg fence first Which M Fr Prefix Arm(or_introl eq_refl))as(Fields&Transfer).
assert(Pair:Yee v parent previous bs pl rows n bo arr tx log builder msg fence first/\Yyj v parent bs pl rows n bo arr tx log builder msg fence first).
{ refine(YgAI p u u v p child parent previous None bs pl rows n bo arr tx log builder msg fence first Which M M Fr Name(reached_root _ _)Active Valid _ Arm(or_introl eq_refl)).
intros f z Case _ Run;destruct(Prefix f z ltac:(tauto)Run)as(A&B&_);auto. }
destruct Pair as(((Ev&Cur&Emp&StackP) &Handles) &Vw).
assert(Words:forall key,(key=strlit "out_start" \/key=strlit "out_size") ->FLOOKUP(locals v)key=FLOOKUP(locals u)key).
{ intros key Keys;refine(YlD key p _ u v None Arm Logic.I);destruct Keys as[->| ->],Which as[->| ->];vm_compute;reflexivity. }
refine(YfU6 v parent previous(Yaa(memory s)rec 80) (Yaa(memory s)rec 72)
(YQ _ _ _ _ Arm M)Fr Ev _ _ _ _).
- unfold buffer_below_rec,Yaa;unfold Yj in Fields.
rewrite !Fields by(unfold YmO;auto);rewrite Mem.
destruct Original as(fp&Fp&Lo&Room&End).
destruct Joint as(_& (e&rr&aa&ak&_&_&_& (Ac&_&_&Stack0) &_) &_).
unfold YF in Ac,Ch;rewrite Ch in Ac;injection Ac as<-.
destruct Stack0 as(base&sp&cap&cursor&top&_&_&_&_&_&_&_&_&Fc&_&Ct&Bound).
rewrite Fp in Fc;injection Fc as<-.
exact(conj Lo(conj Room(N.le_trans _ _(w2n previous)End ltac:(lia)))).
- unfold Ya;rewrite Words by auto;exact Hsize.
- unfold Ya;rewrite Words by auto;exact Hoff.
- destruct Win as[Z|Fit];[now left|right;right].
unfold Yaa;unfold Yj in Fields;rewrite Fields by(unfold YmO;auto);rewrite Mem;exact Fit.
Qed.
End QbiI.
Module QbiJ.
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
Import Qb6 Q96 Qbar QY QU QmG QZ Qap QfQ QnW QRV Qd6 QQ QVl QeN QN Qaq Qb9j Qb9k.
Open Scope N_scope.
Local Opaque Yh evaluate.
Theorem YgrE {F}(u t:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first frames:Ycr u bs tx msg fence first frames ->List.In(parent,previous)frames ->Ycu u parent previous ->mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yee u parent previous bs pl rows n bo arr tx log builder msg fence first ->YIT u parent bs pl rows n bo arr tx log builder msg fence first ->YuC u parent fence ->evaluate(Ydb,u)=(None,t) ->Yb8 u t bs tx msg fence first/\
(forall i,List.In i[32;152;160] ->Yj t msg i=Yj u msg i).
Proof.
intros C In Pk M Fr Above Ch I Logs Floor Run.
destruct(YAV u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&Al&Limit&_&_&_&MF&FH&_).
destruct(Yf8Q u t hp M Ptr Al Limit Run)as(top&P&A&Span).
assert(Keep:forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory t a=memory u a).
{ intros a Cell.
exact(YgXr u t child parent previous bs pl rows n bo arr tx log builder msg fence first frames
C In Pk M Fr Above Ch I Logs Floor hp old fresh warm L Run a(or_introl(or_introl(or_introl(or_introl Cell))))). }
split.
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YZM u t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm(proj1 L)P A Span _ _ D B Keep);refine(Yf8M u t None _ _(proj1 M)Run);cbn;auto.
- intros i Off;unfold Yj;apply Keep;right;right;left.
pose proof(w2n_lt hp);unfold YB;rewrite Yq by(cbn in Off;lia);cbn in Off;lia.
Qed.
End QbiJ.
Module QbiK.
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
Import Qmf Qbfx QbiJ Q96 Qbax QEM QY QT QbA3 QbA0 QU QzS QAT Q87 QmG QZ Qap QfQ QaF QaP QnW QRV QQ Q2k QPR Qzg Qs5 QiJ QaE QVl QJ Qby Q3X QeN QN Qy7 QbQl Qat Qb9j QLT Qae Qbf Qad.
Open Scope N_scope.
Local Opaque Yh evaluate.
Theorem YgrF {F}(s t:state 64 F)parent child hp(P:footprint):mapped s ->YH parent ->w2n child+280<=w2n parent ->YF s parent ->Ya s(strlit "child")child ->Yo s hp ->w2n hp<=w2n Yz ->(forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a) ->P(parent+n2w 88)%w ->(forall a,P a ->YAZ parent a/\a<>(parent+n2w 96)%w) ->YiY s parent P ->YuS s P ->evaluate(Ydb,s)=(None,t) ->forall a,P a ->memory t a=memory s a.
Proof.
intros M Fr Gap Ev Ch Hp Hi Band Pub Away Own Union Run.
pose proof(YbNa Ydb s s t child None(proj1 M)Ch(reached_root _ _)Run(or_introl eq_refl))as Visit.
destruct(YaL YI Ydb s)as(k&W).
destruct(YCf _ _ _ _ _ Run W)as(vs&body&ls&sh&rv&z&cost&Args&L&Call&Work& -> &_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ch in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "incorporate_child_on_success")=Some([(strlit "child",One)],(Yi guestFn_incorporate_child_on_success,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
set(en:=Yax0 s child)in*;change(evaluate(Yi guestFn_incorporate_child_on_success,en)=(Some(panSem.Return rv),z))in Call.
exact(Yg9J s en z parent child hp rv P M Visit Fr Gap Ev Ev eq_refl Hp Hi Band Pub Away Own Union Call).
Qed.
Theorem YgrG {F}(u t:state 64 F)child parent previous bs pl rows n bo arr tx log builder msg fence first frames:Ycr u bs tx msg fence first frames ->List.In(parent,previous)frames ->Ycu u parent previous ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yee u parent previous bs pl rows n bo arr tx log builder msg fence first ->YIT u parent bs pl rows n bo arr tx log builder msg fence first ->YuC u parent fence ->evaluate(Ydb,u)=(None,t) ->forall i,i<=80 ->Yj t previous i=Yj u previous i.
Proof.
intros C In Pk Low Gap Mu Fr Above Ch I Logs Floor Run i Small.
destruct(YAV u _ _ _ _ _ _ _ _ _ _ _ _(proj2 I))as(hp&old&fresh&warm&L).
pose proof(proj1 L)as(Ptr&_&Limit&_).
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
set(P:=fun a=>a=(parent+n2w 88)%w \/a=(previous+n2w i)%w).
assert(Where:forall a,P a ->w2n a=w2n parent+88 \/w2n a=w2n previous+i).
{ intros a[->| ->];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);tauto. }
assert(High:forall a,P a ->scratchStart<=w2n a)by(intros a A;specialize(Where a A);lia).
assert(Away:forall a,P a ->YAZ parent a/\a<>(parent+n2w 96)%w).
{ intros a A;specialize(Where a A);split;[intros j J Eq|intro Eq];subst a.
- destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq in Where by(change(dimword 64)with 18446744073709551616;lia);lia.
- rewrite Yq in Where by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof Pk as(tab&kk&nn&oo&cc&sz&st&Htab&Ready&Order0&OwnLog&Bound&Later&Clear).
pose proof Order0 as(_&O0&N0&K0&Tb).
assert(Log:YiY u parent P).
{ destruct OwnLog as(l&data&count&cap&Slot&Vec&Ll&Top&Pos&Fit&Span&Apart).
exists l,data,count,cap;repeat first[split;[assumption|]].
specialize(Later l Slot).
destruct(Clear l data cap Slot(proj1 Vec) (proj2(proj2 Vec))ltac:(pose proof(w2n_lt l);lia))as(Higher&Lower).
intros a A[(j&J& ->)|Cell];specialize(Where _ A).
- cbn in J;rewrite Yq in Where by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
- destruct(N.lt_ge_cases(w2n data)scratchStart)as[Heap|Scratch];[|specialize(Higher Scratch);lia].
destruct(Lower Heap(cap-1)ltac:(lia))as((h&_&Edge&Max) &_).
change(w2n h<=scratchStart)in Max;pose proof(High a A);lia. }
assert(Union:YuS u P).
{ pose proof(YfA9 u parent previous(YeM u parent previous Pk))as Own0.
assert(Etab:Yaa(memory u)parent 136=tab)by(unfold Yaa;unfold Yj in Htab;now rewrite Htab).
assert(D0:QbA3.parent_deletion_sites u bs tx msg((old++fresh)++warm)parent).
{ apply(YfA1 u parent hp bs tx msg((old++fresh)++warm)Mu Fr(proj1(proj1 I))Ptr Limit).
destruct(YfA2 u u parent Own0 eq_refl eq_refl(fun _ A=>A))as(Own&keys&nodes&ord&cap&size&stride&R&Order).
split;[exact Own|split;[exact(YfSW u parent child Mu(proj1(proj1 I))Ch Above Fr)|]].
exists keys,nodes,ord,cap,size,stride;split;[exact R|split;[exact Order|]].
rewrite Etab in R|- *;intros ns Ns Lo a A.
exact(YfId u bs pl rows n bo arr tx log builder msg fence first frames parent previous hp old fresh warm C In L tab Htab keys nodes ord cap size stride R ns Ns Lo a A). }
intros en dst src At D S;right;right;right.
destruct(Yf9s u en parent dst(proj1 Mu)(proj1(proj1 I))At D)as(caller&Call&Mem2&Dom2& ->).
destruct(D0 caller Call Dom2)as(Field&keys&nodes&ord&cap&size&stride&R&Order&Keep&_).
assert(E:Yaa(memory caller)parent 136=tab)by(rewrite<-Etab;unfold Yaa;now rewrite Field).
rewrite E in D|- *;rewrite Etab in R,Order,Keep.
destruct(Yf9n u en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Mu L At)as(stop&Ptr' &Lo&Hi).
assert(Re:YmV en tab kk nn oo cc sz st).
{ refine(YUN u en tab kk nn oo cc sz st Ready(YbD _ _ _ _ At)_ _).
- intros low(h&H&B&_);change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp))in Ptr;rewrite Ptr in H;injection H as<-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
exists kk,nn,oo,cc,sz,st;split;[exact Re|].
intros a A;specialize(Where _ A).
split;[change(w2n Yz)with scratchStart;lia|unfold YFl,Yth;lia]. }
exact(YgrF u t parent child hp P Mu Fr Above(proj1(proj1 I))Ch Ptr Limit(fun a A=>or_intror(High a A)) (or_introl eq_refl)Away Log Union Run _(or_intror eq_refl)).
Qed.
Theorem YgrH(u t:state 64 HostMemory.HostMemory)child parent previous bs pl rows n bo arr tx log builder msg fence first frames:Ycr u bs tx msg fence first frames ->List.In(parent,previous)frames ->Ycu u parent previous ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->mapped u ->YH parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yee u parent previous bs pl rows n bo arr tx log builder msg fence first ->YIT u parent bs pl rows n bo arr tx log builder msg fence first ->YuC u parent fence ->evaluate(Ydb,u)=(None,t) ->YIo u t parent previous bs tx msg fence first.
Proof.
intros C In Pk Low Gap M Fr Above Ch I Logs Floor Run.
destruct(YgrE u t child parent previous bs pl rows n bo arr tx log builder msg fence first frames
C In Pk M Fr Above Ch I Logs Floor Run)as(Pres&Slots).
pose proof(YgrG u t child parent previous bs pl rows n bo arr tx log builder msg fence first frames
C In Pk Low Gap M Fr Above Ch I Logs Floor Run)as Words.
pose proof(proj1 I)as(Ev&Cur&_).
refine(conj _(conj _(conj _(conj Pres(conj Slots _))))).
- unfold YF;rewrite(Yf8M u t None(strlit "ev")ltac:(cbn;auto) (proj1 M)Run);exact Ev.
- rewrite(Yf8M u t None(strlit "cur_cont")ltac:(cbn;auto) (proj1 M)Run);exact Cur.
- intros a([(i&Small& ->)|Hi] &_);[apply Words;lia|].
exact(YgY4 u t child parent previous bs pl rows n bo arr tx log builder msg fence first frames
C In Pk M Fr Above Ch I Logs Floor Run a(or_intror Hi)).
- intros i J;apply Words;lia.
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
Import Qwc Qbfx Q8Z QbiF QbiE QbiK QbNo Q96 Qar QY QyS QU QBr Qv3 QmG Qap QfQ QnW QQ QxF QVl QeN QN Q8W.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YgrI(head u v:state 64 HostMemory.HostMemory)child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in
mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yee u parent previous bs pl rows n bo arr tx log builder msg fence first ->Ylj u parent previous ->Yj u parent 216=Word(n2w 0) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->Ycr u bs tx msg fence first[(parent,previous)] ->Ycu u parent previous ->YIT u parent bs pl rows n bo arr tx log builder msg fence first ->YuC u parent fence ->evaluate(Yld,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->YIo u v parent previous bs tx msg fence first.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu Logs Fu Arm Ok.
pose proof(Y6Y u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
unfold Yld in Arm.
destruct(YpG Ydb Yue _ _ _ ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
destruct(Yg0p head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_&Ic&Fields).
assert(ZeroC:Yj c parent 216=Word(n2w 0))by(rewrite Fields by(unfold YAi;cbn;tauto);exact Zero).
assert(Bc:Ylj c parent previous).
{ apply(Yzo u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold YAi;cbn in Hit|- *;tauto. }
exact(Ygr9 u c v parent previous bs tx msg fence first(YgrH u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Low Gap Mu Fr Above Ch Iu Logs Fu Succ)
(Ygr8 bs pl rows n bo arr tx log builder msg fence first c v Yue parent previous o(or_intror eq_refl) (YQ _ _ _ _ Succ Mu)Fr Low Gap Bc Ic ZeroC Tail Ok)).
Qed.
End QbiL.
Module QbiM.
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
Import Qb6 Qbay Qbfx Q8Z QbiE Qar QY QyS QTn Q7a QBr Qv3 QZ Qap QakK QnW QaZ Qbn QRV Qd6 QQ QTD QXc QxF Qhy Qrq QRG QoF QbDZ Qm3 QN QEL Qae QQ4 Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QbbU Qbg6 QbXO Qbaz QIx QbiF Qce QaF Qac QbbT Qe0 QdZ.
Theorem creation_result(s t:S)ev rec r bs tx msg fence first:mapped s ->YH ev ->Ya5 s ev rec ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ylj s ev rec ->record_room tx msg s ->evaluate(YIH,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->YgmO s bs tx msg fence first ev rec t/\record_room tx msg t.
Proof.
intros M Fr(Act&Cur& (empty&Emp) &Stack)Low Gap Bank Room Run Flow.
destruct(YgZq s t r ev empty(proj1 M)Act Emp Run Flow M)as(x&z&Mx&G&Dx&Bx&Clear&Push&End).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yj x ev i=Yj s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yq in Eq by lia;lia. }
pose proof(Yzo s x ev rec Slots Bank)as Bk.
assert(Sx:Ya5 x ev rec).
{ split;[unfold YF;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base&sp&cap&fp&top&L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
assert(Flow':YaX r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Ytj push_address x z ev rec 1 r ltac:(vm_compute;reflexivity)Mx Fr Sx Push Flow')as((Ez&Cz&_) &Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
assert(W:forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros a A;rewrite(Keep a A);apply Clear;intros i I Eq;subst a;cbn in I;rewrite Yq in A by lia;lia. }
assert(Prev:forall i,i<=80 ->Yj z rec i=Yj s rec i).
{ intros i Small;rewrite(Ygr6 x z[Var Local(strlit "av")]ev rec r Mx Fr Sx Gap Bk Push Flow i Small).
apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;rewrite !Yq in Eq by lia;lia. }
assert(High:forall a,Y5n ev a ->memory z a=memory s a).
{ intros a A;rewrite(YgY7 x z[Var Local(strlit "av")]ev rec r Mx Fr Sx Push Flow a A).
apply Clear;intros i I;apply(proj2(YgY5 ev a Fr A));cbn in I;lia. }
destruct(YgYA tx msg s z Room(eq_trans D Dx)(eq_trans B Bx)ltac:(rewrite G in Keys;apply Keys;cbn;tauto)W)as(Calls&RoomZ).
apply(good_frame s bs tx msg fence first ev rec z t End).
refine(conj(conj _(conj Calls High))RoomZ).
refine(conj Ez(conj Cz(conj _(conj _(conj _ _))))).
- intros a([(i&Small& ->)|Hi] &_);[apply Prev;lia|exact(High _(or_intror Hi))].
- intros owns Rt;refine(Yi0 s z _ _ _ _ _ _ Rt(eq_trans D Dx)(eq_trans B Bx)_ W).
intros k H;rewrite G in Keys;apply Keys;unfold YQw;apply List.in_or_app;now right.
- intros i J;unfold Yj;apply W.
destruct Room as(h&_&Max&EndM&_);pose proof(w2n_lt h);cbn in J;rewrite Yq by lia;lia.
- intros i I;apply Prev;lia.
Qed.
End QbiM.
Module QbiN.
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
Import Qwc Qbfx Q8Z QbiF QbiE QbiK QbNo Q96 Qar QY QyS QU QBr Qv3 QmG Qap QfQ QnW QQ QxF QVl QeN QN Q8W QbiM Qbg6 Qbaz QIx Qbb0 Qbax QbbT QUT.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YgrJ(head u v:state 64 HostMemory.HostMemory)child parent previous o
bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:let builder:=BuilderKeyBuffer buf in
mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->Yee u parent previous bs pl rows n bo arr tx log builder msg fence first ->Ylj u parent previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u ->Ycr u bs tx msg fence first[(parent,previous)] ->Ycu u parent previous ->YIT u parent bs pl rows n bo arr tx log builder msg fence first ->YuC u parent fence ->evaluate(Yzs,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->YgmO u bs tx msg fence first parent previous v/\record_room tx msg v.
Proof.
intros builder Mu Fr Low Gap Above Ch Iu Bank Pl Bo Gu Cu Pu Logs Fu Arm Ok.
pose proof(Y6Y u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(YpG Ydb YIH _ _ _ ltac:(apply Ymv;unfold Ymi;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
destruct(Yg0p head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_&Ic&Fields).
assert(Bc:Ylj c parent previous).
{ apply(Yzo u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold YAi;cbn in Hit|- *;tauto. }
destruct(creation_result c v parent previous o bs tx msg fence first(YQ _ _ _ _ Succ Mu)Fr(proj1 Ic)Low Gap Bc(YgYB bs pl rows n bo arr tx log builder msg fence first c(proj1(proj1(proj2 Ic))))Tail Ok)as((Exit&Calls&High) &Room).
pose proof(YgYG u c child parent previous bs pl rows n bo arr tx log buf msg fence first
Mu Fr Above Ch Iu Sites Succ)as Records.
refine(conj(conj(Ygr9 u c v parent previous bs tx msg fence first(YgrH u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Low Gap Mu Fr Above Ch Iu Logs Fu Succ)Exit)
(conj(YgG u c v tx msg Records Calls)_))Room).
intros a W;rewrite(High a W).
exact(YgY4 u c child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu Succ a W).
Qed.
End QbiN.
Module QbiO.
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
Import Qb6 QHf QY Qap QfQ Qs5 QiJ QaS QeN Qkk QN Qaq.
Open Scope N_scope.
Local Opaque Yh evaluate.
Lemma YgrK {F}(x s:state 64 F)bs tx msg fence first p r:YH p ->memaddrs s=memaddrs x ->
(forall low,YaJ low(globals x) ->YaJ low(globals s)) ->Yb8 x s bs tx msg fence first ->Ycr x bs tx msg fence first[(p,r)] ->Ycu x p r ->YjO x bs tx msg fence first p ->
(forall a,w2n r+104<=w2n a ->memory s a=memory x a) ->
(forall b len,Yev x p b len ->forall a,YB b len a ->Yed x p a ->memory s a=memory x a) ->Ycr s bs tx msg fence first[(p,r)] /\Ycu s p r/\YjO s bs tx msg fence first p.
Proof.
intros Fr D Mono Pres(owns&R&Seg)Full Log High Low.
assert(K:forall a,Yed x p a ->memory s a=memory x a).
{ intros a A;pose proof R as(hp&os&fs&ws&H&_).
pose proof(YeM x p r Full)as Pair.
destruct(YfAC x p r hp Pair H Fr a A)as[Bound|Above];[|exact(High a Above)].
destruct(YJH x p r hp a Pair Fr H A Bound)as(b&len&Rg&Cont).
exact(Low b len Rg a Cont A). }
split.
- exists owns;split;[exact(Pres owns R)|].
intros q u[Eq|[]]b len T;injection Eq as<- <-.
exact(Seg p r(or_introl eq_refl)b len(YfIk x s p r b len Full K T)).
- split;[exact(Yns x s p r Full D Mono K)|].
intros l data cap Slot Data Cap Small Heap.
destruct Full as(tab&keys&nodes&ord&max&size&stride&Tab&_).
assert(P:Yj x p 88=panSem.Word l).
{ rewrite<-Slot;unfold Yj;symmetry;apply K;left;exists tab;split;[exact Tab|now left]. }
assert(Hd:forall i,List.In i[0;8;16] ->Yj s l i=Yj x l i).
{ intros i I;unfold Yj;apply K;right;exists l;split;[exact P|exists i;auto]. }
rewrite Hd in Data,Cap by(cbn;auto).
destruct(Log l data cap P Data Cap Small Heap)as(B&X&T&O).
split;[exact B|exists X;exact(conj(Pres X T)O)].
Qed.
End QbiO.
Module QbiP.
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
Import Qbfx Qbg5 QY QpU Qag QU QUT Qcc Qpz Qv3 Qap QaF QJv QQ Qrq Qac QN QcJ QbXO QIx Qbaz Qbb2 Qbg6.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(base:S)(bs tx msg fence first parent prev:word 64).
Context(Low:scratchStart<=w2n prev)(Gap:w2n prev+104<=w2n parent)(Limit:w2n msg+176<=scratchStart).
Let Good:=fun s=>YgmO base bs tx msg fence first parent prev s/\record_room tx msg s.
Lemma normal_creation_choice(s t:S)child empty o:Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yj s child 160=panSem.Word(n2w 0) ->
(forall x u,Yl x=Yl s ->Ya x(strlit "child")child ->Ya x(strlit "empty")empty ->evaluate(Yzs,x)=(o,u) ->Good u) ->evaluate(Yi7,s)=(o,t) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros Kind Child Empty Flag Arm Body GoodFlow.
set(x:=set_var(strlit "empty")(ValWord empty)s).
assert(G:eval s YTn=Some(ValWord(n2w 1)))by(unfold YTn;cbn[eval];rewrite Kind;reflexivity).
let other:=eval cbv delta[Yi7 Yd5]iota beta zeta in(match Yi7 with If _ _ b=>b|_=>panLang.Skip end)in change(evaluate(If YTn YbNn other,s)=(o,t))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite G in Body.
change(evaluate(YbNn,s)=(o,t))in Body;rewrite(proj1 create_choice_shape)in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
change(eval s(Var Global(strlit "evm_empty")))with(FLOOKUP(globals s)(strlit "evm_empty"))in Body;rewrite Empty in Body.
assert(Sh:bool_decide(One=shape_of(ValWord empty))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in Body.
change(set_locals(locals s|+ (strlit "empty",ValWord empty))s)with x in Body.
destruct(evaluate(YbNo,x))as[r v]eqn:Choice;injection Body as<- <-.
assert(Cx:Ya x(strlit "child")child)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
set(test:=Cmp NotEqual(Yk4 160)(panLang.Const(n2w 0)):exp 64).
rewrite(proj2 create_choice_shape),evaluate_eqn in Choice;cbn[evaluate_body]in Choice;fold test in Choice.
assert(Read:exists err,eval x(Yk4 160)=Some(ValWord err)).
{ unfold test in Choice;cbn[eval]in Choice;destruct(eval x(Yk4 160))as[[[w]| | ]|]eqn:R;try(eexists;reflexivity);injection Choice as<- <-;destruct GoodFlow as[Bad|[val Bad]];discriminate Bad. }
destruct Read as(err&E).
pose proof(Yme _ _ _ _(QU.Ybe x _ _(n2w 160)Cx)E)as Cell.
change(Yj s child 160=panSem.Word err)in Cell.
rewrite Flag in Cell;injection Cell as<-.
assert(T:eval x test=Some(ValWord(n2w 0)))by(unfold test;cbn[eval];rewrite E;reflexivity).
rewrite T in Choice;change(evaluate(Yzs,x)=(r,v))in Choice.
assert(Ex:Ya x(strlit "empty")empty)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
eapply good_frame with(s:=v);[reflexivity|exact(Arm x v eq_refl Cx Ex Choice)].
Qed.
Theorem YgrL(s t:S)child empty r:mapped s ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yj s child 160=panSem.Word(n2w 0) ->YH parent ->YF s parent ->
(forall x u o,Yl x=Yl s ->Ya x(strlit "child")child ->Ya x(strlit "empty")empty ->evaluate(Yzs,x)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->evaluate(Yd5,s)=(Some r,t) ->Good t.
Proof.
intros M K Ch Empty Flag Fr Act Arms Flow Run.
assert(Keep:forall u o,evaluate(Yi7,s)=(o,u) ->
(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u).
{ intros u o B F;exact(normal_creation_choice s u child empty o K Ch Empty Flag(fun x z E C Emp R=>Arms x z o E C Emp R F)B F). }
change(evaluate(Seq Yi7 Yi6,s)=(Some r,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yi7,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv& ->)|(exn& ->)].
+exfalso;exact(Yiq Yi7 eq_refl _ _ _ Prefix).
+exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YQ _ _ _ _ Prefix M)as Mu.
assert(Ev:YF u parent).
{ unfold YF;rewrite(Yar _ _(proj1 active_writer_table)(Yi7,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
destruct(Keep u None Prefix(or_introl eq_refl))as((X&C&W) &Room).
destruct(YgYL base tx msg parent u t _ Mu Fr Ev Run(conj C(conj Room W)))as(Ct&Rt&Wt).
exact(conj(conj(YgmL base bs tx msg fence first parent prev Low Gap Limit u t _ Mu Fr Ev Run X)
(conj Ct Wt))Rt).
Qed.
End Dispatch.
End QbiP.
Module QbiQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qp6 Qb8V Qb8W Qqz Qar QY QT QU QZ QaD QQ Qab QJ Qb9 Qi5 QzI QiN QajH QN Qaq QyJ Qas QnQ QG Qae QeQ Qcp Qac Qbff Qbq Qb8H QaR Qjq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YgrM {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first(packet:word 64)address off tab key value ret:let builder:=BuilderKeyBuffer buf in
mapped start ->Yg8 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->List.In off[16;48;64] ->Yj s tx off=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->reached QG.entry_call start(Yi guestFn_jset)s ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->Yka s t/\YqX s t bs tx msg/\YEF s t bs tx msg fence first.
Proof.
intros builder Ms(prior& (rn&L&N&_&D&_& (hp&old&fresh&warm&Lay) &O&Ext&Cv) &_)Before After Field Slot T K V At Run.
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&Gr&_).
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&Journal&Cap&_) &_).
assert(Fit:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YDE QG.entry_call start s t hp log tab key value ret M H Lim Fit Journal Cap T K V At Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
pose proof(path_mapped _ _ _ _ Ms AtE)as Me.
destruct(Yf3N s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm prior L tab
Lay Ext Cv ltac:(left;exists off;split;[cbn in Field;cbn;tauto|exact Slot]))as(r&Addr&Ready&Apart).
destruct(O hp rn H N off Field)as(q&Sq&Tr&Far&_).
assert(q=r)by(apply(Ya8 s hp hp q r(proj1 Tr)Ready);congruence).
subst q.
assert(Hen:Yo en next).
{ unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Rs:YaP en next r).
{ apply(YXg en hp next r);[|exact(proj1 Span)].
apply(Yeq s en hp r Tr De Be).
intros b len a Seg C.
pose proof(YiS s hp r b len Tr Seg).
pose proof(Far log YJ b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold YB,YV in*;lia. }
rewrite<-Addr in Te.
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byt&_).
destruct(YoX en fin next rv Me Hen Aln(proj2 Span)Ev)as(Keys&top&P&_&Grow).
split.
{ refine(YoD s fin t _(YmE fin t Ft)).
split.
- intros a Hi;rewrite(YLl en fin next r key value rv(proj1 Rs)Hen(proj2 Span)Me Te Ke Ve Ev a Hi).
apply Jf;[right;lia|lia].
- split.
+intros k I;rewrite Keys by(cbn[Yw1 map List.In];cbn[List.In]in I;tauto).
rewrite Ge,!FLOOKUP_UPDATE.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];repeat destruct(decide _);congruence.
+split;[exact(eq_trans Dom De)|].
intros low(h&Ph&Rg);unfold Yo in H;rewrite H in Ph;injection Ph as<-.
exists top;split;[exact P|lia]. }
split;[|].
2: { intros owns(h&os&fs&ws&Ph&_&_&_&_&_&_&_&_&_&_&Tx&_&Group&_&Bounds)b len Own Low a Cell.
unfold Yo in H,Ph;rewrite H in Ph;injection Ph as<-.
destruct(YWG off ltac:(cbn in Field;cbn;tauto))as(spec&Tin&Mut&Eq);subst off.
destruct(Ybn s tx _ _ spec Tx Tin)as(pre&item&post&Fresh& ((_&Sl) &_)).
rewrite Slot in Sl;injection Sl as S.
assert(I:List.In item((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Fresh;apply in_elt).
destruct(proj1 Group item I)as(Rd&Clear).
assert(item=r)by(apply(Ya8 s hp hp item r Rd Ready);congruence).
subst item;destruct(Bounds b len Own)as(Lo&Sz&Roof).
change(memory(Yl t)a=memory s a);rewrite Ft;change(memory fin a=memory s a).
transitivity(memory en a).
- apply(YHg en fin next r key value rv a(proj1 Rs)Hen(proj2 Span)Me Te Ke Ve Ev).
exists b,len;exact(conj Lo(conj Sz(conj(N.le_trans _ _ _ Roof(proj1 Span))(conj(proj1(Yfk _ r)Clear b len Own)Cell)))).
- apply Jf;unfold YB in Cell;[left;lia|lia]. }
refine(YzP s fin t bs tx msg _(YyV fin t bs tx msg Ft)).
intros Reads.
assert(Keep:forall a,Yf3H s bs tx msg old fresh warm a ->memory fin a=memory s a).
{ intros a A.
destruct(Yf3O s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm a Lay A)as(b&len&R&Low&Sz&End&C).
transitivity(memory en a).
- apply(YHg en fin next r key value rv a(proj1 Rs)Hen(proj2 Span)Me Te Ke Ve Ev).
exists b,len;exact(conj Low(conj Sz(conj(N.le_trans _ _ _ End(proj1 Span))(conj(proj1(Yfk _ r)Apart b len R)C)))).
- apply Jf;[left;unfold YB in C;lia|].
destruct A as[B|[X|[Y|(u&c&k&J&Peer&Seg&Cont)]]];try(unfold YB in*;lia).
pose proof(proj2(proj1 Gr u J)log YJ c k ltac:(left;left;right;right;right;left;right;auto)Seg).
unfold YB,YV in*;lia. }
split.
- exact(Yf3L s fin bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay P(N.le_trans _ _ _(proj1 Span)(proj1 Grow)) (eq_trans Dom De)(eq_trans Byt Be)Reads Keep).
- intros i J;unfold Yj;apply Keep;right;right;left;unfold YB;pose proof(w2n_lt hp);destruct J as[->| ->];rewrite Yq by lia;lia.
Qed.
End QbiQ.
Module QbiR.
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
Import Qb8V Qqz Qbfe Qb5 QY QZ Qap QaF QbK Qce Qby QN Qd3.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition YBx {F}(s:state 64 F)child rec bs tx msg:Prop:=Ya5 s child rec/\Yad s child/\Ybg s child msg/\
YJ9 s bs tx msg.
Lemma YgrN {F}(s t:state 64 F)child rec bs tx msg:YH child ->Ygka s t ->YqX s t bs tx msg ->YBx s child rec bs tx msg ->YBx t child rec bs tx msg.
Proof.
intros Fr Prot R((A&Cur& (ew&Empty) &base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&High&Bottom&Floor&Ordered&Top) &Buf&Links&Reads).
destruct(Prot top High)as(W&K&_).
destruct(R Reads)as(Rt&Cells).
assert(H:forall i,i<=232 ->Yj t child i=Yj s child i).
{ intros i L;unfold Yj;apply W;destruct Fr as(Lo&Hi&_);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity);rewrite Yq by lia;lia. }
split.
- split;[unfold YF;rewrite K by(cbn;tauto);exact A|].
split;[rewrite K by(cbn;tauto);exact Cur|].
split;[exists ew;rewrite K by(cbn;tauto);exact Empty|].
exists base,sp,cap,fp,top;rewrite !H by lia.
rewrite(K(strlit "scratch_ptr")), (K(strlit "frame_mem_ptr"))by(cbn;tauto).
exact(conj B(conj Sp(conj Cap(conj Size(conj Limit(conj Low(conj Gap(conj High(conj Bottom(conj Floor(conj Ordered Top))))))))))).
- split;[apply(YiV s t child);[apply K;cbn;tauto|intros i I;apply H;unfold YmO in I;lia|exact Buf]|].
split;[|exact Rt];unfold Ybg,Yaa;unfold Yj in H,Cells.
rewrite !H by lia;rewrite !Cells by auto;exact Links.
Qed.
End QbiR.
Module QbiS.
Import Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qb9 QaQ Qfh.
Import Base Classical.
Import panSem.
Import SourceSemantics Parameters.
Import QCc QIw Qdc Qas QbA Qa3 Qaq Qjn QU QaB Qad Qae QGM QY QQ QJ QQW Qcp QbQ QaU Qnm Q0h Qax QN QT.
Import extra.
Import panLang.
Import lemmas.
Import QN QT Qae Qad QQ Qah Qac QJ QQW Q2A Qoy Qcp Qas Qaq Qnq QaB Qhv QY QU QZ Qlx QiN QjS QeQ QcK Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgs Qai QfD QZ Qha Qg3.
Import words.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QY QU Qaw Qak Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QGa Qcm Qbq QCB QbF Qb1 Qfh Qby Qo0 Qcp QCD Qa9 QaA QaI Qae QZ QaAl Qacq QjS QZW QAJ Qbh Qaq QhF Qap Qb9f Qb9 Qb5 QdE Qk3 QbJ5 QIw QiK.
Import asm.
Import QiF QFp Qmd Qi3 Qax QfE Qcn QaS QIj Qbr QbX.
Import list.
Import alist.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap.
Import QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac QkP QaA.
Import Qc0 Qbo QQ Qag ProtectedGlobal Qae Qad Qaa Qdv Qlv Qe5 QbD.
Import Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf.
Import Qei Qki Qbn Qah Qka QkX QdZ QiX Qbe Qmo Qq3 PlacedSites.
Import Quq QrG QsH Qgk Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE.
Import Qfb Qot SiteEm Qs2 Qs7 Qtd Qux Qh7 Qhv.
Import Qsr Qtw Qm8 Qr0 Qtj QsF Qix Qkp QkV Qmz Qdu Qtk.
Import QoZ HandlerFam3 Qs3 CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3.
Import QqX QhK Qbb QhN Qtr Qau Qaw QbI QsN QcA Qbw SiteTracker.
Import Qti Qo5 QnY Qsp Qih Qrt Qio QrX Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QtB Qmg QaY QaB Qd0 QsA Ql3 Qy1 Qy9 Qoj QE6 QBS QbN QFC Qdx QcG QbL QG Qc4 Qco Qfl QH0 QEd QHw QHJ QxS Qdm QHR QIi Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qan QaT Qaj QaM Qcl Qa7 Qvu Qbj Qsa Quf QbG Qcd Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz QDw Qeu QEH Qai Qrh QjO QfZ Qdq QfC QEu Qmn QbE QDW Qfw Qfu QbC QgP QaI QgO QxK QwY QDB Qc1 QlI QHz QFn QHD Qrx Qay Qtq Qzk QDq Qii QEo QER QHe QbB QdU Qdr Qgd QcJ Qs0 Qpb QaO QcZ Qpx QkY Qgw QbY Qmy Qd5 Qcc QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qcx Qv9.
Import QA2 QA5 QEW QGv Qkw QGQ LowCells QGU QGV QGw QGB QiZ.
Import Qby QFU QG4 QFL QiV QA9 QHv Qav Qdg QeG QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg Qc2 QeS Qbs Qb1 Qcm Qar Qaz QgK Qbm Qfc Qkh QaV QgG QG7 QE9 Qcy Qvj Qep Qhz Qb7 Qbi Qbv Qsh QrH QAR QCi Qtx Qqq QD1 QFd Qez QsO QsG Qd8 QdW Qdh Qig Qfd QAD Qeb QDk QiQ QuU QCn Qog Qbq Qaq QiS QaW Qbd QaQ Qa9 QCP Qwt QDa Qas QaH Qb3 QH4 Qgs QfD Qha Qg3 QaN Qck Qf3 Qbz Qda Qfy Qf2 QaX Qa4 QcU QeB QbQ Qd4 QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qev Qf0 QaD QbA Qdc Qdy Qa3 QfV Qh3 Qf6 Qgr QcK Qkn QfX Qcs QdA Qgc Qgn Qj5 QgN QlU QdD Qu7 QbJ QH5 Qob QHA Qwr Qh2.
Import panProps.
Import finite_map alist.
Import QH3 QIF QIQ QIC QJI QKg QI5 QJT QCQ QJV QKh QJW QKr Qm2 QKz QuQ QJU QKf QKn Qmv QJG QJF QKe QiW Qjq Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QaC QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QaL QfT Qdf QnN QaG QpO Qqg Qa0 QdP QcX Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll QpR Qy4 Qpw QjL Qxe Qx6 QfR Qba QyB QxU Qy6 QzU QAE QIJ QIO Qx5 QIV QkU QIP QJn QKo Qj0 QiT QJY QKx Qkf Qb4 QdM QcP QgE Qfe Qc5 QcH QlW Qa8 Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qvt Qew Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QoJ QJo QIR Qqj QKt Qq6 QjC QfK Qyv Qua QpB QKW QpI.
Import Parameters SourceSemantics.
Import option.
Import QJZ Qun QJf Qci QIt QIb QHC QGP QAA QHY QtQ QoM Qbf QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK Qq6 Qa7 QjC QpI QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qdi QdO Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QfS QA3 Quo QDH QDY QDZ QD8 QDy QDz QK4 QrB Qxg QcO Qyl QxM Qxj QuX QGj QLd.
Import QKQ Qqp Qow QqO QlJ QKA LinRel QEp QBB QD2 QE7 LinDom.
Import QEZ QGJ QKu QLl QBu QxV QIv QoJ.
Import ZArith.
Import QxP QgC Qv4 QFq QFr QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QtW QAf QLh QLp QJ0 QLw QE5 QLA QvR QLq.
Import Qun QiF Qoj Qkb QcA SiteTracker Qd0 Qkw.
Import Qdi Qph Qs1 Qmk Qnl QdO Qae QaH QlC QeP Qeo Qef QY QdR QqF Qa2 Qax Qbt Qdu.
Import Classical.
Import QJ Qao QU QA1 Qad Qaw QaZ Qi6 QdI QbB Qj0 Qeq QtW Qd0 QcA QlJ.
Import Qcd QpB QfH QeA Qan QeU Qih QnV Qmg Qak QhK Qbe QES QLr Qbd QGZ QGc QAS QlP Qax Qbr QIS QN Qa6 Qbv QJ1 QB4 QFY QKJ QFs QBQ Qay QhF QuY QtF Qbb QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR Qci QmI Qar QgH.
Import QNB QJa QNf SiteTracker QaC QHZ Qds QKw QKm QKU Qab QI4.
Import QEY Qac Qcm Qbs QaR Qb9 QMj QJS Qbm QfS Qi5 QFw QHl QEg QeH Qa7 Qag QBf QMO Qw5 QQ QaB QDo QNa QAu QHH QyJ QnQ QNo QGS QOu Qa9 QjS QGl QLu QFF QIf Qp2.
Import QMU QOo.
Import QO8 QLX QJ7 QIX QIm QNV QPr QH7 QOJ Qme QNb QgU QpA QOK QPs QIu QtH Qah QOY Ql5 Qo0 Qkt QaP QQf QPx QPg QPd Qt6 Qd4 QaQ QcC QaW Quo QQj QKR QsD QQy QCX QEX QDL QQE Qjq QzE QNH QOR QBg QxL QazQ QO9 Qas Qae Qd6 Qxm QzO Qsq QkZ QaD.
Import Qc0 Qaq QaI Qfh Ql7 Qbo Qbh Qbq QaH QbF QaA QY QZ QiK QeQ Qcp QiN Qb5 Qby Qap.
Import ffi.
Import QbI QcX Qdr Qkg Qzj Qca Qbc QcC Qax Qb0f Qb0i Qb0h Qb0w Q2B Qan QcA QdU Qc4 Qdx QcG QaM Qds Qcd QaN Qaw Q5h Qeu QaC Qv6 QnD Qa0 QbJ QbQ Qgh Qa4 Qdd Qc1 Qam QiB Qrj Qb1o QFE QiY Qamr Qjn Qay Qiv QcQ QarY QiK QbKH QazR QYR QbKI Qd6 QeQ QIw QzI QA7 QbA QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 Qdu QoX Qig Qfd Qk4 QbP QawE QG8 Qez.
Import QZX QeJ Qb3k QtL Qep Qb3j QQr QfG Qb36 QbKJ QiG QbKK QbKL QbKM QawA Qf6 Qjs QdW QkS Qdh Qq7 QZE Qhz Qoh QBD QDK Qag Qaf Qab Q2N QWL QawB QA6 Qb4I Qas Ql7 Qa3 Qatq Qh3 Qbh QfV Qaq Qae QJ QY Qad QaH Qaa Qac QQ QG QN QT QU QaP QFF Qp2 Qoy QI9 QH7 QKc Qfp Qdy Qfh QnQ Qb2v Qb4J.
Import Qw5 QaR QaI QaA QC7 Q21 Qcj QbF QDs Q5t Qb3 QdB QSn Qn0 QbKN Qb4K Qcp Qme Qo0 QbKO QbKP QL8 QjH Qj7 Q63 QbKQ Q2A Qb9 Qn1 QXo.
Import pan_commonProps.
Import Qca Qcq QeR Qan Qb1 Qar Qfd Qig QmQ Qib Qev Qcm QnF Qk4 QeS Qys Qkt QCw Ql5 QOk QbP Qjs QaD QgU Qm0 Qj7 QC7 QQr Ql7 QbF.
Import Qn0 Qb7C Qb7B Qay9 QeJ QBG Qfh Qef QC8 Q8G QtL Qez QkS Qep Qbs QHb Qd4.
Import QjH.
Import QbIf QbId QbKF Q7g Q1u QbIe QCc Qao SiteTracker QO0 QvB QaU Qa2 QqE Qly Qh0 Qbt Qb8P ProtectedGlobal Qbr Qam Qiw Q3G QcQ.
Import QbKa QWM Qb9 QR6.
Import QN QaY QaL Qlk Qa5 QjU QsU QMh Qaw Qpm Qay QaC QQi QaB QVB QVQ QaP Qf7 QsX Qzm QTj QtX QgO QF4 QaG Qak QY Qwa Qbm Qac QgM QcC QaH QgA QVa Qdq QUA QWf.
Import QarN QuP Qlh QYs Qaa QzZ QSu QSe QBD Q1K Qol Q6b QarS Qoh QarT Q6Y.
Import QatG Qasp QatH Qat3 QatI QatJ QatL QatK QatR QatW QatZ Qatc Qatj QA6 QeE Qag Qatk Qat7 QatC QsL QatB QkB QatX Qato Qatp QdI Qah QwL Qdh Qhz Qzn Qb5D QL8 QfG Qb3L QdW QbKE Qcj QbME QbKb Qd8 QgJ Qaz Qbb Qk2 QaA Qbd QcK Qa9 QaI QaQ Qbq QaW QbMF QqS Qd6 QRh QaR Qjn QGM QbQ Qas QbA Qdc Qa3 Qaq Qdy Qae Qad QZ Q18 QbEL QT QU QJ Qf6 QQ QG Qaf Qab Qb3 QRu QbMG QbIc Qbh.
Open Scope N_scope.
 
Theorem YgrO {F}(s t:state 64 F)bs tx msg fence first hp stop owns:Y7 s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp+24<=w2n stop ->w2n stop<=w2n Yz ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Y7 t bs tx msg fence first(Yj3 owns hp).
Proof.
intros RT Pre Ptr Stop Al Lo Hi BG TG Dom Byte Band.
pose proof RT as(h&old&fresh&warm&H&Ah&Hh&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
pose proof(YlQ _ h hp H Ptr)as E;subst h.
assert(Keep:forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a C;destruct(YWM s bs tx msg fence first hp owns old fresh warm RT Pre Ptr Gr a C)as(La&Ha);exact(Band a La Ha). }
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[exact Hi|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len[O|[-> ->]];[specialize(Bounds b len O);lia|split;[lia|split;[lia|lia]]]]].
pose proof(YkI s t hp stop _ _ Gr ltac:(lia)Dom Byte(fun r b len a I Seg Word=>Keep a(or_intror(or_intror(or_intror(ex_intro _ r(ex_intro _ b(ex_intro _ len(conj I(conj Seg Word))))))))))as G2.
split;[|exact(proj2 G2)].
intros r I;destruct(proj1 G2 r I)as(R&A);split;[exact R|].
intros b n c k[O|[-> ->]]Seg;[exact(A b n c k O Seg)|].
destruct(proj1 Gr r I)as((Src&_&Str&Cont) &_).
destruct(Ycw s hp _ _ _ _ Cont Src Str c k Seg)as(_&_&Ck).
right;exact Ck.
Qed.
End QbiS.
Module QbiT.
Import Qar.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qcq QZ QaD QgU Qd6 QQ Qab Qbs Qgl Qac QJ Qi5 QaI QN Qaq Qae Qad Qbh Qa9 Qbd Qbq QcK Qdc QaW Qa3 QaR Qb9 QaQ Qfh.
Import Base Classical.
Import panSem.
Import SourceSemantics Parameters.
Import QCc QIw Qdc Qas QbA Qa3 Qaq Qjn QU QaB Qad Qae QGM QY QQ QJ QQW Qcp QbQ QaU Qnm Q0h Qax QN QT.
Import extra.
Import panLang.
Import lemmas.
Import QN QT Qae Qad QQ Qah Qac QJ QQW Q2A Qoy Qcp Qas Qaq Qnq QaB Qhv QY QU QZ Qlx QiN QjS QeQ QcK Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgs Qai QfD QZ Qha Qg3.
Import words.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QG Qc6 QdQ QeK QcC Qem Qav QY QU Qaw Qak Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QGa Qcm Qbq QCB QbF Qb1 Qfh Qby Qo0 Qcp QCD Qa9 QaA QaI Qae QZ QaAl Qacq QjS QZW QAJ Qbh Qaq QhF Qap Qb9f Qb9 Qb5 QdE Qk3 QbJ5 QIw QiK.
Import asm.
Import QiF QFp Qmd Qi3 Qax QfE Qcn QaS QIj Qbr QbX.
Import list.
Import alist.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap.
Import QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac QkP QaA.
Import Qc0 Qbo QQ Qag ProtectedGlobal Qae Qad Qaa Qdv Qlv Qe5 QbD.
Import Qf5 Qat QaE Qak QeU QjV QaU Qkz QkM QdH Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf.
Import Qei Qki Qbn Qah Qka QkX QdZ QiX Qbe Qmo Qq3 PlacedSites.
Import Quq QrG QsH Qgk Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE.
Import Qfb Qot SiteEm Qs2 Qs7 Qtd Qux Qh7 Qhv.
Import Qsr Qtw Qm8 Qr0 Qtj QsF Qix Qkp QkV Qmz Qdu Qtk.
Import QoZ HandlerFam3 Qs3 CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3.
Import QqX QhK Qbb QhN Qtr Qau Qaw QbI QsN QcA Qbw SiteTracker.
Import Qti Qo5 QnY Qsp Qih Qrt Qio QrX Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QtB Qmg QaY QaB Qd0 QsA Ql3 Qy1 Qy9 Qoj QE6 QBS QbN QFC Qdx QcG QbL QG Qc4 Qco Qfl QH0 QEd QHw QHJ QxS Qdm QHR QIi Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qan QaT Qaj QaM Qcl Qa7 Qvu Qbj Qsa Quf QbG Qcd Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz QDw Qeu QEH Qai Qrh QjO QfZ Qdq QfC QEu Qmn QbE QDW Qfw Qfu QbC QgP QaI QgO QxK QwY QDB Qc1 QlI QHz QFn QHD Qrx Qay Qtq Qzk QDq Qii QEo QER QHe QbB QdU Qdr Qgd QcJ Qs0 Qpb QaO QcZ Qpx QkY Qgw QbY Qmy Qd5 Qcc QAL QwH QyC Qut QyG QEa Qno Qsc Qss QAY QEV QEb QE8 Qgp QEm Qcx Qv9.
Import QA2 QA5 QEW QGv Qkw QGQ LowCells QGU QGV QGw QGB QiZ.
Import Qby QFU QG4 QFL QiV QA9 QHv Qav Qdg QeG QH6 QH1 QG2 QG5 Qo9 QmT QAB QIh QIg Qc2 QeS Qbs Qb1 Qcm Qar Qaz QgK Qbm Qfc Qkh QaV QgG QG7 QE9 Qcy Qvj Qep Qhz Qb7 Qbi Qbv Qsh QrH QAR QCi Qtx Qqq QD1 QFd Qez QsO QsG Qd8 QdW Qdh Qig Qfd QAD Qeb QDk QiQ QuU QCn Qog Qbq Qaq QiS QaW Qbd QaQ Qa9 QCP Qwt QDa Qas QaH Qb3 QH4 Qgs QfD Qha Qg3 QaN Qck Qf3 Qbz Qda Qfy Qf2 QaX Qa4 QcU QeB QbQ Qd4 QdQ QeK QcC Qem Qdl Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw Qhk Qhq QhE QhA QhB Qgi Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex QfA Qff Qev Qf0 QaD QbA Qdc Qdy Qa3 QfV Qh3 Qf6 Qgr QcK Qkn QfX Qcs QdA Qgc Qgn Qj5 QgN QlU QdD Qu7 QbJ QH5 Qob QHA Qwr Qh2.
Import panProps.
Import finite_map alist.
Import QH3 QIF QIQ QIC QJI QKg QI5 QJT QCQ QJV QKh QJW QKr Qm2 QKz QuQ QJU QKf QKn Qmv QJG QJF QKe QiW Qjq Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QaC QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QaL QfT Qdf QnN QaG QpO Qqg Qa0 QdP QcX Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll QpR Qy4 Qpw QjL Qxe Qx6 QfR Qba QyB QxU Qy6 QzU QAE QIJ QIO Qx5 QIV QkU QIP QJn QKo Qj0 QiT QJY QKx Qkf Qb4 QdM QcP QgE Qfe Qc5 QcH QlW Qa8 Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qvt Qew Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QoJ QJo QIR Qqj QKt Qq6 QjC QfK Qyv Qua QpB QKW QpI.
Import Parameters SourceSemantics.
Import option.
Import QJZ Qun QJf Qci QIt QIb QHC QGP QAA QHY QtQ QoM Qbf QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK Qq6 Qa7 QjC QpI QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qdi QdO Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QfS QA3 Quo QDH QDY QDZ QD8 QDy QDz QK4 QrB Qxg QcO Qyl QxM Qxj QuX QGj QLd.
Import QKQ Qqp Qow QqO QlJ QKA LinRel QEp QBB QD2 QE7 LinDom.
Import QEZ QGJ QKu QLl QBu QxV QIv QoJ.
Import ZArith.
Import QxP QgC Qv4 QFq QFr QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QtW QAf QLh QLp QJ0 QLw QE5 QLA QvR QLq.
Import Qun QiF Qoj Qkb QcA SiteTracker Qd0 Qkw.
Import Qdi Qph Qs1 Qmk Qnl QdO Qae QaH QlC QeP Qeo Qef QY QdR QqF Qa2 Qax Qbt Qdu.
Import Classical.
Import QJ Qao QU QA1 Qad Qaw QaZ Qi6 QdI QbB Qj0 Qeq QtW Qd0 QcA QlJ.
Import Qcd QpB QfH QeA Qan QeU Qih QnV Qmg Qak QhK Qbe QES QLr Qbd QGZ QGc QAS QlP Qax Qbr QIS QN Qa6 Qbv QJ1 QB4 QFY QKJ QFs QBQ Qay QhF QuY QtF Qbb QzJ Quw.
Import Qvl QCy Qn6 FirstDirectRows QvR Qci QmI Qar QgH.
Import QNB QJa QNf SiteTracker QaC QHZ Qds QKw QKm QKU Qab QI4.
Import QEY Qac Qcm Qbs QaR Qb9 QMj QJS Qbm QfS Qi5 QFw QHl QEg QeH Qa7 Qag QBf QMO Qw5 QQ QaB QDo QNa QAu QHH QyJ QnQ QNo QGS QOu Qa9 QjS QGl QLu QFF QIf Qp2.
Import QMU QOo.
Import QO8 QLX QJ7 QIX QIm QNV QPr QH7 QOJ Qme QNb QgU QpA QOK QPs QIu QtH Qah QOY Ql5 Qo0 Qkt QaP QQf QPx QPg QPd Qt6 Qd4 QaQ QcC QaW Quo QQj QKR QsD QQy QCX QEX QDL QQE Qjq QzE QNH QOR QBg QxL QazQ QO9 Qas Qae Qd6 Qxm QzO Qsq QkZ QaD.
Import Qc0 Qaq QaI Qfh Ql7 Qbo Qbh Qbq QaH QbF QaA QY QZ QiK QeQ Qcp QiN Qb5 Qby Qap.
Import ffi.
Import QbI QcX Qdr Qkg Qzj Qca Qbc QcC Qax Qb0f Qb0i Qb0h Qb0w Q2B Qan QcA QdU Qc4 Qdx QcG QaM Qds Qcd QaN Qaw Q5h Qeu QaC Qv6 QnD Qa0 QbJ QbQ Qgh Qa4 Qdd Qc1 Qam QiB Qrj Qb1o QFE QiY Qamr Qjn Qay Qiv QcQ QarY QiK QbKH QazR QYR QbKI Qd6 QeQ QIw QzI QA7 QbA QZ Qcm Qbs QaW Qa9 QcK Qbq QaQ Qbd QwT Qb1 Qdu QoX Qig Qfd Qk4 QbP QawE QG8 Qez.
Import QZX QeJ Qb3k QtL Qep Qb3j QQr QfG Qb36 QbKJ QiG QbKK QbKL QbKM QawA Qf6 Qjs QdW QkS Qdh Qq7 QZE Qhz Qoh QBD QDK Qag Qaf Qab Q2N QWL QawB QA6 Qb4I Qas Ql7 Qa3 Qatq Qh3 Qbh QfV Qaq Qae QJ QY Qad QaH Qaa Qac QQ QG QN QT QU QaP QFF Qp2 Qoy QI9 QH7 QKc Qfp Qdy Qfh QnQ Qb2v Qb4J.
Import Qw5 QaR QaI QaA QC7 Q21 Qcj QbF QDs Q5t Qb3 QdB QSn Qn0 QbKN Qb4K Qcp Qme Qo0 QbKO QbKP QL8 QjH Qj7 Q63 QbKQ Q2A Qb9 Qn1 QXo.
Import pan_commonProps.
Import Qca Qcq QeR Qan Qb1 Qar Qfd Qig QmQ Qib Qev Qcm QnF Qk4 QeS Qys Qkt QCw Ql5 QOk QbP Qjs QaD QgU Qm0 Qj7 QC7 QQr Ql7 QbF.
Import Qn0 Qb7C Qb7B Qay9 QeJ QBG Qfh Qef QC8 Q8G QtL Qez QkS Qep Qbs QHb Qd4.
Import QjH.
Import QbIf QbId QbKF Q7g Q1u QbIe QCc Qao SiteTracker QO0 QvB QaU Qa2 QqE Qly Qh0 Qbt Qb8P ProtectedGlobal Qbr Qam Qiw Q3G QcQ.
Import QbKa QWM Qb9 QR6.
Import QN QaY QaL Qlk Qa5 QjU QsU QMh Qaw Qpm Qay QaC QQi QaB QVB QVQ QaP Qf7 QsX Qzm QTj QtX QgO QF4 QaG Qak QY Qwa Qbm Qac QgM QcC QaH QgA QVa Qdq QUA QWf.
Import QarN QuP Qlh QYs Qaa QzZ QSu QSe QBD Q1K Qol Q6b QarS Qoh QarT Q6Y.
Import QatG Qasp QatH Qat3 QatI QatJ QatL QatK QatR QatW QatZ Qatc Qatj QA6 QeE Qag Qatk Qat7 QatC QsL QatB QkB QatX Qato Qatp QdI Qah QwL Qdh Qhz Qzn Qb5D QL8 QfG Qb3L QdW QbKE Qcj QbME QbKb Qd8 QgJ Qaz Qbb Qk2 QaA Qbd QcK Qa9 QaI QaQ Qbq QaW QbMF QqS Qd6 QRh QaR Qjn QGM QbQ Qas QbA Qdc Qa3 Qaq Qdy Qae Qad QZ Q18 QbEL QT QU QJ Qf6 QQ QG Qaf Qab Qb3 QRu QbMG QbIc Qbh QbiS.
Open Scope N_scope.
 
Theorem YgrP {F}(s t:state 64 F)bs tx msg fence first hp stop owns(sz:N):24<=sz ->Y7 s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->Yo s hp ->Yo t stop ->aligned 3 stop ->w2n hp+sz<=w2n stop ->w2n stop<=w2n Yz ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Y7 t bs tx msg fence first(fun b n0=>owns b n0 \/(b=hp/\n0=sz)).
Proof.
intros L24 RT Pre Ptr Stop Al Lo Hi BG TG Dom Byte Band.
pose proof RT as(h&old&fresh&warm&H&Ah&Hh&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
pose proof(YlQ _ h hp H Ptr)as E;subst h.
assert(Keep:forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a C;destruct(YWM s bs tx msg fence first hp owns old fresh warm RT Pre Ptr Gr a C)as(La&Ha);exact(Band a La Ha). }
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[exact Hi|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len[O|[-> ->]];[specialize(Bounds b len O);lia|split;[lia|split;[lia|lia]]]]].
pose proof(YkI s t hp stop _ _ Gr ltac:(lia)Dom Byte(fun r b len a I Seg Word=>Keep a(or_intror(or_intror(or_intror(ex_intro _ r(ex_intro _ b(ex_intro _ len(conj I(conj Seg Word))))))))))as G2.
split;[|exact(proj2 G2)].
intros r I;destruct(proj1 G2 r I)as(R&A);split;[exact R|].
intros b n c k[O|[-> ->]]Seg;[exact(A b n c k O Seg)|].
destruct(proj1 Gr r I)as((Src&_&Str&Cont) &_).
destruct(Ycw s hp _ _ _ _ Cont Src Str c k Seg)as(_&_&Ck).
right;exact Ck.
Qed.
End QbiT.
Module QbiU.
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
Import QaA QIx Qb8V Qqz QY Q2P Qsq QZ Qmj Qd6 QiI QqS QbiT QaI QaR QN Qaq Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition YgrQ {F}(s t:state 64 F)bs tx msg fence first hp:Prop:=forall owns,Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first(fun b len=>owns b len \/(b=hp/\len=32)).
Lemma YgrR {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp top:let Tables:=fun u:state 64 F=>Yao u bs pl rows n bo arr tx log builder msg fence first in
Tables s ->Tables t ->Yo s hp ->Yo t top ->aligned 3 top ->w2n hp+32<=w2n top<=w2n Yz ->globals t=globals s|+ (strlit "heap_ptr",ValWord top) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YgrQ s t bs tx msg fence first hp/\Yfx s t tx msg/\YqX s t bs tx msg.
Proof.
intros Tables Ts Tt H P A Span Gl D B W.
split.
{ intros owns R.
pose proof(YqH s bs tx msg fence first owns(YS bs pl rows n bo arr tx log builder fence first)R Ts)as Both.
pose proof(YgrP s t bs tx msg fence first hp top _ 32 ltac:(lia)Both(or_intror(Yki bs pl rows n bo arr tx log builder fence first))H P A(proj1 Span)(proj2 Span)ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)D B W)as Extended.
refine(YdY _ _ _ _ _ _ _ _ _ Extended).
intros b len[I|I];[left;now left|now right]. }
split;[exact(YgOc s t bs pl rows n bo arr tx log builder msg fence first hp Ts Tt H D B W)|].
destruct Ts as(h&old&fresh&warm&Lay).
pose proof(Yc3 s hp h H(proj1 Lay))as E;subst h.
assert(K:forall a,Yh8 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a I;apply W.
- exact(YIi s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay a I).
- exact(Ytc s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay a I). }
intros Reads;split.
- refine(Yf3L s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay P ltac:(lia)D B Reads _).
intros a I;apply K;destruct I as[C|[C|[C|(r&b&len&R&_&Seg&Cell)]]];[now left|right;now left|right;right;now left|].
do 3 right;exists r,b,len;auto.
- intros i I;unfold Yj;apply K;right;right;left.
destruct Lay as(_&_&_&_&_&_&M&L&_).
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QbiU.
Module QbiV.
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
Import QIx Qbg1 QAo QbWa QbW5 Qb8V Q5v Q7h Qb6 Qqz QbQW QY Qsq QZ Qap QbA8 Qm5 Qbh QaI QN Qaq Qae Qbo Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma YZr {F}(en c x:state 64 F)child hp top:YH child ->YR3 en c child ->table_heap_frame c x hp top ->table_heap_frame en x hp top.
Proof.
intros Fr(G&D&B&Fee)[H T Al Span Bs Ts Dom Byte Words].
assert(Low:forall a,w2n a+8<=scratchStart ->memory c a=memory en a).
{ apply(Y8t en c child Fr);refine(conj G(conj D(conj B _))).
intros a A;apply Fee;intros i I;apply A;cbn in I|-*;tauto. }
constructor.
- unfold Yo in H;now rewrite G in H.
- exact T.
- exact Al.
- exact Span.
- now rewrite Bs,G.
- now rewrite Ts,G.
- now rewrite Dom,D.
- now rewrite Byte,B.
- intros a A;rewrite(Words a A);apply Low;change(w2n Yz)with scratchStart in Span;lia.
Qed.
Lemma YgrS {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp top:table_heap_frame s t hp top ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Yb8 s t bs tx msg fence first/\Yfx s t tx msg/\YqX s t bs tx msg.
Proof.
intros Frame(h&old&fresh&warm&L).
destruct Frame as[Ptr P Al Span Bs Ts D B W].
pose proof L as(H&_&Max&O1&O2&O3&O4&O5&_&_&_&_&_&Group&_).
pose proof(Yc3 s hp h Ptr H)as Eq;subst h.
split.
{ intros owns R;exact(Y6k s t bs tx msg fence first hp top owns owns(fun _ _ I=>or_introl I)R Ptr P Al Span Bs Ts D B W). }
split.
{ refine(YgOg s t tx msg hp top Ptr P(proj1 Span)D B _).
intros a I;apply W;exact(YgOf s tx msg hp Ptr ltac:(lia)ltac:(lia)a I). }
intros Reads;split.
- refine(Yf3L s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm L P(proj1 Span)D B Reads _).
intros a A;apply W;destruct A as[C|[C|[C|(r&b&len&I&_&Seg&C)]]];unfold YB in C;try lia.
destruct(proj1(proj1 Group r I))as(Base&_&Str&Rep).
destruct(Ycw s hp _ _ _ _ Rep Base Str b len Seg)as(_&_&End);lia.
- intros i I;unfold Yj;apply W;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma YgrT {F}(en c x:state 64 F)child top:YR3 en c child ->globals x=globals c|+ (strlit "heap_ptr",ValWord top) ->
(forall a,scratchStart<=w2n a ->memory x a=memory c a) ->Ygm6 en x child/\
(forall a,scratchStart<=w2n a ->Yg8b child a ->memory x a=memory en a).
Proof.
intros(G&_&_&Fee)Gl High.
assert(Keep:forall a,scratchStart<=w2n a ->Yg8b child a ->memory x a=memory en a).
{ intros a A I;rewrite(High a A);exact(Fee a I). }
split;[split|exact Keep].
- intros a A I;apply Keep;[exact A|intros i J;apply I;cbn in J|-*;tauto].
- intros k I;rewrite Gl,G;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma install_key(en x:state 64 HostMemory.HostMemory)child msg bs tx message key:YH child ->Yyi en child msg bs ->Yj en child 112=panSem.Word message ->Yfx en x tx msg ->Ygm6 en x child ->Yj x message 32=panSem.Word key ->YcL bs key.
Proof.
intros Fr(pm&addr&Ptr&Field&Sep&Loc)Msg(Root&_) (High&_)Cell.
rewrite Msg in Ptr;injection Ptr as<-.
enough(E:Yj x message 32=Yj en message 32)by(rewrite E,Field in Cell;injection Cell as<-;exact Sep).
destruct Loc as[->|A];[exact Root|].
unfold Yj;apply High;[pose proof(proj1 Fr);lia|exact(YLh _ _ Fr(or_intror A))].
Qed.
End QbiV.
Module QbiW.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q8Q QAo QY QT QU QwH QbQP Qap Qbg QaF Qpj QQ Qab QOx QJ Qyk Qah QN Qay.
Open Scope N_scope.
Local Abbreviation body:=(Yi guestFn_create_finish).
Import extra.
Local Opaque evaluate Yh.
Theorem YgrU {F}(s t:state 64 F)child message ret:mapped s ->YF s child ->Ya s(strlit "child")child ->Ya s(strlit "msg")message ->evaluate(body,s)=(Some(panSem.Return ret),t) ->exists n c last,reached body s YDR c/\Ya c(strlit "n")n/\w2n n<=65536/\
Yj s child 128=panSem.Word n/\Ya c(strlit "msg")message/\YF c child/\
YR3 s c child/\evaluate(YDR,c)=(Some(panSem.Return ret),last) /\
Yy last=Yy t.
Proof.
intros M A Kid Msg Run.
destruct(Yg8H s t child ret Kid Run)as(n&x&u&Length&Message&Size&Nx&Cx&Dx&Same&End&Site&Tail).
pose proof(path_mapped _ _ _ _ M Site)as Mx.
assert(Ps:YR3 s s child)by(repeat split;intros;reflexivity).
pose proof(ProofBatch0100.QAo.Move s child s x M Same Dx(Qbg.reached_byte_order _ _ _ _ Site)Ps)as Px.
unfold YcQv in Tail;cbn[Yi guestFn_create_finish panLang.body]in Tail.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Site Tail)as(vs&p&ls&rt&val&z&last&Args&Look&_&Words&At&Fees& ->).
lazymatch type of Fees with evaluate(_,?st)=_=>set(a:=st)in Fees,At end.
rewrite(proj1 Mx)in Look.
pose proof(YbSr(strlit "words_of")eq_refl _ _ _ _ Look(set_locals ls(dec_clock x))z _(proj1 Mx)Words)as Read.
pose proof(path_mapped _ _ _ _ M At)as Ma.
destruct(evaluate_invariants _ _ _ _ Words)as(D&_&B&_).
assert(Pa:YR3 s a child)by(exact(ProofBatch0100.QAo.Move s child x a Mx Read D B Px)).
assert(Aa:YF a child)by(unfold YF;change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord child));rewrite(f_equal snd Read:globals z=globals x),(f_equal snd Same:globals x=globals s);exact A).
assert(Na:Ya a(strlit "n")n)by(unfold a,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nx).
lazymatch type of Fees with evaluate(Seq ?q ?rest,_)=_=>destruct(Ydv q rest a _ _(Ymq q eq_refl)Fees)as(b&Reg&Fees')end.
lazymatch type of Fees' with evaluate(Seq ?q ?rest,_)=_=>destruct(Ydv q rest b _ _(Ymq q eq_refl)Fees')as(c&Bank&Install)end.
lazymatch type of Reg with evaluate(?q,_)=_=>pose proof(ProofBatch0100.QAo.fee_fields s child q eq_refl a None b Ma(conj Pa Aa)Reg I)as Pb end.
lazymatch type of Bank with evaluate(?q,_)=_=>pose proof(ProofBatch0100.QAo.fee_fields s child q eq_refl b None c(YQ _ _ _ _ Reg Ma)Pb Bank I)as Pc end.
assert(Visit:reached body s YDR c).
{ lazymatch type of Fees with evaluate(Seq ?q ?rest,_)=_=>pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest a b Reg))as Next end.
exact(reached_child _ _ _ _ _ _ Next(seq_right_run _ _ b c Bank)). }
assert(Nc:Ya c(strlit "n")n).
{ unfold Ya;lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(YlD(strlit "n")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(YlD(strlit "n")q eq_refl _ _ _ Reg Logic.I)end;exact Na. }
assert(McSlot:FLOOKUP(locals c)(strlit "msg")=FLOOKUP(locals s)(strlit "msg")).
{ lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(YlD(strlit "msg")q eq_refl _ _ _ Bank Logic.I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(YlD(strlit "msg")q eq_refl _ _ _ Reg Logic.I)end.
unfold a;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Message. }
exists n,c,last;refine(conj Visit(conj Nc(conj Size(conj Length(conj _(conj(proj2 Pc)(conj(proj1 Pc)(conj Install End)))))))).
unfold Ya;rewrite McSlot;exact Msg.
Qed.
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
Import QcX QY QT Qpm QU QdI QZ Qap QQ QOx Qkr Qaf QJ Qyk Qac Qbm QN Qae Qbo Qay Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import lemmas.
Import extra.
Local Definition deposit_copy_args:list(exp 64):=[Var Local(strlit "stored_code");Var Local(strlit "code");Var Local(strlit "n")].
Local Definition deposit_setcode_args:list(exp 64):=[panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)]);Var Local(strlit "stored_code");Var Local(strlit "n")].
Import alignment.
 
Definition YgrV {F}(s en:state 64 F):=exists msg key,Ya s(strlit "msg")msg/\Ya en(strlit "addr")key/\
Yj en msg 32=Word key.
Theorem YgrW {F}(s t:state 64 F)hp n ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "n")n ->w2n n<=65536 ->evaluate(YDR,s)=(Some(panSem.Return ret),t) ->exists en fin value,reached YDR s(Yi guestFn_set_code)en/\
Ya en(strlit "code")hp/\Ya en(strlit "code_len")n/\
w2n hp+w2n n<=w2n Yz/\
table_heap_frame s en hp(Yab hp(n+n2w 8)%w) /\
globals en=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n+n2w 8)%w)) /\
evaluate(Yi guestFn_set_code,en)=(Some(panSem.Return value),fin) /\
Qac.Yl t=Qac.Yl fin/\YgrV s en/\
(forall addr,w2n Yz<=w2n addr ->memory en addr=memory s addr).
Proof.
intros M Hp Fit Narg Small Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&val&z&last&Args&Look&AlAt&Al&At&Tail& ->).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "n");Const(n2w 8)]]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Narg in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "alloc")=Some([(strlit "n",One)],(Yi guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?st)=_=>destruct(YdU st z(n+n2w 8)%w val(proj1 M)ltac:(unfold Ya;cbn;rewrite ?(proj1 WORD_ADD_0);reflexivity)Al)as(p&Ptr&Grow&Limit& -> &Mem&G)end.
change(Yo s p)in Ptr;unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(Range:w2n hp+w2n n<=w2n Yz).
{ specialize(Grow Fit);rewrite Yq in Grow by(change(dimword 64)with 18446744073709551616;lia);lia. }
lazymatch type of Tail with evaluate(_,?st)=_=>set(c:=st)in Tail,At end.
change(evaluate(Seq(Call(Some(None,None))(strlit "memcpy")deposit_copy_args)(Seq(Call(Some(None,None))(strlit "set_code")deposit_setcode_args)(panLang.Return(Const(n2w 0)))),c)=(Some(panSem.Return ret),last))in Tail.
lazymatch type of Tail with evaluate(Seq ?q _,_)=_=>destruct(Ydv q _ _ _ _(Ymq q eq_refl)Tail)as(u&Copy&Next)end.
lazymatch type of Next with evaluate(Seq ?q _,_)=_=>destruct(Ydv q _ _ _ _(Ymq q eq_refl)Next)as(v&SetCall&End)end.
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Copy))as SetSeq.
pose proof(reached_child _ _ _ _ _ _ SetSeq(seq_left_run _ _ _))as CallAt.
destruct(Yc5 c u None _ _ Copy)as(bd&lc&sc&rv&copied& (vs&A&L&_) &Eval&Frame&Names).
assert(CodeAt:code c=Yh)by exact(YP _ _(proj1 M)_ _ At).
assert(Dst:Ya c(strlit "stored_code")hp)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:Ya c(strlit "n")n)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Narg).
cbn[deposit_copy_args extra.OPT_MMAP eval]in A;rewrite Dst,Nc in A;destruct(FLOOKUP(locals c)(strlit "code"))as[src|]in A;[injection A as<-|discriminate A].
assert(Fc:FLOOKUP Yh(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yi guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite CodeAt,Fc in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Eval with evaluate(_,?st)=_=>pose proof(YXF st copied hp(w2n n)rv eq_refl ltac:(rewrite n2w_w2n;reflexivity)ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt Yz);lia)Eval)as Outside end.
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz&_&Bz&_).
pose proof(evaluate_invariants _ _ _ _ Copy)as(Du&_&Bu&_).
destruct(Yc5 u v None _ _ SetCall)as(bd&env&sh&value&fin&Ent&Body&Last&_).
pose proof(reached_child _ _ _ _ _ _ CallAt(called_run _ _ _ _ _ _ _ Ent))as Visit.
destruct Ent as(vs&A&L&Tick).
change(locals u=locals c)in Names;unfold deposit_setcode_args in A;cbn[extra.OPT_MMAP]in A.
destruct(eval u(panLang.Load One(Op asm.Add[Var Local(strlit "msg");Const(n2w 32)])))as[addr|]eqn:Read in A;[|discriminate A].
destruct(Yg4 u _ _ Read)as(key& ->).
destruct(YIK u(strlit "msg")32 key Read)as(msg&Message&Cell).
cbn[eval]in A;rewrite Names,Dst,Nc in A;injection A as<-.
assert(Fs:FLOOKUP Yh(strlit "set_code")=Some([(strlit "addr",One);(strlit "code",One);(strlit "code_len",One)],(Yi guestFn_set_code,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(YP _ _(proj1 M)_ _ CallAt),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
assert(Gu:globals u=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n+n2w 8)%w))).
{ assert(Eq:globals u=globals copied)by exact(f_equal(@globals _ _)Frame);rewrite Eq.
lazymatch type of Eval with evaluate(_,?st)=_=>rewrite(YNT st copied _ CodeAt Eval)end;exact G. }
assert(OutsideCopy:forall cell,w2n cell+8<=w2n hp \/scratchStart<=w2n cell ->memory u cell=memory s cell).
{ intros cell Bound;assert(Eq:memory u cell=memory copied cell)by exact(f_equal(fun x:state 64 F=>memory x cell)Frame);rewrite Eq.
transitivity(memory c cell);[apply Outside;destruct Bound;[left;lia|right;change(w2n Yz)with scratchStart in Range;lia]|exact(f_equal(fun m=>m cell)Mem)]. }
assert(Heap:table_heap_frame s u hp(Yab hp(n+n2w 8)%w)).
{ constructor.
- exact Hp.
- unfold Yo;rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- unfold Yab;apply aligned_align.
- specialize(Grow Fit);lia.
- rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- rewrite Gu,FLOOKUP_UPDATE;reflexivity.
- transitivity(memaddrs c);[exact Du|exact Dz].
- transitivity(be c);[exact Bu|exact Bz].
- intros;apply OutsideCopy;auto. }
pose proof(Ypj _ _ _ End)as ->.
eexists;exists fin,value;refine(conj Visit(conj eq_refl(conj eq_refl(conj Range(conj _(conj Gu(conj Body(conj Last(conj _ _))))))))).
- eapply(Yd4w s u);[reflexivity|exact Heap].
- exists msg,key;split;[|split;[reflexivity|]].
+unfold Ya in Message|-*;rewrite Names in Message;unfold c in Message;cbn[set_var set_locals locals]in Message;rewrite FLOOKUP_UPDATE in Message;exact Message.
+exact Cell.
- intros addr0 High;apply OutsideCopy;right;exact High.
Qed.
End QbiX.
Module QbiY.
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
Import QAo QbiW Qbg3 QbiX QY QT QU Qcv Qbg QaF QQ Qab QJ Qac Qah Qaa QN Qae Qbo Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Theorem YgrX {F}(s en mid:state 64 F)child message hp:mapped en ->YF en child ->Yo en hp ->w2n hp<=w2n Yz ->returned_deposit s en mid child message ->exists c x y rv n key,reached finish_body s(Yi guestFn_set_code)x/\
mapped c/\mapped x/\YR3 en c child/\
Yj en child 128=panSem.Word n/\w2n n<=65536/\
Ya x(strlit "code")hp/\Ya x(strlit "code_len")n/\Ya x(strlit "addr")key/\
Yj x message 32=panSem.Word key/\
w2n hp+w2n n<=w2n Yz/\
table_heap_frame c x hp(Yab hp(n+n2w 8)%w) /\
globals x=globals c|+ (strlit "heap_ptr",ValWord(Yab hp(n+n2w 8)%w)) /\
(forall a,scratchStart<=w2n a ->memory x a=memory c a) /\
evaluate(Yi guestFn_set_code,x)=(Some(panSem.Return rv),y) /\
Yy mid=Yy y/\memaddrs mid=memaddrs y/\be mid=be y.
Proof.
intros M A H Cap(_&d&done&ret&At&Ch&Ms&Pre&Run&End).
assert(Md:mapped d)by(change(mapped(Yl d));rewrite Pre;exact M).
assert(Ad:YF d child)by(change(YF(Yl d)child);rewrite Pre;exact A).
destruct(YgrU d done child message ret Md Ad Ch Ms Run)as(n&c&last&Visit&Narg&Small&Size&Msg&Active&Fee&Install&Back).
pose proof(path_mapped _ _ _ _ Md Visit)as Mc.
assert(C:YR3 en c child)by(change(YR3(Yl d)c child)in Fee;rewrite Pre in Fee;exact Fee).
assert(Hc:Yo c hp)by(unfold Yo;rewrite(proj1 C);exact H).
destruct(YgrW c last hp n ret Mc Hc Cap Narg Small Install)as(x&y&rv&Site&Code&Len&Limit&Heap&Globals&Body&Close& (m&key&LocalMsg&Addr&Cell) &High).
unfold Ya in Msg,LocalMsg;rewrite Msg in LocalMsg;injection LocalMsg as<-.
pose proof(Yn _ _ _ _ _ _ Visit Site)as Enter.
exists c,x,y,rv,n,key.
refine(conj(Yn _ _ _ _ _ _ At Enter)(conj Mc(conj(path_mapped _ _ _ _ Md Enter)
(conj C(conj _(conj Small(conj Code(conj Len(conj Addr(conj Cell(conj Limit(conj Heap(conj Globals(conj High(conj Body _))))))))))))))).
- change(Yj(Yl d)child 128=panSem.Word n)in Size;rewrite Pre in Size;exact Size.
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(evaluate_invariants _ _ _ _ Install)as(Di&_&Bi&_).
rewrite(f_equal(@Yy _)End:Yy mid=Yy done),<-Back,
(f_equal(@Yy _)Close:Yy last=Yy y).
split;[reflexivity|split].
+rewrite(f_equal(@memaddrs _ _)End:memaddrs mid=memaddrs done),D,
<-(f_equal(@memaddrs _ _)Close:memaddrs last=memaddrs y),Di,(proj2 Mc),(proj2 Md);reflexivity.
+rewrite(f_equal(@be _ _)End:be mid=be done),B,
<-(f_equal(@be _ _)Close:be last=be y),Bi,(reached_byte_order _ _ _ _ Visit);reflexivity.
Qed.
End QbiY.
Module QbiZ.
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
Import QIx Qbg3 QbiV Qp6 Qwc QbTl Q5v Qb6 Qqz QbiY Qar QY QT QU Qcv Qb4H QZ Qap QaF QaD QQ QJ Qah QaR QN Qae Qbo Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section Install.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yg8 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.
Lemma YgrY(en x:state 64 F)hp top:mapped en ->G en ->Live en ->table_heap_frame en x hp top ->globals x=globals en|+ (strlit "heap_ptr",ValWord top) ->G x/\Live x.
Proof.
intros M Ge Le Heap Gl;split.
- destruct Heap as[H T Al Span Bs Ts D B W].
refine(YgJm head en x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top
M Ge PL Before ltac:(lia)Output Array Floor H T Al Span Bs Ts _ _ D B(fun a _=>W a)).
+rewrite Gl,FLOOKUP_UPDATE;reflexivity.
+intros[];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- refine(YetO en x hp top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)Le Heap _ _ _ Before After);rewrite Gl,FLOOKUP_UPDATE;reflexivity.
Qed.
End Install.
End QbiZ.
Module Qbia.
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
Import QIx QbiU QbiV Qp6 Qwc Qb6 Qqz QbiZ Qar Qsq QaD QQ Qac QiI QaR QN Qbo Qbfe.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section Effects.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yg8 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.
Definition YQf(s t:state 64 F):Prop:=G t/\Live t/\Ygka s t/\Yb8 s t bs tx msg fence first/\
Yfx s t tx msg/\YqX s t bs tx msg.
Lemma YgrZ(s t:state 64 F):Yl t=Yl s ->G s ->Live s ->YQf s t.
Proof.
intros E Gs Ls.
exact(conj(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s t E Gs)
(conj(YxU bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s t E Ls)
(conj(YLs s t(YmE s t E))(conj(Ya4 s t _ _ _ _ _ E)
(conj(Ygw s t _ _ E)(YyV s t _ _ _ E)))))).
Qed.
Lemma Ygra(s x y:state 64 F):YQf s x ->YQf x y ->YQf s y.
Proof.
intros(_&_&H&P&C&R)(Gy&Ly&H' &P' &C' &R').
exact(conj Gy(conj Ly(conj(Ygkb s x y H H')
(conj(YeO s x y _ _ _ _ _ P P')
(conj(YgG s x y _ _ C C')(YzP s x y _ _ _ R R')))))).
Qed.
Lemma Ygrb(s t:state 64 F)hp top:mapped s ->G s ->Live s ->table_heap_frame s t hp top ->
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->YQf s t.
Proof.
intros M Gs Ls Heap Keys High.
assert(Gl:globals t=globals s|+(strlit "heap_ptr",ValWord top)).
{ apply fmap_eq_flookup;intro k;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|N].
- subst k;exact(table_heap_after _ _ _ _ Heap).
- apply Keys;congruence. }
destruct(YgrY head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor s t hp top M Gs Ls Heap Gl)as(Gt&Lt).
destruct(YgrS s t bs pl rows n bo arr tx log builder msg fence first hp top Heap(Yqh s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs))))as(P&C&R).
refine(conj Gt(conj Lt(conj _(conj P(conj C R))))).
apply YLs.
destruct Heap as[H T Al Span _ _ D _ _].
split;[exact High|split].
- intros k I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- split;[exact D|intros low(p&Ptr&Bound)].
exists top;split;[exact T|rewrite(Yc3 s hp p H Ptr)in Bound;lia].
Qed.
Definition Ygrc(s t:state 64 F)hash:Prop:=YQf s t/\YgrQ s t bs tx msg fence first hash.
Lemma Ygrd(s x y:state 64 F)hash:Ygrc s x hash ->YQf x y ->Ygrc s y hash.
Proof.
intros(E&Hash)Fxy;split;[exact(Ygra s x y E Fxy)|].
destruct Fxy as(_&_&_&P&_);intros owns R;exact(P _(Hash owns R)).
Qed.
Lemma Ygre(s t:state 64 F)hash:G t ->Live t ->Yka s t ->YgrQ s t bs tx msg fence first hash ->Yfx s t tx msg ->YqX s t bs tx msg ->Ygrc s t hash.
Proof.
intros Gt Lt H P C R;split;[|exact P].
refine(conj Gt(conj Lt(conj(YLs s t H)(conj _(conj C R))))).
intros owns T;exact(YdY t bs tx msg fence first _ owns(fun b len I=>or_introl I)(P owns T)).
Qed.
End Effects.
End Qbia.
Module Qbib.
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
Import Qp6 Qwc Qbia Qar QY QT QFQ QFt QU QaD QQ Qab QJ Qac Qah QbLo QN Qae Qbff.
Open Scope N_scope.
Local Abbreviation commit:= (Yi guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation jset:= (Yi guestFn_jset).
Local Lemma lookups:FLOOKUP Yh(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\
FLOOKUP Yh(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yh guestAst.
Section Effects.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yg8 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.
Let Step:=YQf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Lemma Ygrf(x y:state 64 F):mapped x ->G x ->Live x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Step x y.
Proof.
intros M Gx Lx Data D B.
destruct(proj1(proj1 Gx))as(hp&_&_&_&H&A&Cap&_).
assert(Gl:globals y=globals x)by exact(f_equal snd Data).
assert(Mem:memory y=memory x)by exact(f_equal fst Data).
refine(Ygrb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor x y hp hp M Gx Lx _ _ _).
- constructor;[exact H|unfold Yo;now rewrite Gl|exact A|lia|now rewrite Gl|now rewrite Gl|exact D|exact B|intros;now rewrite Mem].
- intros;now rewrite Gl.
- intros;now rewrite Mem.
Qed.
Theorem commit_rule(s t:state 64 F)key ret:mapped s ->G s ->Live s ->Ya s(strlit "addr")key ->evaluate(commit,s)=(Some(panSem.Return ret),t) ->
(forall x y v tab value,reached commit s jset x ->mapped x ->Step s x ->Yj x tx 16=Word tab ->Ya x(strlit "t")tab ->Ya x(strlit "key")key ->Ya x(strlit "value")value ->evaluate(jset,x)=(Some(panSem.Return v),y) ->Step x y/\YEF x y bs tx msg fence first) ->
(forall x y v,reached commit s clear_storage x ->mapped x ->Step s x ->evaluate(clear_storage,x)=(Some(panSem.Return v),y) ->Step x y/\YEF x y bs tx msg fence first) ->Step s t/\YEF s t bs tx msg fence first.
Proof.
intros M Gs Ls Addr Run Journal Destroy.
set(P:=fun x:state 64 F=>forall y:state 64 F,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Step s y/\YEF s y bs tx msg fence first).
assert(Lift:forall x,mapped x ->Step s x ->YEF s x bs tx msg fence first ->P x).
{ intros x Mx Sx Wx y E D B;pose proof Sx as(Gx&Lx&_).
split;[|intros owns Rt b len O L a C;rewrite(f_equal fst E:memory y=memory x);exact(Wx owns Rt b len O L a C)].
exact(Ygra head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s x y Sx(Ygrf x y Mx Gx Lx E D B)). }
assert(Pt:P t).
{ refine(Y0o s t ret P(proj1 M)_ _ Run _).
- intros x y E D B Px z E' D' B';exact(Px z(eq_trans E' E)(eq_trans D' D)(eq_trans B' B)).
- intros f vs p ls rt Check Lookup x y v Site Eval Inv.
pose proof(path_mapped _ _ _ _ M Site)as Mx.
pose proof(Inv x eq_refl eq_refl eq_refl)as(Sx&Wx).
assert(Next:Step x y/\YEF x y bs tx msg fence first ->P(Yl y)).
{ intros(Sy&Wy).
pose proof(Ygra head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s x y Sx Sy)as St.
exact(Lift y(YQ _ _ _ _ Eval Mx)St(Ygkd s x y bs tx msg fence first(proj1(proj2(proj2(proj2 Sx))))Wx Wy)). }
apply Next.
change((bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage"))=true)in Check.
apply orb_true_iff in Check as[W|W];apply bool_decide_spec in W;subst f;unfold lookup_code in Lookup.
+rewrite(proj1 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
pose proof Sx as(Gx&_);destruct(proj1(proj1 Gx))as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
destruct(YyK s x tx(proj1 M)Site Ts)as(tab&k&value&_&Slot&T&_&V).
exact(Journal x y v tab value Site Mx Sx Slot T(Yx8 s x key(proj1 M)Addr Site)V Eval).
+rewrite(proj2 lookups)in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
exact(Destroy x y v Site Mx Sx Eval).
- intros y E D B;split;[|intros owns Rt b len O L a C;now rewrite(f_equal fst E:memory y=memory s)];exact(Ygrf s y M Gs Ls E D B). }
exact(Pt t eq_refl eq_refl eq_refl).
Qed.
End Effects.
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
Import lemmas.
Import Qb3 QXe QY QZ Qb9 QaxY QaR Qaq Qas QaQ Qae Qcp.
Open Scope N_scope.
Import alignment.
Lemma Ygrg(k hp:word 64):w2n k+32<=w2n hp ->(forall a,Ycz k 32 a ->YB k 32 a) ->aligned 3 k.
Proof.
intros End Q;apply aligned_iff;change(w2n k mod 8=0).
assert(Fit:w2n k+32<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(YnA k 32 0 Fit ltac:(lia))as Eq.
assert(Lo:w2n k<=(w2n k+0)/8*8).
{ rewrite<-Eq;apply(proj1(Q _ ltac:(exists 0;split;[lia|reflexivity]))). }
lia.
Qed.
Lemma Ygrh {F}(s:state 64 F)bs tx msg fence first owns tab hp r(k:word 64):Y7 s bs tx msg fence first owns ->owns k 32 ->
(forall a,Ycz k 32 a ->YB k 32 a) ->Yj s tx 48=Word tab ->Yo s hp ->Yx r=tab ->YaP s hp r ->undo_key s tab k.
Proof.
intros(h&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&_&Tx&_&Gr&_&Bounds)Buf Q Slot H E Tr.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(YDQ _ _ _ 5%nat(Build_record_table 48 32 32 8)Tx eq_refl)as(q&AtQ& (_&Val) &Width&_).
change(Yj s tx 48=Word(Yx q))in Val;rewrite Slot in Val;injection Val as A.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
assert(Eq:r=q)by(eapply(Ya8 s hp hp);[exact(proj1 Tr)|exact(proj1(proj1 Gr q Iq))|congruence]).
subst q;change(Yau r=32)in Width.
exists hp,r;refine(conj H(conj E(conj Tr _))).
pose proof(proj2(proj2(Bounds _ _ Buf)))as End.
pose proof(Ygrg k hp End Q)as Al.
assert(Adr:w2n(k+n2w 32)%w=w2n k+32)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
exists(k+n2w 32)%w;split;[exact Al|split].
- apply aligned_iff in Al;apply aligned_iff;change(w2n k mod 8=0)in Al.
change(w2n(k+n2w 32)%w mod 8=0);rewrite Adr,N.add_mod by discriminate;rewrite Al;reflexivity.
- split;[lia|split;[lia|]].
intros b len Seg;rewrite Adr;exact(proj2(proj1 Gr r Iq)k 32 b len Buf Seg).
Qed.
End Qbic.
Module Qbid.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qb3 QbiU Qbic Qp6 Qwc QXe Qar QY QT QU Qr8 QaD QQ QbMw QJ QWp QaxY QaR QN Qaq Qas QG QaQ Qae Qcp.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem Ygri {F}(start head origin s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value ret:let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
mapped start ->Live origin ->G s ->Live s ->YgrQ origin s bs tx msg fence first key ->
(forall a,Ycz key 32 a ->YB key 32 a) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yj s tx 48=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->reached QG.entry_call start(Yi guestFn_jset)s ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->Live t.
Proof.
intros G Live Ms(_& (_&_&_&_&_&_&Orig&_) &_) (_& (_&Fields) &_)
(prior& (rn&L&N&Cap&D&Tg&R&O&E&Cv) &Pf)Hash Q Before After Slot T K V At Run.
set(builder:=BuilderKeyBuffer buf).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(owns:=fun b len=>base b len \/(b=key/\len=32)).
assert(Rs:Y7 s bs tx msg fence first owns)by exact(Hash base Orig).
pose proof R as(top&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&_&Tx&_&_&_&Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low&_).
destruct(YDQ _ _ _ 5%nat(Build_record_table 48 32 32 8)Tx eq_refl)as(q&_& (Dom&_) &_).
pose proof(Fields(Build_record_table 48 32 32 8)tab ltac:(cbn;auto 10)Slot)as Gap.
assert(Rows:Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L).
{ exists prior;split;[exists rn;exact(conj N(conj Cap(conj D(conj Tg(conj R(conj O(conj E Cv)))))))|exact Pf]. }
pose proof(Yfy7 start s t 48 tab key value ret bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L
Ms ltac:(lia)ltac:(lia)Before After At Run T K V ltac:(cbn;tauto) (conj Dom Slot)Rows ltac:(lia))as Step.
assert(Query:forall hp r,Yo s hp ->Yx r=tab ->YaP s hp r ->YIZ hp r key).
{ intros hp r H A Tr.
pose proof(Ygrh s bs tx msg fence first owns tab hp r key Rs(or_intror(conj eq_refl eq_refl))Q Slot H A Tr)as K0.
pose proof(proj2(Yf2q s tab key hp r(Yf2r s tab key K0)H A(proj1 Tr)))as Resident.
exact Resident. }
destruct(Step ltac:(intros hp r H A Tr;rewrite<-A;exact(Query hp r H A Tr)))as((next& (c&Post) &Bound) &_).
exists next;split;[exists c,L;exact Post|exact Bound].
Qed.
End Qbid.
Module Qbie.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QY QLX Qsq QZ QaD QgU QkZ QQ Qb2y QiN QajH QaR QN Qaq Qas Qae QeQ Qcp Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma Ygrj {F}(s en:state 64 F)bs tx log msg fence first hp top nj rn tab owns off:List.In off[16;48;64] ->mapped s ->Y7 s bs tx msg fence first owns ->Yo s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->owns log YJ ->Yt2 s tx log ->FLOOKUP(globals s)journal_key=Some(ValWord rn) ->Yj s tx off=Word tab ->globals en=(globals s|+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord nj) ->memaddrs en=memaddrs s ->be en=be s ->YQ4 s en hp top log ->Y7 en bs tx msg fence first owns/\Yo en top/\Yj en tx off=Word tab/\exists r,Yx r=tab/\YaP en top r.
Proof.
intros Field M P H Al Span Before After Own O N Slot Ge De Be Jf.
pose proof P as(h&_&_&_&Ptr&_&_&_&TxEnd&FM&MF&FH&_).
pose proof(Yc3 s hp h H Ptr)as Eq;subst h.
assert(Hen:Yo en top).
{ unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- refine(YVB s en bs tx msg fence first hp top owns log P H Hen Al Span Before After Own _ _ De Be(fun a Bound=>Jf a(or_introl Bound)));apply Keys;discriminate.
- split;[exact Hen|split].
+assert(off<=64)by(cbn in Field;intuition lia).
unfold Yj;rewrite Jf;[exact Slot|left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
+destruct(O hp rn H N off Field)as(r&Sr&Tr&Far&_).
rewrite Slot in Sr;injection Sr as A;exists r;split;[symmetry;exact A|].
apply(YXg en hp top r);[|exact(proj1 Span)].
apply(Yeq s en hp r Tr De Be).
intros b len a Seg C.
pose proof(YiS s hp r b len Tr Seg).
pose proof(Far log YJ b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold YB,YV in*;lia.
Qed.
End Qbie.
Module Qbif.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA Qb3 QIx QbiU Qbic Qbab QbUG Qp6 Qbie Qwc Qb6 Qqz Qbac Qb8U QXe Qar QY QT Q2P QU QaD QQ Qab QJ QiI Qi5 QaR QN Qaq QG QaQ.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem Ygrk {F}(start head origin s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value ret:let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
mapped start ->Live origin ->G s ->Live s ->YgrQ origin s bs tx msg fence first key ->
(forall a,Ycz key 32 a ->YB key 32 a) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->Yj s tx 48=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->reached QG.entry_call start(Yi guestFn_jset)s ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->G t/\Yb8 s t bs tx msg fence first/\Yfx s t tx msg.
Proof.
intros G Live Ms(_& (_&_&_&_&_&_&Orig&_) &_)Gs(prior& (rn&L&N&_&D&_&R&O&_) &_)Hash Q PL Before After Bo Arr Floor Slot T K V At Run.
set(builder:=BuilderKeyBuffer buf).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(owns:=fun b len=>base b len \/(b=key/\len=32)).
assert(Rs:Y7 s bs tx msg fence first owns)by exact(Hash base Orig).
assert(Own:owns log YJ)by(left;left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
assert(Fit:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YDE QG.entry_call start s t hp log tab key value ret M H Lim Fit J Cap T K V At Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
pose proof(path_mapped _ _ _ _ Ms AtE)as Me.
destruct(Ygrj s en bs tx log msg fence first hp next _ rn tab owns 48 ltac:(cbn;tauto)M Rs H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
pose proof(Ygrh en bs tx msg fence first owns tab next r key Pen(or_intror(conj eq_refl eq_refl))Q Se Hen A Tr)as Undo.
pose proof(YgKV head s en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp next _
M Gs H Aln Span PL Before After Bo Arr Floor Ge De Be Jf)as Gen.
pose proof(Yf3F head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(Build_record_table 48 32 32 8)tab key value rv Me Gen ltac:(cbn;auto 10)ltac:(cbn;intuition discriminate)Se Undo Te Ke Ve Ev)as Gfin.
split;[exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Ft Gfin)|].
assert(Post:forall extra,Y7 s bs tx msg fence first extra ->Y7 fin bs tx msg fence first extra).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(YqH s bs tx msg fence first extra base Rt R)as Both.
destruct(Ygrj s en bs tx log msg fence first hp next _ rn tab both 48 ltac:(cbn;tauto)M Both H Aln Span Before After ltac:(right;left;left;right;right;right;left;right;split;reflexivity)O N Slot Ge De Be Jf)as(P&_).
destruct(Yf2t en fin bs tx msg fence first(Build_record_table 48 32 32 8)tab key value rv both
ltac:(right;left;left;left;auto)ltac:(right;left;right;auto)ltac:(right;right;auto)Me P ltac:(cbn;auto 10)Undo Se Te Ke Ve Ev)as(Fin&_).
exact(YdY fin bs tx msg fence first both extra(fun b len I=>or_introl I)Fin). }
split.
- intros extra Rt;exact(YWa fin t bs tx msg fence first extra Ft(Post extra Rt)).
- pose proof(YdY en bs tx msg fence first owns base(fun b len I=>or_introl I)Pen)as Re.
refine(YgG s en t tx msg(YgXN s en bs pl rows n bo arr tx log builder msg fence first hp next R Re H After De Be Jf)_).
refine(YgG en fin t tx msg _(Ygw fin t tx msg Ft)).
refine(YgXM en fin bs pl rows n bo arr tx log builder msg fence first(Build_record_table 48 32 32 8)tab rv Re(Post base R)ltac:(cbn;auto 10)ltac:(intros spec[->| ->];cbn;lia)Se Me Te _).
left;exists key,value;auto.
Qed.
End Qbif.
Module Qbig.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbP Qcs Qag Qan QdA QfX QQ Qab Qac Qao QJ Qbm QN Qqq QG Qae Qbo QAc Qad.
Open Scope N_scope.
Local Definition empty_account_family(f:mlstring):=existsb(fun g=>bool_decide(f=strlit g))["acct_empty";"acct_new";"alloc";"trap_with"].
Import Qb21.
Example empty_catalog_globals_keys5:forallb(fun k=>forallb(Qag.entry_ok k empty_account_family)(functions guestAst) &&keeps_key k empty_account_family Ygj)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true]=true.
Proof. vm_compute;reflexivity. Qed.
 
Theorem Ygrl {F}(start s t:state 64 F)hp:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ygj s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->w2n YG<=w2n hp ->evaluate(Ygj,s)=(None,t) ->exists top,table_heap_frame s t hp top/\
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
Proof.
intros M B At Ptr A Limit Front Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Range:Ygg s).
{ exists hp;split;[exact Ptr|unfold YtC;change(w2n hp<=scratchStart)in Limit;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Limit A)]]. }
destruct(Ywf QG.entry_call start 0(proj1 M)B(Yvw start M B)
(Ygj,s)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(next&P&_&_&Align).
destruct(Yc5 s t(Some(strlit "a"))(strlit "acct_empty")_ Run)as(pc&ls&rt&rv&z& (vs&Args&Look&Nz) &Body&Frame&L).
rewrite(proj1 Ms)in Look.
destruct(YbVk(w2n hp)(strlit "acct_empty")eq_refl vs pc ls rt Look(dec_clock s)z _ Ms
ltac:(exists hp;split;[exact Ptr|lia])Body)as(other&Q&Size&Upper).
assert(Q':Yo t other)by(change(Yo(Yl t)other);rewrite Frame;exact Q).
unfold Yo in Q',P;rewrite Q' in P;injection P as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
assert(Names:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false;Yag true] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof empty_catalog_globals_keys5 as Keys;rewrite List.forallb_forall in Keys;specialize(Keys k In).
apply Bool.andb_true_iff in Keys as(C&Key).
exact(Yar _ _ C(Ygj,s)(proj1 Ms)Key _ _ Run). }
exists other;split;[|exact Names].
constructor;try assumption;try lia.
- apply Names;left;reflexivity.
- apply Names;right;left;reflexivity.
- intros a End;apply(YcaX s t hp Ms Ptr Limit Run);lia.
Qed.
End Qbig.
Module Qbih.
Import Qcz QdD.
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
Import Qjh QbI QaB QbMh Qwc QbTl Qqz Qcy QT QU Qbig Qav Qan QlU QOL QQ QbS Qs4 Qn5 Qc5 Q5I Qab Qai QbJ QJ Qac Qfc QgG Qaa QN Qqq QG QdX QbVB Qxq Qr8 QaD Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yqz Ygj panLang.Skip).
Theorem Ygrm input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->account_key_phase true s tx key ->YeW s bs key ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G main Map Sys Path U P Tables PL B L O BA Low Sponge Order OriginHead Phase Block Addr Run Time.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
pose(Same:=Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(Optional:forall en last v,reached(Yi guestFn_get_account)s(Yi guestFn_get_account_optional)en ->Yl en=Yl s ->
(forall m,Ya s(strlit "addr")m ->Ya en(strlit "addr")m) ->G en ->evaluate(Yi guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last).
{ intros en last v At E Ad GE Get.
refine(Yfxi bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head(Yi guestFn_get_account)s Ms _ en last key v At GE(account_key_phase_frame true s en tx key E Phase)(Yio s en bs key E Block)(Ad _ Addr)Get).
intros x y rv AtW Gx Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Root AtW)as Hit.
destruct(indexed_witness_nibble_order input ctxt s0 k x D Hit)as(bs' &nib&BG&Nib&_).
pose proof(Ykk input ctxt s0 k sys after_block_read x D Sys(Qaa.Yn _ _ _ _ _ _ Path AtW))as Eq.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Cut.
exact(YgJn input ctxt s0 k lower head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib rv
D Map Hit U P Gx PL B L O BA Low Sponge Nib(Order nib(eq_trans(eq_sym Eq)Nib)) (eq_trans OriginHead(eq_trans(eq_sym Eq)Nib))Read ltac:(lia)). }
pose proof(reached_root(Yi guestFn_get_account)s)as Visit.
rewrite Yv1 in Visit,Run.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(Yd2 _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0& -> &Lm& ->).
assert(Tm:G mid).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s(set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold Ya;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in*.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(YaD empty_test final_account b last ret eq_refl Tail)as(u&Test&End).
apply(Same u t(eq_trans Frame(YjL _ _ _ _ End))).
destruct(Yqs _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->];[|exact Tb].
assert(At:reached(Yi guestFn_get_account)s Ygj b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run Yqz Ygj panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
pose proof(proj1(proj1 Tb))as(hp&os&fs&ws&H&A&Hi&BT&TF&FM&MF&FH&_).
pose proof(Qaa.Yn _ _ _ _ _ _ Root At)as Site.
destruct(Ygrl start b u hp Map(Yae _ _ _ D)Site H A Hi ltac:(lia)Empty)as(next&Alloc&Keys).
destruct Alloc as[_ Pt Al Span BG TG Dom By Keep].
refine(YgJm head b u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp next(path_mapped _ _ _ _ Map Site)Tb PL B L O BA Low H Pt Al Span BG TG _ _ Dom By(fun a _=>Keep a)).
- apply Keys;cbn;tauto.
- intros[];apply Keys;cbn;tauto.
Qed.
Theorem Ygrn input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=fun x:state 64 HostMemory=>YjM x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G s ->Live s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->account_key_phase true s tx key ->YeW s bs key ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t/\Live t.
Proof.
intros D start G Live main Map Sys Path U P Tables(prior& (rn&L&State) &Floor)PL B A O BA Low Sponge Order OriginHead Phase Block Addr Run Time.
split.
- exact(Ygrm input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key ret
D Map Sys Path U P Tables PL B ltac:(lia)O BA Low Sponge Order OriginHead Phase Block Addr Run Time).
- destruct(YgLt input ctxt s0 k s t ret lower bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L
D(Qaa.Yn _ _ _ _ _ _ Sys Path)U P Run Time ltac:(lia)B A key Phase Block Addr(ex_intro _ prior(conj(ex_intro _ rn State)Floor)))as(next& (count&Result) &Bound).
exists next;split;[exists count,L;exact Result|exact Bound].
Qed.
End Qbih.
Module Qbii.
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
Import QbEt QbQE Qqz QB4 Qb5 QY QT QU Qlx Qan Qap QbK QgB QdE Qa6 QmA Qai Qce QJ QaI QN Qas QG Qae.
Open Scope N_scope.
Local Opaque Yh evaluate.
Lemma Ygro {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first child a b:Ydc s bs pl rows n bo arr tx log builder msg fence first child a b ->Yj s msg 152=panSem.Word(Yx a) /\Yj s msg 160=panSem.Word(Yx b) /\
YjQ s msg 152/\YjQ s msg 160.
Proof.
intros((hp&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&_&W&Group&_) & (bound&R) &L).
destruct(YUi s hp bound child msg old fresh warm a b _ W Group R L)as(-> &Ta&Tb).
inversion W as[|rw q tl rest Bind Rest];subst;inversion Rest as[|rw1 q1 tl1 rest1 BindB Last];subst.
pose proof(proj2(proj1 Bind))as Wa;pose proof(proj2(proj1 BindB))as Wb.
split;[exact Wa|split;[exact Wb|split;intros h P;unfold Yo in H,P;rewrite H in P;injection P as<-]].
- exists a;exact(conj Wa Ta).
- exists b;exact(conj Wb Tb).
Qed.
Theorem Ygrp input ctxt s0 k sys s t key rv lower bs pl rows n bo arr tx log builder msg fence first child rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yi guestFn_process_unchecked_system_transaction in
reached QG.entry_call start main sys ->reached main sys(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yak bs tx ->Yao s bs pl rows n bo arr tx log builder msg fence first ->Yby s msg ->Ya s(strlit "addr")key ->Yd6 s bs tx key ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya5 s child rec ->Yad s child ->Ybg s child msg ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return rv),t) ->YqX s t bs tx msg.
Proof.
intros D start main Sys Site U P Time Floor Order Tables Warm Addr Mode Fr Low Gap St Buf Links Body Reads.
destruct(Yg7e s child rec bs pl rows n bo arr tx log builder msg fence first Tables Warm Reads Fr Low Gap St Buf Links)as(Ix& (e&r&a&b&Fe&_&_& (_&_&_& (_&_&_&_&sp&_&_&_&_&_&_&_&Sp&_&_&_&Cap)) &LM) &_).
destruct(Yfb2 input ctxt s0 k sys s t key rv e sp lower bs pl rows n bo arr tx log builder msg fence first a b
D Sys Site U P Time Floor Order Ix Addr Mode Fe LM Sp Cap Body)as(((_&Cache&Idx) &_) &Lt).
destruct(Ygro s bs pl rows n bo arr tx log builder msg fence first e a b LM)as(A&B&_).
destruct(Ygro t bs pl rows n bo arr tx log builder msg fence first e a b Lt)as(A' &B' &Post).
split;[exact(conj Cache(conj Idx Post))|intros i[->| ->];congruence].
Qed.
End Qbii.
Module Qbij.
Import Qcz QdD.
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
Import Qjh QaA QbXi Qbih Qbii Qp6 QHV Qwc Qb8V Qbia Qbfe Qar Qb5 QT Q2P QU Qan Qap QbK Qm5 QaD QgB QQ Qa6 Qab Qai Qce QJ QaV QiI Qaa QaR QN QG QxJ QdX Qbff Qaq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem Ygrq input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->G s ->Live s ->YJ9 s bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->YcL bs key ->Ya s(strlit "addr")key ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya5 s child rec ->Yad s child ->Ybg s child msg ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->YQf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s t/\YEF s t bs tx msg fence first.
Proof.
intros D start G Live main builder Map Sys Path U P Time Gs Ls(Cache&Idx&_)PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Addr Fr Rlo Gap St Buf Links Body.
pose proof(Yn _ _ _ _ _ _ Sys Path)as At.
pose proof(path_mapped _ _ _ _ Map At)as M.
pose proof(YaO _ _ _ _ Path)as End;rewrite Body in End;cbn[snd]in End.
pose proof(N.le_trans _ _ _ Time End)as Low.
pose proof(Yqh s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs)))as RM.
assert(Mode:Yd6 s bs tx key).
{ destruct Sep as[L|H];[exact(YoS s bs pl rows n bo arr tx log builder msg fence first key(conj RM(conj Cache Idx))L)|now left]. }
destruct(Yf5 s bs tx key Idx Mode)as(Kp&Kb).
destruct(Ygrn input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address(w2n packet+96)key ret
D Map Sys Path U P Gs Ls PL Before After Output Array Floor Sponge Nibble OriginHead Kp Kb Addr Body Low)as(Gt&Lt).
assert(SB:w2n YG<=w2n bs)by lia.
pose proof(Ygkc input ctxt s0 k s t ret lower bs pl rows n bo arr tx log builder msg fence first key
D At M RM Kp Addr U P Body Low)as Safe.
destruct(YgRv input ctxt s0 k s t ret lower bs pl rows n bo arr tx log builder msg fence first
D At U P Body Low SB key Kp Kb Addr RM)as(_&Records).
pose proof(Ygrp input ctxt s0 k sys s t key ret lower bs pl rows n bo arr tx log builder msg fence first child rec
D Sys Path U P Time SB Order RM(proj1(proj1(proj2 Gs)))Addr Mode Fr Rlo Gap St Buf Links Body)as Replay.
assert(Both:forall owns,Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns/\
(forall b len,owns b len ->w2n msg+176<=w2n b ->forall a,YB b len a ->memory t a=memory s a)).
{ intros owns Rt.
set(O:=fun b len=>owns b len \/YS bs pl rows n bo arr tx log builder fence first b len).
assert(RO:Y7 s bs tx msg fence first O)by exact(YqH s bs tx msg fence first owns _ Rt RM).
assert(BsR:O bs 80)by(right;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(right;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(right;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(right;left;left;right;right;right;right;right;split;reflexivity).
destruct(tri_account_tables_k input ctxt s0 k(Yi guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D At(reached_root _ _)RM RO BsR TxR MsgR SB key Kp Kb Addr(witness_tri input ctxt s0 k s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D At U P Body Low SB P88)Body)as(_&Post&Frozen).
split;[exact(YdY t bs tx msg fence first O owns(fun b len I=>or_introl I)Post)|].
intros b len Owner L a W;apply Frozen;split.
- destruct Rt as(_&_&_&_&_&_&_&B&T&Fm&_);unfold YB in W;lia.
- exists b,len;exact(conj(or_introl Owner)W). }
exact(conj(conj Gt(conj Lt(conj Safe(conj(fun owns Rt=>proj1(Both owns Rt))(conj Records Replay)))))
(fun owns Rt=>proj2(Both owns Rt))).
Qed.
End Qbij.
Module Qbik.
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
Import QbUv Qp6 Qar Qsq Qb4H QaD QN Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Lemma Ygrr {F}(s t:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo hp top:let builder:=BuilderKeyBuffer buf in
let Live:=@Yg8 F bs pl rows n bo arr tx log buf address msg fence first lo in
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yo s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->globals t=globals s|+ (strlit "heap_ptr",ValWord top) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Live s ->Live t.
Proof.
intros builder Live Before After H Al Span Gl D B W(prior& (rn&L&Facts) &Bound).
set(u:=set_globals(globals s)t).
assert(Lu:Live u).
{ assert(Keep:forall p a,Yo s p ->w2n bs<=w2n a ->w2n a+8<=w2n p ->memory u a=memory s a).
{ intros p a P Low High;rewrite(Yc3 s hp p H P)in High;exact(W a Low High). }
destruct(YgLU s u bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L
Before After(fun _ _=>eq_refl)(fun _ _=>eq_refl)D B(fun p a P Low High _=>Keep p a P Low High)
(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))as(next& (count&Post) &Floor).
- exists next;split;[exists count,L;exact Post|exact Floor].
}
assert(E:globals u=globals s)by reflexivity.
refine(YetO u t hp top bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo
Lu _ _ _ _ Before After).
1:constructor;[exact H|unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity|exact Al|exact Span|rewrite Gl,E,FLOOKUP_UPDATE;reflexivity|rewrite Gl,E,FLOOKUP_UPDATE;reflexivity|reflexivity|reflexivity|intros;reflexivity].
all:rewrite Gl,E,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qbik.
Module Qbil.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QU Qql Qap QCF Qcd QQ Q6C Qaf QJ Qyk Qac Qbm QN QHM Qae Qay Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import lemmas.
Import extra.
Theorem Ygrs {F}(s t:state 64 F)hp n st pad frontier ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "code_len")n ->Yb5 s st pad frontier ->evaluate(Yi guestFn_set_code,s)=(Some(panSem.Return ret),t) ->exists en fin,reached(Yi guestFn_set_code)s YiJ en/\
Ya en(strlit "h")hp/\Ya en(strlit "code_len")n/\
(forall k,k<>strlit "h" ->k<>strlit "eq" ->FLOOKUP(locals en)k=FLOOKUP(locals s)k) /\
Yo en(Yab hp(n2w 32)) /\w2n hp+32<=w2n(Yab hp(n2w 32))<=w2n Yz/\
globals en=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\
memaddrs en=memaddrs s/\be en=be s/\
(forall a,w2n frontier<=w2n a ->(w2n a+8<=w2n hp \/w2n hp+32<=w2n a) ->memory en a=memory s a) /\
evaluate(YiJ,en)=(Some(panSem.Return ret),fin) /\Qac.Yl t=Qac.Yl fin.
Proof.
intros M Ptr Fit Len Scratch Run.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&val&z&last&Args&Look&_&Al&At&Tail& ->).
change(Some[ValWord(n2w 32)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "alloc")=Some([(strlit "n",One)],(Yi guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Al with evaluate(_,?en)=_=>destruct(YdU en z(n2w 32)val(proj1 M)eq_refl Al)as(p&P&Grow&Limit& -> &Mem&G)end.
change(Yo s p)in P;unfold Yo in Ptr,P;rewrite Ptr in P;injection P as<-.
specialize(Grow Fit);change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Grow.
lazymatch type of Tail with evaluate(Seq ?q ?rest,?x)=_=>set(c:=x)in*;destruct(Ydv q rest c last ret(Ymq q eq_refl)Tail)as(u&Hash&Compare);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest c u Hash))as Visit end.
assert(D:Ya c(strlit "h")hp)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nc:Ya c(strlit "code_len")n)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len).
assert(S:Yb5 c st pad frontier).
{ destruct Scratch as(St&Pd&Rest);unfold Yb5;unfold c;cbn[set_var set_locals globals];rewrite G;cbn[set_locals dec_clock globals];rewrite !FLOOKUP_UPDATE;exact(conj St(conj Pd Rest)). }
pose proof(evaluate_invariants _ _ _ _ Al)as(Dz&_&Bz&_).
destruct(Yc5 c u None _ _ Hash)as(hbody&hls&hsh&hval&hfin&Hen&Hrun&Hframe&Names).
change(locals u=locals c)in Names.
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Visit Compare)as(vs&pc&ls&sh&v&mid&fin&_&L&_&Eq&Hit&Updates& ->).
pose proof(YP _ _(proj1 M)_ _ Visit)as Cu;rewrite Cu in L.
pose proof(YPF(strlit "memeq")eq_refl vs pc ls sh L(set_locals ls(dec_clock u))mid _ Cu Eq)as Obs.
lazymatch type of Updates with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(V:forall k w,k<>strlit "eq" ->Ya c k w ->Ya en k w).
{ intros k w Ne H;unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names;exact H]. }
pose proof(evaluate_invariants _ _ _ _ Eq)as(Dm&_&Bm&_).
assert(Gu:globals u=globals c)by(exact(YfQT c u _ _(YP _ _(proj1 M)_ _ At)Hash)).
pose proof(evaluate_invariants _ _ _ _ Hash)as(Du&_&Bu&_).
assert(Ge:globals en=globals u)by exact(f_equal snd Obs).
exists en,fin;split;[exact Hit|split;[exact(V(strlit "h")hp ltac:(discriminate)D)|split;[exact(V(strlit "code_len")n ltac:(discriminate)Nc)|]]].
split.
- intros k Neh Nee;unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|rewrite Names].
unfold c;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- split.
{ unfold Yo;rewrite Ge,Gu;change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w 32))));rewrite G,FLOOKUP_UPDATE;reflexivity. }
split;[lia|split].
+rewrite Ge,Gu;exact G.
+split;[exact(eq_trans Dm(eq_trans Du Dz))|split;[exact(eq_trans Bm(eq_trans Bu Bz))|split;[|exact(conj Updates eq_refl)]]].
intros a Low Old;rewrite(f_equal(fun m=>m a)(f_equal fst Obs):memory en a=memory u a).
transitivity(memory c a);[|exact(f_equal(fun m=>m a)Mem)].
destruct S as(St&Pad&Ast&Ap&Sp&Pf).
eapply(Yfsw c u(Var Local(strlit "code")) (Var Local(strlit "code_len")) (Var Local(strlit "h"))st pad hp n a(YP _ _(proj1 M)_ _ At)St Pad D Nc Ast Ap);try exact Hash;try lia.
pose proof(w2n_lt Yz);lia.
Qed.
End Qbil.
Module Qbim.
Import QZ Qan Qb87.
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
Import Qb3 QIx Qbik Qbil QbiU Qp6 Qwc QbTl Qqz Qar QT QU Qjn Qsq QaD Qcd QQ Qab QJ Qac QaR QN Qaq QHM Qad Qbff.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section Hash.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yg8 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.
Theorem hash_entry(s t:state 64 F)ptr len key st pad frontier ret:mapped s ->G s ->Live s ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(Yi guestFn_set_code,s)=(Some(panSem.Return ret),t) ->exists en fin hp,reached(Yi guestFn_set_code)s YiJ en/\
mapped en/\G en/\Live en/\
Ya en(strlit "h")hp/\Ya en(strlit "code_len")len/\
Ya en(strlit "code")ptr/\Ya en(strlit "addr")key/\
(forall a,Ycz hp 32 a ->YB hp 32 a) /\
YgrQ s en bs tx msg fence first hp/\Yfx s en tx msg/\YqX s en bs tx msg/\
Yka s en/\YEF s en bs tx msg fence first/\
evaluate(YiJ,en)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros M Gs Ls Code Len Addr Scratch Low Run.
pose proof(proj1(proj1 Gs))as(hp&os&fs&ws&H&Al&Cap&BT&TF&FM&MF&FH&_).
destruct(Ygrs s t hp len st pad frontier ret M H Cap Len Scratch Run)as(en&fin&Visit&Hash&Narg&Loc&Top&Span&Gl&D&B&W&Updates&End).
set(next:=Yab hp(n2w 32))in*.
assert(Align:aligned 3 next)by exact(Ylx _ _).
assert(Band:forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a L U;apply W;[lia|now left]).
assert(Ge:G en).
{ refine(YgJm head s en bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp next
M Gs PL Before ltac:(lia)Output Array Floor H Top Align ltac:(lia)_ _ _ _ D B _).
5:{ intros a[Lo|[E|(_&_&Sfront&_)]]EndA.
- exact(Band a Lo EndA).
- apply Band;[|exact EndA];pose proof(w2n_lt arr);destruct E as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
- apply W;[lia|now left]. }
all:try intros[];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
assert(Above:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory en a=memory s a)by(intros a L;apply Band;lia).
pose proof(Ygrr s en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)hp next
Before After H Align ltac:(lia)Gl D B Above Ls)as Le.
destruct(YgrR s en bs pl rows n bo arr tx log builder msg fence first hp next(Yqh s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs)))
(Yqh en bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Ge)))H Top Align Span Gl D B Above)as(P&C&R).
exists en,fin,hp;refine(conj Visit(conj(path_mapped _ _ _ _ M Visit)(conj Ge(conj Le(conj Hash(conj Narg(conj _(conj _(conj _(conj P(conj C(conj R(conj _(conj(Ygke s en bs tx msg fence first hp H Above)(conj Updates End))))))))))))))).
- unfold Ya;rewrite Loc by discriminate;exact Code.
- unfold Ya;rewrite Loc by discriminate;exact Addr.
- intros x(j&Jj& ->);unfold YB.
assert(Fit:w2n hp+32<=dimword 64)by(pose proof(w2n_lt Yz);lia).
rewrite(YnA hp 32 j Fit Jj).
apply aligned_w2n in Al;change(w2n hp mod 8=0)in Al.
pose proof(N.div_mod(w2n hp)8 ltac:(discriminate));lia.
- split;[intros a High;apply W;[lia|right;lia]|split].
+intros k I;rewrite Gl;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
+split;[exact D|intros low(p&Ptr&Bound)].
exists next;split;[exact Top|rewrite(Yc3 s hp p H Ptr)in Bound;lia].
Qed.
End Hash.
End Qbim.
Module Qbin.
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
Import QY QT QbLD Q5u QU QZ Qap QcA Qpj QQ Qab QbLF QbJ Qaf QJ Qyk Qac Qbm Qaa QN QbLE QHM Qae Qbo Qait Qay Qad.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Parameters.
Import lemmas.
Import extra.
Local Definition copy_a:prog 64:=panLang.Call(Some(Some(Local,strlit "a"),None))(strlit "acct_copy")[Var Local(strlit "a")].
Theorem Ygrt {F}(s t:state 64 F)hp hash ret:mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->Ya s(strlit "h")hash ->evaluate(YYP,s)=(Some(panSem.Return ret),t) ->exists en fin value,reached YYP s(Yi guestFn_modify_state_commit)en/\
(forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key) /\
Ya en(strlit "a")hp/\table_heap_frame s en hp(Yab hp(n2w 56)) /\
(forall key,key<>strlit "heap_ptr" ->FLOOKUP(globals en)key=FLOOKUP(globals s)key) /\
evaluate(Yi guestFn_modify_state_commit,en)=(Some(panSem.Return value),fin) /\Yl t=Yl fin/\forall a,scratchStart<=w2n a ->memory en a=memory s a.
Proof.
intros M H Al Fit Hv Run.
unfold YYP in Run.
lazymatch type of Run with evaluate(Seq ?q ?rest,_)=_=>destruct(Ydv q rest s _ _(Ymq q eq_refl)Run)as(u&Copy&Tail);pose proof(reached_child YYP s _ _ _ _(reached_root _ _)(seq_right_run q rest s u Copy))as At end.
destruct(Ydd2 s u(strlit "a")hp M H Al Fit Copy)as(Au&End&Gc&Fm&HighCopy).
assert(Hu:Ya u(strlit "h")hash)by(unfold Ya;rewrite(YlD(strlit "h")copy_a eq_refl s u None Copy I);exact Hv).
lazymatch type of Tail with evaluate(Seq ?q ?rest,_)=_=>destruct(Ydv q rest u _ _(Ymq q eq_refl)Tail)as(v&Put&Next);pose proof(reached_child _ _ _ _ _ _ At(seq_right_run q rest u v Put))as St end.
assert(Dest:eval u(increment(strlit "a")(n2w 48))=Some(ValWord(hp+n2w 48)%w))by(exact(Ybe u _ _ _ Au)).
destruct(ProofBatch0088.QbLD.Yfso u v(increment(strlit "a")(n2w 48)) (Var Local(strlit "h")) (hp+n2w 48)%w hash Dest Hu Put)as(Loc&G&W).
destruct(evaluate_invariants _ _ _ _ Put)as(D&_&Bt&_).
assert(Updated:table_heap_frame s v hp(Yab hp(n2w 56))).
{ destruct Fm as[Old New Align Span Bs Ts Dom Byte Older].
constructor;[exact Old|unfold Yo;now rewrite G|exact Align|exact Span|now rewrite G|now rewrite G|exact(eq_trans D Dom)|exact(eq_trans Bt Byte)|].
intros x Bound;rewrite W;[exact(Older x Bound)|intros ->;rewrite Yq in Bound by(pose proof(w2n_lt Yz);lia);lia]. }
lazymatch type of Next with evaluate(Seq ?q ?rest,_)=_=>destruct(Ydv q rest v _ _(Ymq q eq_refl)Next)as(z&Commit&Ret);pose proof(reached_child _ _ _ _ _ _ St(seq_left_run q rest v))as Site end.
destruct(Yc5 v z None _ _ Commit)as(p&ls&sh&value&fin&Ent&Body&Last&Nm).
pose proof(reached_child _ _ _ _ _ _ Site(called_run _ _ _ _ _ _ _ Ent))as Visit.
pose proof Ent as(args&Get&Look&Tick).
assert(Fs:FLOOKUP Yh(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(Yi guestFn_modify_state_commit,One)))by(vm_compute;reflexivity).
assert(Acopy:Ya v(strlit "a")hp)by(unfold Ya;now rewrite Loc).
cbn[extra.OPT_MMAP eval]in Get;rewrite Acopy in Get;destruct(FLOOKUP(locals v)(strlit "addr"))as[addr|]eqn:Addr in Get;[injection Get as<-|discriminate Get].
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ Site),Fs in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
pose proof(Ypj _ _ _ Ret)as ->.
eexists;exists fin,value;refine(conj Visit(conj _(conj eq_refl(conj _(conj _(conj Body(conj Last _))))))).
- intros key Key;unfold Ya in Key;rewrite Loc,(YlD(strlit "addr")copy_a eq_refl s u None Copy I),Key in Addr;injection Addr as<-;reflexivity.
- eapply(Yd4w s v);[reflexivity|exact Updated].
- intros key K;change(FLOOKUP(globals v)key=FLOOKUP(globals s)key);rewrite G.
rewrite Gc,FLOOKUP_UPDATE;destruct(decide _);congruence.
- intros a High;change(memory v a=memory s a);rewrite W;[exact(HighCopy a High)|].
intros ->;pose proof(proj2(table_heap_span _ _ _ _ Fm))as Bound.
change(w2n(Yab hp(n2w 56))<=2952790016)in Bound;change(2952790016<=w2n(hp+n2w 48)%w)in High;rewrite Yq in High by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Section UpdatesHigh.
Context {F:Type}(s:state 64 F)(P:state 64 F->Prop)(tx ptr n hash:word 64).
Local Abbreviation root:=YiJ.
Hypothesis M:mapped s.
Hypothesis Same:forall x y,mapped y ->Yl y=Yl x ->P x ->P y.
Hypothesis Heap:forall x,P x ->exists hp,Yo x hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yz.
Hypothesis Transfer:forall x y hp top,mapped x ->table_heap_frame x y hp top ->
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y.
Hypothesis Publish:forall x y v tab desc,reached root s(Yi guestFn_jset)x ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yj x tx 48=Word tab ->P x ->evaluate(Yi guestFn_jset,x)=(Some(panSem.Return v),y) ->P y.
Hypothesis Account:forall b x y v,(b=Yi guestFn_get_account \/b=Yi guestFn_modify_state_commit) ->reached root s b x ->(forall key,Ya s(strlit "addr")key ->Ya x(strlit "addr")key) ->P x ->evaluate(b,x)=(Some(panSem.Return v),y) ->P y.
Theorem Ygru t ret:FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Ya s(strlit "h")hash ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")n ->evaluate(root,s)=(Some(panSem.Return ret),t) ->P s ->P t.
Proof.
intros Ts Hash Code Len Run Ps.
set(g:=If Y49 YH3 panLang.Skip).
set(q:=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]Yfsp).
change(evaluate(Seq g q,s)=(Some(panSem.Return ret),t))in Run.
assert(Exit:forall(u v:state 64 F)w,evaluate(g,u)<>(Some(panSem.Return w),v)).
{ intros u v w E;exact(no_return_sound(g,u)eq_refl _ _ E w eq_refl). }
destruct(Ydv g q s t ret Exit Run)as(u&Test&Rest).
pose proof(reached_root YiJ s)as Root.
pose proof(reached_child _ _ _ _ _ _ Root(seq_left_run g q s))as Guard.
pose proof(reached_child _ _ _ _ _ _ Root(seq_right_run g q s u Test))as Next.
assert(Pu:P u).
{ destruct(Yqs _ _ _ _ Test)as[(flag&V&NZ&Install)| ->];[|exact Ps].
assert(Site:reached root s YH3 s).
{ eapply reached_child;[exact Guard|];pose proof(branch_run Y49 YH3 panLang.Skip s flag V)as B.
destruct(bool_decide(flag=n2w 0))eqn:Is;[apply bool_decide_spec in Is;contradiction|exact B]. }
destruct(Heap s Ps)as(hp&H&Al&Max).
destruct(Yfss s u hp tx hash ptr n M H Max Ts Hash Code Len Install)as(x&fin&v&tab&Visit&T&K&Val&Slot&Fm&G&Ev&Back&Hi).
assert(HS:w2n Yz<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
apply(Same fin u(YQ _ _ _ _ Test M)Back).
exact(Publish x fin v tab hp(Yn _ _ _ _ _ _ Site Visit)T K Val Slot(Transfer s x _ _ M Fm G(fun a0 A0=>Hi a0 ltac:(lia))Ps)Ev). }
assert(Address:forall key,Ya s(strlit "addr")key ->Ya u(strlit "addr")key)by(intros key K;unfold Ya;rewrite(YlD(strlit "addr")g eq_refl _ _ _ Test I);exact K).
assert(Hu:Ya u(strlit "h")hash)by(unfold Ya;rewrite(YlD(strlit "h")g eq_refl _ _ _ Test Logic.I);exact Hash).
destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&p&ls&sh&val&z&last&A&Look&Site&Ev&Body&E& ->).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof Look as Lookup.
unfold lookup_code in Look;rewrite(YP _ _(proj1 M)_ _ Next),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Site with reached _ _ _ ?st=>set(en:=st)in*end.
assert(Key:forall key,Ya s(strlit "addr")key ->Ya en(strlit "addr")key).
{ intros key Named;cbn[extra.OPT_MMAP eval]in A;rewrite(Address key Named)in A;injection A as<-;reflexivity. }
pose proof(Account _ en z val(or_introl eq_refl)Site Key(Same u en(path_mapped _ _ _ _ M Site)eq_refl Pu)Ev)as Pz.
lazymatch type of E with evaluate(_,?x)=_=>set(c:=x)in*end.
assert(Pc:P c)by(exact(Same z c(path_mapped _ _ _ _ M Body)eq_refl Pz)).
assert(Hc:Ya c(strlit "h")hash)by(unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Hu).
assert(Ac:forall key,Ya s(strlit "addr")key ->Ya c(strlit "addr")key)by(intros key K;unfold c,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Address key K)).
destruct(Heap c Pc)as(hp&Ptr&Al&Max).
destruct(Ygrt c last hp hash ret(path_mapped _ _ _ _ M Body)Ptr Al Max Hc E)as(x&fin&v&Visit&Addr&Fresh&Frame&Keys&Exec&Back&Hi).
eapply(Same fin);[exact(YQ _ _ _ _ Run M)|exact Back|].
exact(Account _ x fin v(or_intror eq_refl) (Yn _ _ _ _ _ _ Body Visit)
(fun key K=>Addr key(Ac key K)) (Transfer c x _ _(path_mapped _ _ _ _ M Body)Frame Keys Hi Pc)Exec).
Qed.
End UpdatesHigh.
End Qbin.
Module Qbio.
Import Qan Qb87.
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
Import Qb3 Qbim Qp6 Qwc Qbia Qbin Qar QY QT QU QaD Qcd QQ Qab QJ QaV Qac Qaa QN Qaq QHM Qbff Qbo.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section Rule.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@Yg8 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Hypothesis PL:w2n pl+64<=w2n bs.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
Hypothesis Output:w2n log<=w2n bo.
Hypothesis Array:w2n bo+88<=w2n arr.
Hypothesis Floor:w2n log<=floor.
Let Step:=YQf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Let Progress:=Ygrc head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address.
Local Abbreviation root:=(Yi guestFn_set_code).
Local Abbreviation WordsKept:=(fun x y:state 64 F=>YEF x y bs tx msg fence first).
Theorem Ygrv(Q:state 64 F->state 64 F->Prop)
(Lift:forall x y,WordsKept x y ->Q x y)
(Join:forall x y z,Step x y ->Q x y ->Q y z ->Q x z) (s t:state 64 F)ptr len key st pad frontier ret lower:mapped s ->G s ->Live s ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(root,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
(forall x y v tab desc hash,reached root s(Yi guestFn_jset)x ->mapped x ->Progress s x hash ->(forall a,Ycz hash 32 a ->YB hash 32 a) ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yj x tx 48=panSem.Word tab ->evaluate(Yi guestFn_jset,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y/\Q x y) ->
(forall b x y v hash,(b=Yi guestFn_get_account \/b=Yi guestFn_modify_state_commit) ->reached root s b x ->mapped x ->Progress s x hash ->Ya x(strlit "addr")key ->evaluate(b,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y/\Q x y) ->Step s t/\Q s t.
Proof.
intros M Gs Ls Code Len Addr Scratch Low Run Time Publish Account.
destruct(hash_entry head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor s t ptr len key st pad frontier ret M Gs Ls Code Len Addr Scratch Low Run)as(en&fin&hp&Visit&Me&Ge&Le&Hash&Narg&Ptr&Key&Words&Own&C&R&High&Preserved&Updates&Back).
pose proof(Ygre head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
s en hp Ge Le High Own C R)as Initial.
assert(Ts:FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx)).
{ destruct(proj1(proj1 Ge))as(_&_&_&_&_&_&_&_&_&_&_&_&_&T&_);exact T. }
assert(AfterCall:forall b x y v,reached YiJ en b x ->evaluate(b,x)=(Some(panSem.Return v),y) ->reached root s b x/\mapped x/\lower<=clock y).
{ intros b x y v Hit Body;pose proof(Yn _ _ _ _ _ _ Visit Hit)as Site.
pose proof(YaO _ _ _ _ Site)as H;rewrite Run,Body in H;cbn[snd]in H.
exact(conj Site(conj(path_mapped _ _ _ _ M Site)(N.le_trans _ _ _ Time H))). }
pose(I:=fun x=>Progress s x hp/\Q s x).
assert(Next:forall x y,I x ->Step x y/\Q x y ->I y).
{ intros x y(Px&X) (E&Y).
exact(conj(Ygrd head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s x y hp Px E)(Join s x y(proj1 Px)X Y)). }
assert(Move:forall x y,mapped y ->Yl y=Yl x ->I x ->I y).
{ intros x y My E Px;pose proof Px as(((Gx&Lx&_) &_) &_).
apply(Next x y Px);split.
- exact(YgrZ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y E Gx Lx).
- apply Lift;intros owns Rt b size O L a W;exact(f_equal(fun z:state 64 F=>memory z a)E). }
assert(Pfin:I fin).
{ refine(Ygru en I tx ptr len hp Me Move _ _ _ _ fin ret Ts Hash Ptr Narg Updates(conj Initial(Lift s en Preserved))).
- intros x(((Gx&_) &_) &_);destruct(proj1(proj1 Gx))as(h&_&_&_&H&A&Cap&_);exists h;auto.
- intros x y p top Mx Frame Keys Keep Px;pose proof Px as(((Gx&Lx&_) &_) &_).
apply(Next x y Px);split.
+exact(Ygrb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor x y p top Mx Gx Lx Frame Keys Keep).
+apply Lift;apply(Ygke x y bs tx msg fence first p(table_heap_before _ _ _ _ Frame)).
intros a _;exact(table_older_words _ _ _ _ Frame a).
- intros x y v tab desc Hit T K V Slot Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site&Mx&Ty).
exact(Next x y Px(Publish x y v tab desc hp Site Mx(proj1 Px)Words T K V Slot Body Ty)).
- intros b x y v Which Hit Inh Px Body.
destruct(AfterCall _ x y v Hit Body)as(Site&Mx&Ty).
exact(Next x y Px(Account b x y v hp Which Site Mx(proj1 Px) (Inh key Key)Body Ty)). }
destruct(Move fin t(YQ _ _ _ _ Run M)Back Pfin)as((Eff&_) &Last);auto.
Qed.
End Rule.
End Qbio.
Module Qbip.
Import Qcz QdD.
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
Import Qjh QbI QaB Q1O Qp6 Qwc QbTl Qbgt Qbbl Qqz QDN Qcy Qar QT QU Qbig Qav Qan Qxq QaD QlU QOL QQ QbS Qc5 Qab Qai QbJ QJ Qac Qfc QgG QnS Qaa QN Qqq QG QdX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If Yqz Ygj panLang.Skip).
Theorem Ygrw input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=fun x:state 64 HostMemory=>YjM x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo in
let main:=Yi guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->G s ->Live s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Ye6 s tx 8 20 key ->Ye6 s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t/\Live t.
Proof.
intros D start State Live main Map Sys Path U P Initial Rows PL B After O BA Low Sponge Order OriginHead Phase Block Addr Run Time.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(L:w2n log<=w2n tx)by lia.
set(G:=fun z=>State z/\Live z).
assert(Tables:G s)by exact(conj Initial Rows).
assert(Same:forall a b,Yl b=Yl a ->G a ->G b).
{ intros a b E(A&B0);split.
- exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop a b E A).
- exact(YxU bs pl rows n bo arr tx log buf address msg fence first lo a b E B0). }
assert(Optional:forall en last v,reached(Yi guestFn_get_account)s(Yi guestFn_get_account_optional)en ->Yl en=Yl s ->
(forall m,Ya s(strlit "addr")m ->Ya en(strlit "addr")m) ->G en ->evaluate(Yi guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last).
{ intros en last v At E Ad GE Get.
destruct GE as(GE&prior& (rn&layout&Facts) &Bound).
pose proof(YnK s en tx 8 20 key E Phase)as Tx.
pose proof(YnK s en bs 72 20 key E Block)as Bs.
split.
2:{ pose proof(Ya6 _ _ _ _ _ _ _ _ At Run Get)as Cut.
destruct(YgaZ input ctxt s0 k en last v lower bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo layout
D(Qaa.Yn _ _ _ _ _ _ Root At)U P Get ltac:(lia)ltac:(lia)B After key Tx Bs(Ad _ Addr)
(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))as(next& (count&Result) &Limit).
exists next;split;[exists count,layout;exact Result|exact Limit]. }
refine(YgoR bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head(Yi guestFn_get_account)s Ms _ en last key v At GE
Tx Bs(Ad _ Addr)Get).
intros x y rv AtW Gx Read.
pose proof(Qaa.Yn _ _ _ _ _ _ Root AtW)as Hit.
destruct(indexed_witness_nibble_order input ctxt s0 k x D Hit)as(bs' &nib&BG&Nib&_).
pose proof(Ykk input ctxt s0 k sys after_block_read x D Sys(Qaa.Yn _ _ _ _ _ _ Path AtW))as Eq.
pose proof(Ya6 _ _ _ _ _ _ _ _ AtW Run Read)as Cut.
exact(YgJn input ctxt s0 k lower head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first nib rv
D Map Hit U P Gx PL B L O BA Low Sponge Nib(Order nib(eq_trans(eq_sym Eq)Nib)) (eq_trans OriginHead(eq_trans(eq_sym Eq)Nib))Read ltac:(lia)). }
pose proof(reached_root(Yi guestFn_get_account)s)as Visit.
rewrite Yv1 in Visit,Run.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(Yd2 _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0& -> &Lm& ->).
assert(Tm:G mid).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s(set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold Ya;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in*.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(YaD empty_test final_account b last ret eq_refl Tail)as(u&Test&End).
apply(Same u t(eq_trans Frame(YjL _ _ _ _ End))).
destruct(Yqs _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->];[|exact Tb].
assert(At:reached(Yi guestFn_get_account)s Ygj b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run Yqz Ygj panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct Tb as(Tb&prior& (rn&layout&Facts) &Bound).
pose proof(proj1(proj1 Tb))as(hp&os&fs&ws&H&A&Hi&BT&TF&FM&MF&FH&_).
pose proof(Qaa.Yn _ _ _ _ _ _ Root At)as Site.
destruct(Ygrl start b u hp Map(Yae _ _ _ D)Site H A Hi ltac:(lia)Empty)as(next&Alloc&Keys).
split.
2:{ destruct(YwG b u hp next bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo layout(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound))Alloc(fun k I=>Ygaw b u(path_mapped _ _ _ _ Map Site)Empty k
ltac:(destruct I as[<-|[<-|[<-|[]]]];discriminate))B After)as(endp& (count&Result) &Limit).
exists endp;split;[exists count,layout;exact Result|exact Limit]. }
destruct Alloc as[_ Pt Al Span BG TG Dom By Keep].
refine(YgJm head b u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp next(path_mapped _ _ _ _ Map Site)Tb PL B L O BA Low H Pt Al Span BG TG _ _ Dom By(fun a _=>Keep a)).
- apply Keys;cbn;tauto.
- intros[];apply Keys;cbn;tauto.
Qed.
End Qbip.
Module Qbiq.
Import Qcz QdD.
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
Import Qhe Qbii Qp6 Qwc QbQE Qb8V Qbip Qbfg Qbia Qbij Qbff Qar Qb5 QT QU Qan Qap QbK Qm5 QaD QQ Qa6 Qai Qce QJ QaV QaR QN QG QdX.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem Ygrx input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yi guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yi guestFn_get_account)s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->G s ->Live s ->YJ9 s bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->
(YcL bs key \/Ycb s bs tx msg fence first key) ->Ya s(strlit "addr")key ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya5 s child rec ->Yad s child ->Ybg s child msg ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return ret),t) ->YQf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s t/\YEF s t bs tx msg fence first.
Proof.
intros D start G Live main builder Map Sys Path U P Time Gs Ls Reads PL Before After Output Array Floor Sponge Nibble OriginHead Order[Sep|Held]Addr Fr Rlo Gap St Buf Links Body.
- exact(Ygrq input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key ret
D Map Sys Path U P Time Gs Ls Reads PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Addr Fr Rlo Gap St Buf Links Body).
- pose proof(Yqh s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gs)))as Tables.
pose proof(proj1(proj1(proj2 Gs)))as Warm.
destruct(Ylf s bs tx msg fence first key Held(proj1(proj2 Reads)))as(Tk&Bk).
pose proof(YaO _ _ _ _ Path)as End;rewrite Body in End;cbn[snd]in End.
destruct(Ygrw input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address(w2n packet+96)key ret
D Map Sys Path U P Gs Ls PL Before After Output Array Floor Sponge Nibble OriginHead Tk Bk Addr Body ltac:(lia))as(Gt&Lt).
destruct(Yg7e s child rec bs pl rows n bo arr tx log builder msg fence first Tables Warm Reads Fr Rlo Gap St Buf Links)as(Ix& (e&r&a&b&Fe&_&_& (_&_&_& (_&_&_&_&sp&_&_&_&_&_&_&_&Sp&_&_&_&Cap)) &LM) &_).
destruct(Ygkf input ctxt s0 k sys s t key ret e sp lower bs pl rows n bo arr tx log builder msg fence first a b
D Sys Path U P Time ltac:(lia)Order Ix Addr Tk Bk(proj2(proj1(proj2 Gs)))Fe LM Sp Cap Body)as(((_&Cache&Idx) &_) & (ra&rb&Lt') &Slots&Safe&Pres&Records&Words).
refine(conj(conj Gt(conj Lt(conj Safe(conj Pres(conj Records _)))))Words).
intros _;exact(conj(conj Cache(conj Idx(proj2(proj2(Ygro t bs pl rows n bo arr tx log builder msg fence first e ra rb Lt')))))Slots).
Qed.
End Qbiq.
Module Qbir.
Import Qcz QdD Qan Qb87.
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
Import Qb3 Qp6 Qwc QbiR Qbia Qbij Qbio QY QT QU Qan Qap Qm5 QaD Qcd QQ Qa6 Qab Qai QJ QaV Qaa QN Qaq QG QdX Qbff Qhe Qbiq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation root:=(Yi guestFn_set_code).
Theorem Ygry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yi guestFn_process_unchecked_system_transaction in
let Step:=YQf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Progress:=Ygrc head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
mapped start ->reached QG.entry_call start main sys ->reached main sys root s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->G s ->Live s ->YBx s child rec bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->
(YcL bs key \/Ycb s bs tx msg fence first key) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(root,s)=(Some(panSem.Return ret),t) ->
(forall x y v tab desc hash,reached main sys(Yi guestFn_jset)x ->mapped x ->Progress s x hash ->YBx x child rec bs tx msg ->
(forall a,Ycz hash 32 a ->YB hash 32 a) ->Ya x(strlit "t")tab ->Ya x(strlit "key")hash ->Ya x(strlit "value")desc ->Yj x tx 48=panSem.Word tab ->evaluate(Yi guestFn_jset,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y/\YEF x y bs tx msg fence first) ->
(forall x y v hash,reached main sys(Yi guestFn_modify_state_commit)x ->mapped x ->Progress s x hash ->YBx x child rec bs tx msg ->Ya x(strlit "addr")key ->evaluate(Yi guestFn_modify_state_commit,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y/\YEF x y bs tx msg fence first) ->Step s t/\YEF s t bs tx msg fence first.
Proof.
intros D start G Live main Step Progress Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch Low Body Publish Commit.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Path))as M.
pose proof(YaO _ _ _ _ Path)as End;rewrite Body in End;cbn[snd]in End.
assert(Keep:forall x h,Progress s x h ->YBx x child rec bs tx msg).
{ intros x h((_&_&Safe&_&_&Replay) &_);exact(YgrN s x child rec bs tx msg Fr Safe Replay Child). }
refine(Ygrv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After Output Array Floor(fun a b=>YEF a b bs tx msg fence first) (fun _ _ W=>W)_ s t ptr len key st pad frontier ret lower M Gs Ls Code Len Addr Scratch Low Body(N.le_trans _ _ _ Time End)_ _).
- intros a b c(_&_&_&Pres&_);exact(Ygkd a b c bs tx msg fence first Pres).
- intros x y v tab desc h Hit Mx Px.
exact(Publish x y v tab desc h(Yn _ _ _ _ _ _ Path Hit)Mx Px(Keep x h Px)).
- intros b x y v h Which Hit Mx Px Key Run Ty.
pose proof(Yn _ _ _ _ _ _ Path Hit)as Site.
pose proof(Keep x h Px)as Cx.
destruct Which as[->| ->];[|exact(Commit x y v h Site Mx Px Cx Key Run Ty)].
destruct Cx as(St&Buf&Links&Reads);destruct Px as((Gx&Lx&_&Pass&_) &_).
assert(Ready:YcL bs key \/Ycb x bs tx msg fence first key).
{ destruct Sep as[K|K];[now left|right;exact(Yca s x bs tx msg fence first key Pass K)]. }
exact(Ygrx input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec key v
D Map Sys Site U P Time Gx Lx Reads PL Before After Output Array Floor Sponge Nibble OriginHead Order Ready Key Fr Rlo Gap St Buf Links Run).
Qed.
End Qbir.
Module Qbis.
Import Qcz QdD Qan Qb87.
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
Import Qbid Qbif Qp6 QbiQ Qwc QbiR Qbia Qbfe Qbir QT QU Qan Qap Qm5 QaD Qcd QQ Qa6 Qai QJ Qaa QN QG QdX Qbff Qhe.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation root:=(Yi guestFn_set_code).
Theorem Ygrz input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yi guestFn_process_unchecked_system_transaction in
let Step:=YQf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Progress:=Ygrc head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
mapped start ->reached QG.entry_call start main sys ->reached main sys root s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->G s ->Live s ->YBx s child rec bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->
(YcL bs key \/Ycb s bs tx msg fence first key) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(root,s)=(Some(panSem.Return ret),t) ->
(forall x y v hash,reached main sys(Yi guestFn_modify_state_commit)x ->mapped x ->Progress s x hash ->YBx x child rec bs tx msg ->Ya x(strlit "addr")key ->evaluate(Yi guestFn_modify_state_commit,x)=(Some(panSem.Return v),y) ->lower<=clock y ->Step x y/\YEF x y bs tx msg fence first) ->Step s t/\YEF s t bs tx msg fence first.
Proof.
intros D start G Live main Step Progress Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch Low Body Commit.
refine(Ygry input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret
D Map Sys Path U P Time Gs Ls Child PL Before After ltac:(lia)Array ltac:(lia)Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body _ Commit).
intros x y v tab desc hash Site Mx((Gx&Lx&_) &Hash)_ Q T K V Slot Run _.
pose proof(Yn _ _ _ _ _ _ Sys Site)as At.
destruct(Ygrk start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v
Map Ls Gx Lx Hash Q PL Before After Output Array Floor Slot T K V At Run)as(Gy&Regions&Records).
pose proof(Ygri start head s x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab hash desc v
Map Ls Gx Lx Hash Q Before After Slot T K V At Run)as Ly.
destruct(YgrM start x y bs pl rows n bo arr tx log buf msg fence first packet address 48 tab hash desc v
Map Lx Before After ltac:(cbn;tauto)Slot T K V At Run)as(Safe&Replay&Preserved).
split;[|exact Preserved].
exact(conj Gy(conj Ly(conj(YLs x y Safe)(conj Regions(conj Records Replay))))).
Qed.
End Qbis.
Module Qbit.
Import Qcz QdD Qan Qb87.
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
Import QY Qp6 QbiQ Qwc QbiR Qbia Qbfe QT QU Qan Qap Qm5 QaD Qcd QQ Qa6 Qai QJ Qaa QN QG QdX Qbib Qbis QIx Qb6 Qbff Qhe.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation root:=(Yi guestFn_set_code).
Theorem Ygs0 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yi guestFn_process_unchecked_system_transaction in
let Step:=YQf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Progress:=Ygrc head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
mapped start ->reached QG.entry_call start main sys ->reached main sys root s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->G s ->Live s ->YBx s child rec bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->
(YcL bs key \/Ycb s bs tx msg fence first key) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(root,s)=(Some(panSem.Return ret),t) ->
(forall x y v tab value,reached main sys(Yi guestFn_jset)x ->mapped x ->G x ->Live x ->YBx x child rec bs tx msg ->
(YcL bs key \/Ycb x bs tx msg fence first key) ->Yj x tx 16=Word tab ->Ya x(strlit "t")tab ->Ya x(strlit "key")key ->Ya x(strlit "value")value ->evaluate(Yi guestFn_jset,x)=(Some(panSem.Return v),y) ->G y/\Live y/\Yb8 x y bs tx msg fence first/\Yfx x y tx msg) ->
(forall x y v,reached main sys(Yi guestFn_destroy_storage)x ->mapped x ->G x ->Live x ->YBx x child rec bs tx msg ->evaluate(Yi guestFn_destroy_storage,x)=(Some(panSem.Return v),y) ->Step x y/\YEF x y bs tx msg fence first) ->Step s t/\YEF s t bs tx msg fence first.
Proof.
intros D start G Live main Step Progress Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch Low Body Journal Destroy.
refine(Ygrz input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret
D Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body _).
intros en fin rv hash Site Me((Ge&Le&_&ToEntry&_) &_)Ce Ke Run _.
assert(Keep:forall x,Step en x ->YBx x child rec bs tx msg).
{ intros x(_&_&Safe&_&_&Replay);exact(YgrN en x child rec bs tx msg Fr Safe Replay Ce). }
refine(commit_rule head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address
PL Before After ltac:(lia)Array ltac:(lia)en fin key rv Me Ge Le Ke Run _ _).
- intros x y v tab value Hit Mx Sx Slot T K V Eval.
pose proof Sx as(Gx&Lx&_&ToJournal&_).
assert(Ready:YcL bs key \/Ycb x bs tx msg fence first key).
{ destruct Sep as[K0|K0];[now left|right].
exact(Yca en x bs tx msg fence first key ToJournal(Yca s en bs tx msg fence first key ToEntry K0)). }
pose proof(Yn _ _ _ _ _ _ Site Hit)as Here.
destruct(Journal x y v tab value Here Mx Gx Lx(Keep x Sx)Ready Slot T K V Eval)as(Gy&Ly&Regions&Records).
destruct(YgrM start x y bs pl rows n bo arr tx log buf msg fence first packet address 16 tab key value v
Map Lx Before After ltac:(cbn;tauto)Slot T K V(Yn _ _ _ _ _ _ Sys Here)Eval)as(Safe&Replay&Preserved).
split;[|exact Preserved].
exact(conj Gy(conj Ly(conj(YLs x y Safe)(conj Regions(conj Records Replay))))).
- intros x y v Hit Mx Sx Eval;pose proof Sx as(Gx&Lx&_).
exact(Destroy x y v(Yn _ _ _ _ _ _ Site Hit)Mx Gx Lx(Keep x Sx)Eval).
Qed.
End Qbit.
Module Qbiu.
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
Import QaA Qb8d QY QjS QT QU FirstDirectRows QOK Qb0L QIS Qb0G QH7 QLX QGl QNo QQW Qb4z Qsq QazR Qr8 QZ Qp2 QaD QtH QIf QbMp QPs QkZ QaH QQ QgH Qab QJ Qb9 QWp QGS QiN QbMu QajH Qbh QaI QJ1 QN Qaq QyJ Qas QnQ QG QaQ Qae Qa3 QaxZ QeQ Qcp Qad.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem Ygs1 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret c:Yao s bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yx r) ->YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YYu hp r key ->Yaw(fun b n0=>b=log/\n0=YJ)r ->88<=w2n log ->w2n log+YJ<=w2n hp ->c<=YbH ->Yk1 s log c hp r ->mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yao t bs pl rows n bo arr tx log builder msg fence first/\
exists stop r',Yo t stop/\w2n hp<=w2n stop/\Yx r'=Yx r/\YaP t stop r' /\
Yk1 t log c stop r' /\Yaw(fun b n0=>b=log/\n0=YJ)r' /\
(forall X,Yaw X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yaw X r').
Proof.
intros Tables Member Field R H Al Limit JK Away Low LogEnd Cap Hist M T K V Run.
split.
{ destruct JK as[High|Res].
- destruct(YeYb s t bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret
Tables Member Field R H Al Limit(or_introl(or_intror High))M T K V Run)as(_&_&_&_&_&_&_&Post&_).
exact Post.
- exact(YeZC s t bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret Tables Member Field R H Al Limit Res M T K V Run). }
pose proof(proj1 R)as Ready.
assert(Fit:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Frame:forall i off,w2n i<c ->(off=0 \/off=8) ->Yj t(Yg2 log i)off=Yj s(Yg2 log i)off).
{ intros i off I Off;unfold Yj;apply(YHg s t hp r key value ret _ Ready H Limit M T K V Run).
destruct(Yx5 log i ltac:(lia)Fit)as(Pos&End).
exists log,YJ;split;[exact Low|split;[change(24<=16777216);lia|split;[exact LogEnd|split]]].
- exact(proj1(Yfk _ r)Away log YJ(conj eq_refl eq_refl)).
- unfold YB;rewrite Yq by lia;destruct Off as[->| ->];lia. }
destruct(YoX s t hp ret M H Al Limit Run)as(_&stop&Ptr&Ast&Span).
destruct(read_result s t hp r key value ret R H Al Limit JK M T K V Run)as[Same|(ns&ord&stop2&Hp2&_&Grown)].
- exists stop,r;split;[exact Ptr|split;[lia|split;[reflexivity|split;[exact(YqF t hp stop r(proj1 Span)Same)|]]]].
split;[exact(YLi s t log c c hp stop r r(N.le_refl _)eq_refl Frame(fun k Rg=>Y7L hp r k stop Rg(proj1 Span))Hist)|].
split;[exact Away|intros X AX _;exact AX].
- unfold Yo in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as<-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[lia|split;[reflexivity|split;[exact Grown|]]]].
split;[exact(YLi s t log c c hp stop r(relocated_row r hp ns ord)(N.le_refl _)eq_refl Frame(fun k Rg=>YeLV t hp r k stop ns ord Rg Grown(proj1 Span))Hist)|].
split;[exact(YeZE t _ r hp stop ns ord Away ltac:(intros b n0[-> ->];lia)Grown)|].
intros X AX BX;exact(YeZE t X r hp stop ns ord AX BX Grown).
Qed.
Theorem Ygs2 {F}(en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first c rv off key value:Yao en bs pl rows n bo arr tx log builder msg fence first ->Yt2 en tx log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->88<=w2n log ->w2n c<=YbH ->FLOOKUP(globals en)journal_key=Some(ValWord c) ->List.In off[16;48;64] ->
(forall hp r,Yo en hp ->Yj en tx off=Word(Yx r) ->YaP en hp r ->YYu hp r key) ->Ya en(strlit "t")(theWord(Yj en tx off)) ->Ya en(strlit "key")key ->Ya en(strlit "value")value ->mapped en ->evaluate(Yi guestFn_htab_set,en)=(Some(panSem.Return rv),fin) ->FLOOKUP(globals fin)journal_key=Some(ValWord c) ->Yao fin bs pl rows n bo arr tx log builder msg fence first/\Yt2 fin tx log.
Proof.
intros Rw OH Before After Low Cap Count Ioff RQ T0 K V Me Run Cf.
pose proof Rw as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&Gr&ND&Bnd).
destruct(OH hp c H Count off Ioff)as(r&Sr&Tr&Ap&Hist).
assert(T:Ya en(strlit "t")(Yx r))by(rewrite Sr in T0;exact T0).
assert(LogHp:w2n log+YJ<=w2n hp)by lia.
assert(Fit:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(Y3M en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Tr)as Ir.
pose proof(proj2(proj1 Gr r Ir))as ApO.
assert(FS:forall base bytes a,88<=w2n base ->24<=bytes ->w2n base+bytes<=w2n hp ->YnJ base bytes(Yx r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(YcX(table_arrays_at r))(table_stride r) ->YB base bytes a ->memory fin a=memory en a).
{ intros base bytes a B1 B2 B3 Out Cell;apply(YHg en fin hp r key value rv a(proj1 Tr)H Lim Me T K V Run).
exists base,bytes;exact(conj B1(conj B2(conj B3(conj Out Cell)))). }
assert(Otx:YS bs pl rows n bo arr tx log builder fence first tx 72)by(left;right;split;reflexivity).
assert(TxKeep:forall o0,o0+8<=72 ->Yj fin tx o0=Yj en tx o0).
{ intros o0 O;unfold Yj;destruct(Bnd tx 72 Otx)as(L1&L2&L3).
apply(FS tx 72);[exact L1|exact L2|exact L3|exact(proj1(Yfk _ r)ApO tx 72 Otx)|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
assert(JKeep:forall i o0,w2n i<w2n c ->(o0=0 \/o0=8) ->Yj fin(Yg2 log i)o0=Yj en(Yg2 log i)o0).
{ intros i o0 I Oo;unfold Yj;destruct(Yx5 log i ltac:(lia)Fit)as(Ps&Es).
apply(FS log YJ);[exact Low|change(24<=16777216);lia|exact LogHp|exact(proj1(Yfk _ r)Ap log YJ(conj eq_refl eq_refl))|].
unfold YB;rewrite Yq by lia;destruct Oo as[->| ->];lia. }
destruct(Ygs1 en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields(match off with 16=>Build_record_table 16 20 24 32|48=>Build_record_table 48 32 32 8|_=>Build_record_table 64 52 56 8 end)r hp key value rv(w2n c)Rw ltac:(cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];cbn;tauto)ltac:(cbn[owner_record];cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];exact Sr)Tr H Al Lim(RQ hp r H Sr Tr)Ap Low LogHp Cap Hist Me T K V Run)as(Rf&stop&r' &Pst&Grow&Ida&Tf&Kf&ApJ' &_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dfin&_&Bfin&_).
split;[exact Rf|].
intros hp' jn' H' C' off2 Ioff2.
pose proof(Yc3 fin stop hp' Pst H')as E1;subst hp'.
rewrite Cf in C';injection C' as E2;subst jn'.
assert(O8:forall o0,List.In o0[16;48;64] ->o0+8<=72)by(intros o0 Io;cbn[List.In]in Io;destruct Io as[<-|[<-|[<-|[]]]];lia).
destruct(N.eq_dec off2 off)as[->|Ne].
- exists r';split;[rewrite TxKeep by(exact(O8 off Ioff));rewrite Ida;exact Sr|exact(conj Tf(conj ApJ' Kf))].
- destruct(OH hp c H Count off2 Ioff2)as(r2&Sr2&Tr2&Ap2&Hist2).
pose proof(Y3M en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off2 r2 Lay Ioff2 Sr2 Tr2)as Ir2.
destruct(YeZH en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Lay)as(f16&f48&f64&_&_&_&S16&S48&S64&D1&D2&D3).
pose proof(YeZI en tx f16 f48 f64 off off2 r r2 S16 S48 S64 D1 D2 D3 Ioff Ioff2 ltac:(intro E;apply Ne;symmetry;exact E)Sr Sr2)as Dr.
pose proof(proj2 Gr r r2 Ir Ir2 Dr)as A12.
exists r2;split;[rewrite TxKeep by(exact(O8 off2 Ioff2));exact Sr2|].
split.
+apply(YqF fin hp stop r2 Grow).
apply(Yeq en fin hp r2 Tr2 Dfin Bfin).
intros b len x Seg Cell;destruct(proj1 Tr2)as(L&W&Wide&Rep).
destruct(Ycw en hp _ _ _ _ Rep L Wide b len Seg)as(Lb&Ln&Eb).
exact(FS b len x Lb Ln Eb(proj1(Yfk _ r)A12 b len Seg)Cell).
+split;[exact Ap2|].
refine(YLi en fin log(w2n c)(w2n c)hp stop r2 r2(N.le_refl _)eq_refl _(fun k Rg=>Y7L hp r2 k stop Rg Grow)Hist2).
intros i o0 I Oo;exact(JKeep i o0 I Oo).
Qed.
Theorem Ygs3 {F}(s t:state 64 F)r hp key value ret:YaP s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YYu hp r key ->mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop r',Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
Yx r'=Yx r/\Yau r'=Yau r/\table_stride r'=table_stride r/\YaP t stop r' /\
(forall X,Yaw X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yaw X r').
Proof.
intros R H Al Limit JK M T K V Run.
destruct(YoX s t hp ret M H Al Limit Run)as(_&stop&Ptr&Ast&Span).
destruct(read_result s t hp r key value ret R H Al Limit JK M T K V Run)as[Same|(ns&ord&stop2&Hp2&_&Grown)].
- exists stop,r;refine(conj Ptr(conj Ast(conj Span(conj eq_refl(conj eq_refl(conj eq_refl(conj _ _)))))));
[exact(YqF t hp stop r(proj1 Span)Same)|intros X AX _;exact AX].
- unfold Yo in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as<-.
exists stop,(relocated_row r hp ns ord);refine(conj Ptr(conj Ast(conj Span(conj eq_refl(conj eq_refl(conj eq_refl(conj Grown _)))))));intros X AX BX;exact(YeZE t X r hp stop ns ord AX BX Grown).
Qed.
Theorem Ygs4 {F}(start s t:state 64 F)off tab key value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:let P:=fun x:state 64 F=>Ybw x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->88<=w2n tx ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->reached QG.entry_call start(Yi guestFn_jset)s ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->List.In off[16;48;64] ->Yan s tx off tab ->P s ->w2n log+YJ<=w2n tab ->
(forall hp r,Yo s hp ->Yx r=tab ->YaP s hp r ->YYu hp r key) ->P t/\(forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YB b len a ->~(w2n log<=w2n a<w2n log+YJ) ->memory t a=memory s a).
Proof.
intros P Ms Tx Low Before After At Run T K V Ioff Slot Live Floor RQ.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct Live as(prior& (rn&N&Cap&D&Tg&R&O&E&Cv) &Pfloor).
pose proof R as(hp&old&fresh&warm&Lay).
pose proof Lay as(H&Al&Lim&BsTx&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
destruct(E hp old fresh warm Lay)as(Gr&Ne).
assert(W:Yeuw s bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm)by(exact(conj N(conj Cap(conj D(conj Tg(conj Lay(conj O(conj E Cv)))))))).
destruct(Yfy5 false start s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first ret rn prior L hp old fresh warm off tab
Ms At W Before After Ioff Slot T Floor Run)as(c&_&Nt&Capt&Dt&Tgt).
destruct D as(h0&outer&rws&Reg&Grow&Id&Dir&Ptr&Keys&Inner).
pose proof Dir as(Ts&_&_&_&H0&_&Jl&Jc&_).
pose proof(Yc3 s hp h0 H H0)as ->.
assert(Fit1:w2n rn+1<dimword 64)by(change YbH with 524288 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(TxHp:w2n tx+72<=w2n hp)by lia.
destruct(O hp rn H N off Ioff)as(r&Sr&Trw&Apl&_).
assert(Ar:Yx r=tab)by(destruct Slot as(_&Sl);rewrite Sr in Sl;injection Sl as E0;exact E0).
pose proof(Y3M s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Trw)as Ir.
pose proof(RQ hp r H Ar Trw)as Query.
destruct(Yea0 QG.entry_call start s t hp log rn tab ret M H Lim ltac:(lia)Jl Jc N T Al At Run)as(_&_&_&_&_&_&Room&_).
set(Q:=fun u:state 64 F=>(Yao u bs pl rows n bo arr tx log builder msg fence first/\Yt2 u tx log) /\
exists stop r',Yo u stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
Yx r'=Yx r/\Yau r'=Yau r/\table_stride r'=table_stride r/\YaP u stop r' /\
(forall X,Yaw X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yaw X r')).
assert(QEq:forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mm Gg Dd Bb((Rx&Ox) &stop&r1&Px&Ax&Sx&E1&E2&E3&Tx1&Apx).
split;[split;[exact(YhM x y _ _ _ _ _ _ _ _ _ _ _ _ Rx Mm Gg Dd Bb)|exact(YeZr x y tx log Mm Gg Dd Bb Ox)]|].
exists stop,r1;refine(conj _(conj Ax(conj Sx(conj E1(conj E2(conj E3(conj(YhF x y stop r1 Mm Dd Bb Tx1)Apx))))))).
unfold Yo;rewrite Gg;exact Px. }
destruct(Yec7 Q QG.entry_call start s t bs pl rows n bo arr tx log builder msg fence first hp rn tab key value ret Ms R O H Al Jl Jc N Fit1 T K V At Run Before After QEq)as((Rt&Ot) &stop&r' &Pt&At' &Span&Ea&Eb&Es&Rd0&ApT).
{ intros en u v OldEn DEn BEn(top0&H0e&A0e&S0e)Ren OHen Cen Men Tn Kn Vn Run2 Cu.
assert(Tre:YaP en top0 r).
{ apply(YXg en hp top0 r);[|exact(proj1 S0e)].
apply(Yeq s en hp r Trw DEn BEn).
intros b len cell Sg C;pose proof(YiS s hp r b len Trw Sg)as Bl.
apply OldEn;[unfold YB in C;lia|].
pose proof(Apl log YJ b len(conj eq_refl eq_refl)Sg)as Sp;unfold YV,YB in*;lia. }
assert(Tn':Ya en(strlit "t")(Yx r))by(rewrite Ar;exact Tn).
assert(QueryEn:YYu top0 r key)by(destruct Query as[Hi|Res];[now left|right;exact(Yf2l hp top0 r key Res(proj1 S0e))]).
assert(SlotEn:Yj en tx off=Word(Yx r)).
{ destruct(YeMr off Ioff)as(i&spec&S&Off&_).
pose proof(YeXT s en bs pl rows n bo arr tx log builder msg fence first hp transaction_fields spec R H Before After(List.nth_error_In _ _ S)OldEn)as Keep.
change(Yj en tx(record_offset spec)=Yj s tx(record_offset spec))in Keep;rewrite Off in Keep;now rewrite Keep. }
split.
{ assert(Capacity:w2n(rn+n2w 1)%w<=YbH)by(rewrite w2n_add_small by exact Fit1;lia).
apply(Ygs2 en u bs pl rows n bo arr tx log builder msg fence first(rn+n2w 1)%w v off key value Ren OHen Before After Low Capacity Cen Ioff).
- intros h2 q H2 AtQ Tq;rewrite SlotEn in AtQ;injection AtQ as AQ.
pose proof(Yc3 en top0 h2 H0e H2)as SameHeap;subst h2.
assert(Eq:r=q)by(eapply(Ya8 en top0 top0);[exact(proj1 Tre)|exact(proj1 Tq)|exact AQ]).
now subst q.
- rewrite SlotEn;exact Tn'.
- exact Kn.
- exact Vn.
- exact Men.
- exact Run2.
- exact Cu. }
destruct(Ygs3 en u r top0 key value v Tre H0e A0e(proj2 S0e)QueryEn Men Tn' Kn Vn Run2)as(stop&r1&P1&A1&S1&E1&E2&E3&T1&Ap1).
assert(Sp1:w2n hp<=w2n stop<=w2n Yz)by(split;[exact(N.le_trans _ _ _(proj1 S0e)(proj1 S1))|exact(proj2 S1)]).
exists stop,r1;refine(conj P1(conj A1(conj Sp1(conj E1(conj E2(conj E3(conj T1 _))))))).
intros X AX BX;apply Ap1;[exact AX|intros b n0 Xb;eapply N.le_trans;[exact(BX b n0 Xb)|exact(proj1 S0e)]]. }
pose proof(proj1 Rd0)as Rd.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byt&_).
pose proof Rt as(h2&o2&f2&w2&Lay2).
pose proof Lay2 as(_&_&_&_&_&_&_&_&Gb2&Gt2&_).
pose proof Lay as(_&_&_&_&_&_&_&_&Gb1&Gt1&_).
assert(Tr:Ya s(strlit "t")(Yx r))by(rewrite Ar;exact T).
assert(IrG:List.In r(L++(old++fresh)++warm))by(apply in_or_app;right;exact Ir).
pose proof(YedV QG.entry_call start s t r key value ret bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L Lay Gr IrG Before After Ms Jl Jc Tr K V At Run)as Kt.
destruct(YecE s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r r' stop Lay Gr Ne Ir Pt At' Span
ltac:(rewrite Gb2,Gb1;reflexivity)ltac:(rewrite Gt2,Gt1;reflexivity)Dom Byt
Kt
Ea Eb Es Rd ApT)as(_&Et).
split.
2:{ exact(Yfxr QG.entry_call start s t r key value ret bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L
Lay Gr IrG Before After Ms Jl Jc Tr K V At Run). }
exists prior;split;[exists c|exact Pfloor]. exact(conj Nt(conj Capt(conj Dt(conj Tgt(conj Rt(conj Ot(conj Et Cv))))))).
Qed.
End Qbiu.
Module Qbiv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbMw QxL QG QN QT QJ QQ QU Qac Qaf Qbm Qay Qap QaxA QaxB QaH Qae Qad QaI Qsq QY QaD Qb9 Qa9 QaW Qa3 Qas Qb3 Qme Qcp QfV Qdi QaQ Qao QaxY.
Import lemmas.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma Ygs5 {F}(s:state 64 F)hp r key:YaP s hp r ->w2n key+Yau r+7<=w2n(Yx r) ->YoU(Yx r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))
(array_order(table_arrays_at r))(YcX(table_arrays_at r))(table_stride r)key(Yau r).
Proof.
intros((Base&Width&Wide&Min&Ak&An&Ao&End&pos&next&live&slots&Lay&_) &_)Bound.
pose proof Lay as((Low&NR&_) &KL&_).
split;[apply Ybkz;lia|split;[lia|]].
eapply Ybl1;[exact Lay|apply Ybkz;lia|lia].
Qed.
End Qbiv.
Module Qbiw.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QIx Qbab QbUG Qp6 Qbie Qwc Qbiu Qb8e Qb8d Qb6 Qqz Qbac Qar QY QT Q2P QU Qr8 Qm5 QaD QQ Qab QJ Qb9 QiI Qi5 QaxY QaR QN Qas Qbiv QG QaQ Qae Qea Qcp Qhe QaW.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma account_query {F}(s:state 64 F)bs tx msg fence first owns tab hp r key:Y7 s bs tx msg fence first owns ->Yb1 s tx ->
(YcL bs key \/Ycb s bs tx msg fence first key) ->Yj s tx 16=Word tab ->Yo s hp ->Yx r=tab ->YaP s hp r ->YYu hp r key.
Proof.
intros(h&old&fresh&warm&Ptr&_&_&Gap&_&_&_&_&_&_&_&Tx&_&Gr&_)Fields Sep Slot H E Tr.
destruct(YDQ _ _ _ 1%nat(Build_record_table 16 20 24 32)Tx eq_refl)as(q&AtQ& (_&Val) &Width&_).
change(Yj s tx 16=Word(Yx q))in Val;rewrite Slot in Val;injection Val as A.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
assert(Eq:r=q)by(eapply(Ya8 s hp h);[exact(proj1 Tr)|exact(proj1(proj1 Gr q Iq))|congruence]).
subst q;change(Yau r=20)in Width.
destruct Sep as[[Early|High]|Held].
3:{ right;refine(YgVr s bs tx msg fence first key(Build_record_table 16 20 24 32)hp r
Held ltac:(cbn;auto 10)eq_refl _ H(proj1 Tr)).
rewrite E;exact Slot. }
- right;apply(Ygs5 s hp r key Tr).
pose proof(Fields(Build_record_table 16 20 24 32)tab ltac:(cbn;auto 10)Slot);rewrite E,Width;lia.
- left;now rewrite Width.
Qed.
Theorem Ygs6 {F}(start head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value ret:let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
mapped start ->G s ->Live s ->
(YcL bs key \/Ycb s bs tx msg fence first key) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->Yj s tx 16=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->reached QG.entry_call start(Yi guestFn_jset)s ->evaluate(Yi guestFn_jset,s)=(Some(panSem.Return ret),t) ->G t/\Live t/\Yb8 s t bs tx msg fence first/\Yfx s t tx msg.
Proof.
intros G Live Ms Gs(prior& (rn&L&N&C&D&Tg&R&O&E&Cv) &Pf)Sep PL Before After Bo Arr Floor Slot T K V At Run.
set(builder:=BuilderKeyBuffer buf).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Own:base log YJ)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(proj2(proj1(proj2 Gs)))as Fields.
assert(Rows:Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L).
{ exists prior;split;[exists rn;exact(conj N(conj C(conj D(conj Tg(conj R(conj O(conj E Cv)))))))|exact Pf]. }
pose proof R as(h0&_&fresh0&_&_&_&_&_&_&_&_&_&_&_&_&Tx&_&_&_&Bounds).
pose proof(Bounds bs 80 ltac:(left;left;left;auto))as(Low&_).
destruct(YDQ _ _ _ 1%nat(Build_record_table 16 20 24 32)Tx eq_refl)as(q&_& (Dom&_) &_).
pose proof(Fields(Build_record_table 16 20 24 32)tab ltac:(cbn;auto 10)Slot)as Gap.
destruct(Ygs4 start s t 16 tab key value ret bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)L
Ms ltac:(lia)ltac:(lia)Before After At Run T K V ltac:(cbn;tauto) (conj Dom Slot)Rows ltac:(lia)
(fun h a=>account_query s bs tx msg fence first base tab h a key R Fields Sep Slot))as((last& (c&PostLive) &Bound) &_).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
assert(Fit:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YDE QG.entry_call start s t hp log tab key value ret M H Lim Fit J Cap T K V At Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
pose proof(path_mapped _ _ _ _ Ms AtE)as Me.
destruct(Ygrj s en bs tx log msg fence first hp next _ rn tab base 16 ltac:(cbn;tauto)M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
pose proof(YgKV head s en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp next _
M Gs H Aln Span PL Before After Bo Arr Floor Ge De Be Jf)as Gen.
assert(Entries:Yb8 s en bs tx msg fence first).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(YqH s bs tx msg fence first extra base Rt R)as Both.
pose proof(proj1(Ygrj s en bs tx log msg fence first hp next _ rn tab both 16 ltac:(cbn;tauto)M Both H Aln Span Before After ltac:(right;left;left;right;right;right;left;right;split;reflexivity)O N Slot Ge De Be Jf))as Entry.
exact(YdY en bs tx msg fence first both extra(fun b len I=>or_introl I)Entry). }
assert(Key:YcL bs key \/Ycb en bs tx msg fence first key).
{ destruct Sep as[Early|Held];[now left|right].
refine(Yca s en bs tx msg fence first key _ Held).
exact Entries. }
assert(Undo:Y8m en tab key).
{ exists next,r;exact(conj Hen(conj A(conj Tr(account_query en bs tx msg fence first base tab next r key Pen(proj2(proj1(proj2 Gen)))Key Se Hen A Tr)))). }
pose proof(Yf3r head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(Build_record_table 16 20 24 32)tab key value rv Me Gen ltac:(cbn;auto 10)ltac:(cbn;intuition discriminate)Se Undo Te Ke Ve Ev)as Gfin.
split;[exact(Yco head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Ft Gfin)|].
split;[exists last;split;[exists c,L;exact PostLive|exact Bound]|].
assert(Post:forall extra,Y7 s bs tx msg fence first extra ->Y7 fin bs tx msg fence first extra).
{ intros extra Rt.
set(both:=fun b len=>extra b len \/base b len).
pose proof(Entries both(YqH s bs tx msg fence first extra base Rt R))as P.
destruct(Yf3p en fin bs tx msg fence first(Build_record_table 16 20 24 32)tab key value rv both
ltac:(right;left;left;left;auto)ltac:(right;left;right;auto)ltac:(right;right;auto)Me P ltac:(cbn;auto 10)Undo Se Te Ke Ve Ev)as(Fin&_).
exact(YdY fin bs tx msg fence first both extra(fun b len I=>or_introl I)Fin). }
split.
- intros extra Rt;exact(YWa fin t bs tx msg fence first extra Ft(Post extra Rt)).
- pose proof Pen as Re.
refine(YgG s en t tx msg(YgXN s en bs pl rows n bo arr tx log builder msg fence first hp next R Re H After De Be Jf)_).
refine(YgG en fin t tx msg _(Ygw fin t tx msg Ft)).
refine(YgXM en fin bs pl rows n bo arr tx log builder msg fence first(Build_record_table 16 20 24 32)tab rv Re(Post base R)ltac:(cbn;auto 10)ltac:(intros spec[->| ->];cbn;lia)Se Me Te _).
left;exists key,value;auto.
Qed.
End Qbiw.
Module Qbix.
Import Qcz QdD Qan Qb87.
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
Import QY Qp6 QbiQ Qwc QbiR Qbia Qbfe QT QU Qan Qap Qm5 QaD Qcd QQ Qa6 Qai QJ Qaa QN QG QdX Qbib Qbis QIx Qb6 Qbit Qbiw Qbff Qhe.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation root:=(Yi guestFn_set_code).
Theorem Ygs7 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let G:=Ybr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let Live:=@Yg8 HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in
let main:=Yi guestFn_process_unchecked_system_transaction in
let Step:=YQf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
let Progress:=Ygrc head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address in
mapped start ->reached QG.entry_call start main sys ->reached main sys root s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->G s ->Live s ->YBx s child rec bs tx msg ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YJ<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaH=FLOOKUP(globals(YcC start))YaH ->Yak bs tx ->
(YcL bs key \/Ycb s bs tx msg fence first key) ->YH child ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->Ya s(strlit "code")ptr ->Ya s(strlit "code_len")len ->Ya s(strlit "addr")key ->Yb5 s st pad frontier ->w2n frontier<=w2n pl/\w2n frontier<=w2n YG ->evaluate(root,s)=(Some(panSem.Return ret),t) ->
(forall x y v,reached main sys(Yi guestFn_destroy_storage)x ->mapped x ->G x ->Live x ->YBx x child rec bs tx msg ->evaluate(Yi guestFn_destroy_storage,x)=(Some(panSem.Return v),y) ->Step x y/\YEF x y bs tx msg fence first) ->Step s t/\YEF s t bs tx msg fence first.
Proof.
intros D start G Live main Step Progress Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order
Sep Fr Rlo Gap Code Len Addr Scratch Low Body Destroy.
refine(Ygs0 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec ptr len key st pad frontier ret
D Map Sys Path U P Time Gs Ls Child PL Before After Output Array Floor Sponge Nibble OriginHead Order Sep Fr Rlo Gap Code Len Addr Scratch Low Body _ Destroy).
intros x y v tab value Site _ Gx Lx _ Ready Slot T K V Eval.
exact(Ygs6 start head x y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop address tab key value v
Map Gx Lx Ready PL Before After Output Array Floor Slot T K V(Yn _ _ _ _ _ _ Sys Site)Eval).
Qed.
End Qbix.
Module Qbiy.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QEy QeH QT Qag QaT Qa7 Qb7 Qbi Qc9 Qaf Qts QJ Qaa QN QG Qaz Qbv.
Open Scope N_scope.
Local Opaque evaluate.
Import QbKj.
Theorem Ygs8 input ctxt s0 k en p u bs tx log:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_destroy_storage)en ->reached(Yi guestFn_destroy_storage)en p u ->FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->w2n bs+80<=w2n tx ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) /\w2n(YE bs)+64<=w2n log.
Proof.
intros D start Root Local Bs Ts Journal Pos;assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0087.Qts.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfo _ _ _ Closed _ _ _ _ C Good destroy_requires_initialization Root)as(q&st&Q&At&Path).
pose proof(Yc4 Yd4 _ _ _ _ C At Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(Yn _ _ _ _ _ _ Path Local)as Full.
destruct(YCy input ctxt s0 k st p u bs tx D At Full Bs Ts Pos)as(j&Lo&Hi&J).
destruct(initialized_block_key_address input ctxt s0 k st D At)as(base&BG&Key).
pose proof(YP _ _ C _ _ At)as Cs.
destruct journal_globals_fixed as((JStable&JK) &_).
rewrite(proj2(Yal _ _ JK _ _ _ _ Cs JStable Full)),J in Journal;injection Journal as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full)),BG in Bs;injection Bs as<-.
rewrite(proj2(Yal _ _ Keeps _ _ _ _ Cs Stable Full));split;[exact Key|lia].
Qed.
End Qbiy.
Module Qbiz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qeb Qbe QY QT QSL QU QoX Qax Qair Qbn QQ Qa6 Qdu Qfb Qab QdT Qaf Qao QacO QJ QbLf Qah QN Qaz QbLm Qbv Qam QCI.
Open Scope N_scope.
Local Abbreviation clear_storage:= (Yi guestFn_destroy_storage).
Local Abbreviation table_set:= (Yi guestFn_htab_set).
Local Abbreviation Yus:= (Yi guestFn_sk_make).
Local Definition mark_call f:=bool_decide(f=strlit "htab_set").
Local Definition key_call f:=bool_decide(f=strlit "sk_make").
Local Definition storage_clear_summarized_call f:=mark_call f||key_call f||bool_decide(f=strlit "jdel").
Local Definition clear_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>storage_clear_summarized_call f|_=>false end.
Local Definition clear_names:=Eval vm_compute in call_closure 5000[](Qdu.callees clear_storage).
Local Definition in_clear f:=existsb(fun k=>bool_decide(k=f))clear_names.
Local Definition prefix_callee f:=arithmetic_reader 10 f||key_call f.
Local Definition storage_mark(p:prog 64):bool:=match p with Call(Some(None,None))f[panLang.Load One(Op asm.Add[Var Global g;Const off]);Var Local k;Const v] =>bool_decide(f=strlit "htab_set") &&bool_decide(g=strlit "ts") &&bool_decide(off=n2w 24) &&bool_decide(k=strlit "k") &&bool_decide(v=n2w 1)
|_=>false end.
Local Lemma mark_shape p:storage_mark p=true ->p=YdZ 24 "k".
Proof.
intro Mark;unfold storage_mark in Mark.
repeat match type of Mark with|context[match ?x with _=>_ end]=>first[is_var x;destruct x;try discriminate Mark|fail 1]end;try discriminate Mark.
repeat rewrite andb_true_iff in Mark.
destruct Mark as[[[[F G]O]K]V];apply bool_decide_spec in F,G,O,K,V;subst;reflexivity.
Qed.
Local Definition prefix_leaf(p:prog 64):=storage_mark p||arithmetic_read_only(arithmetic_reader 10)p.
Local Example storage_clear_prefix_checked:forallb(YaG clear_site in_clear)(functions guestAst)=true/\
reached_prefix_check clear_site in_clear prefix_leaf prefix_callee clear_storage=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example clear_prefix_decls:FLOOKUP Yh(strlit "htab_set")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(table_set,One)) /\
FLOOKUP Yh(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yus,One)) /\
YeH(strlit "htab_set")=true/\YeH(strlit "sk_make")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yh arithmetic_reader arithmetic_read_only.
Lemma Ygs9 {F}(s t:state 64 F)f args r:code s=Yh ->YeH f=true ->evaluate(Call(Some(None,None))f args,s)=(r,t) ->YaX r ->r=None.
Proof.
intros C Q E Flow.
destruct r as[[| | | |ret|tag payload|event]|];try contradiction;try reflexivity.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ args)as[vs|];[|discriminate E].
destruct(lookup_code _ _ _)as[[p[ls sh]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(p,_))as[[v|]u];[destruct v|];try discriminate E.
destruct(negb _);discriminate E.
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(YjE(Call(Some(None,None))f args,s)C ltac:(change(YeH f&&true=true);now rewrite Q)_ _ E payload eq_refl).
Qed.
Theorem clear_rule {F}(en out:state 64 F)bs tx result(P:state 64 F->Prop):mapped en ->Yak bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->
(forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall x y v,reached clear_storage en Yus x ->mapped x ->P x ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->evaluate(Yus,x)=(Some(panSem.Return v),y) ->P y) ->
(forall x y,mapped x ->P x ->Ya x(strlit "k")(YE bs) ->evaluate(YdZ 24 "k",x)=(None,y) ->P y) ->
(forall x y v tab k,reached clear_storage en(Yi guestFn_jdel)x ->mapped x ->P x ->Yj en tx 32=Word tab ->Ya x(strlit "t")tab ->Ya x(strlit "key")k ->evaluate(Yi guestFn_jdel,x)=(Some(panSem.Return v),y) ->P y) ->evaluate(clear_storage,en)=(Some(panSem.Return result),out) ->P en ->P out.
Proof.
intros Map Order Key Ts Same MakeKey MarkRow Delete Body Seed.
destruct(Yfur en out result(proj1 Map)Body)as[Early|(caller&x&last&value&At&Seen&Entry&Eval&Exit)].
{ destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_);exact(Same en out Early D B Seed). }
destruct(YXD en x tx(proj1 Map)Seen Ts)as(tab&k&_&Field&Table&Operand).
refine(Same last out(f_equal(@Yy F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)
(Delete x last value tab k Seen(path_mapped _ _ _ _ Map Seen)
(Same caller x(f_equal(@Yy F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)_)Field Table Operand Eval)).
assert(Fit:w2n(YE bs)+52<=dimword 64).
{ pose proof(proj2 Order);pose proof(w2n_lt tx);lia. }
assert(Mark:clear_site YIr=true)by(vm_compute;reflexivity).
destruct storage_clear_prefix_checked as(Closed&Prefix).
refine(Ydci clear_storage en P Same Map clear_site in_clear prefix_leaf prefix_callee
clear_storage en YIr caller _ _ Closed Prefix(reached_root _ _)Seed At Mark).
- intros p Good s r t Visit Live Run Flow.
unfold prefix_leaf in Good;apply orb_true_iff in Good as[Eq|Good].
{ apply mark_shape in Eq;subst p.
assert(N:r=None)by(exact(Ygs9 s t(strlit "htab_set")_ r(YP _ _(proj1 Map)_ _ Visit)
(proj1(proj2(proj2 clear_prefix_decls)))Run Flow)).
subst r;refine(MarkRow s t(path_mapped _ _ _ _ Map Visit)Live _ Run).
exact(Yfub en s _[YcPb(strlit "ts")24;Var Local(strlit "k");panLang.Const(n2w 1)]_(proj1 Map)Key Fit Visit ltac:(split;reflexivity)). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(Ydq _(@YbV F 10)p Good s t r(YP _ _(proj1 Map)_ _ Visit)Run)Dom Byte Live).
- intros p name xs Good Here s body ls rt r t Visit Live Enter Run Flow.
unfold prefix_callee in Good;repeat rewrite orb_true_iff in Good;destruct Good as[Read|Make].
all:pose proof(YP _ _(proj1 Map)_ _ Visit)as Code.
all:pose proof Enter as(vs&Operands&Lookup&Tick).
+rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exact(Same s t(@YbV F 10 name Read vs body ls rt Lookup(set_locals ls(dec_clock s))t r Code Run)Dom Byte Live).
+unfold key_call in Make;apply bool_decide_spec in Make;subst name.
destruct(YcD s t(strlit "sk_make")xs body ls rt r Code(proj2(proj2(proj2 clear_prefix_decls)))Enter Run Flow)as(ret& ->).
pose proof(Yaj s _ _ _ _ _ _ _ _ Code(proj1(proj2 clear_prefix_decls))Lookup)as ->.
set(z:=set_locals ls(dec_clock s))in*.
assert(Entered:reached clear_storage en Yus z).
{ refine(reached_child _ _ _ _ _ _ Visit _).
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Enter).
- exact(bound_run _ _ _ _ _ _ _ _ _ Enter). }
assert(Installed:FLOOKUP(globals z)sk_key=Some(ValWord(YE bs))).
{ rewrite(Ym9 en z clear_storage Yus(or_intror(or_introl eq_refl))(proj1 Map)Entered).
- exact Key.
- cbn[sk_key transfer_table_bindings List.map List.In];tauto. }
exact(MakeKey z t ret Entered(path_mapped _ _ _ _ Map Entered)(Same s z eq_refl eq_refl eq_refl Live)Installed Run).
Qed.
End Qbiz.
Module Qbj0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbff QY Qb9 QaI Qaq Qas QaQ Qae Qbq QaW.
Open Scope N_scope.
Lemma YgsA {F}(s t:state 64 F)bs tx msg fence first hp spec r:Yo s hp ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word(Yx r) ->Ybd s hp r ->
(forall(b:word 64)len,88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->w2n msg+176<=w2n b ->
(forall c k,YZ r c k ->YV b len c k) ->forall a,YB b len a ->memory t a=memory s a) ->YEF s t bs tx msg fence first.
Proof.
intros H Tin Slot Ready Keep owns(h&os&fs&ws&Ph&_&_&_&_&_&_&_&_&_&_&Tx&_&Group&_&Bounds)b len Own Low.
unfold Yo in H,Ph;rewrite H in Ph;injection Ph as<-.
destruct(Ybn s tx _ _ spec Tx Tin)as(pre&item&post&Fresh& ((_&Sl) &_)).
rewrite Slot in Sl;injection Sl as S.
assert(I:List.In item((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Fresh;apply in_elt).
destruct(proj1 Group item I)as(Rd&Clear).
assert(item=r)by(apply(Ya8 s hp hp item r Rd Ready);congruence).
subst item;destruct(Bounds b len Own)as(Lo&Sz&Roof).
exact(Keep b len Lo Sz Roof Low(fun c k=>Clear b len c k Own)).
Qed.
End Qbj0.
